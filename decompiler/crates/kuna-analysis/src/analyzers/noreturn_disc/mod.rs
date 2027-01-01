//! Discovered-no-return detection — the kuna analog of Ghidra's
//! `FindNoReturnFunctionsAnalyzer` ("Non-Returning Functions - Discovered").
//!
//! # What this is (the first Listing/xref consumer)
//!
//! The *Known* no-return analyzer ([`crate::loader::noreturn`]) is name-based:
//! it marks `exit`/`abort`/… no-return because they appear on a shipped list. But
//! a binary can carry a **custom** no-return wrapper the static lists do not know
//! — e.g. a `static void die(const char*) { fprintf(stderr,…); exit(1); }` that
//! tail-calls `exit`. `die` is no-return *in fact* (it never returns), but no name
//! list catches it.
//!
//! The *Discovered* analyzer finds these by **flow evidence**, not by name: it
//! looks at every call site of a candidate callee and asks "does the instruction
//! after the call have valid fall-through?". A function that never returns leaves
//! its callers with dead/invalid bytes (or another function's entry) right after
//! the `call` — the compiler knows control never comes back, so it does not emit a
//! sane fall-through there. When **≥3** call sites of a callee show this signal
//! (Ghidra's evidence threshold), the callee is concluded no-return. The result is
//! iterated to a fixpoint: a function whose last act is a call to an
//! already-discovered-no-return function is itself no-return.
//!
//! (kuna) Neither rule concludes a function that an exception can resume inside
//! its body (a landing pad, `noreturn_propagate::kuna_resume`) without walking the
//! resumption points: the evidence reads only the callers, so it holds only for a
//! body with none, else `noreturn_propagate`'s reach walk, from the entry and the
//! landing pads, must prove that no path returns; and every promotion must pass
//! that walk, which also rejects a branch that leaves the body for code that may
//! return. A function either rule would conclude but for a point the image's
//! tables do not state is refused, with the reason. Neither concludes the Go
//! scheduler's `runtime.mcall`, which resumes its caller.
//!
//! This was **infeasible at the kuna-analysis tier until the Listing/xref tier**
//! (`docs/history/listing-tier-design.md`): it needs the program-wide disassembled Listing
//! (instructions + call sites + the discovered-function model) that only the
//! `--option listing on` recursive-descent walk produces. With the Listing built
//! and threaded into [`AnalysisCtx::listing`](crate::pass::AnalysisCtx::listing),
//! it ports cleanly and read-only. Default-OFF (a flow heuristic that can be
//! wrong, gated behind its own `noreturn_disc` flag *and* requiring `listing on`).
//!
//! # Origin (upstream Ghidra, the tree kuna was ported from)
//!
//! - `Ghidra/Features/Base/src/main/java/ghidra/app/plugin/core/analysis/FindNoReturnFunctionsAnalyzer.java`
//!   — `AnalyzerType.INSTRUCTION_ANALYZER`, `setDefaultEnablement(false)`. The
//!   decompiler-relevant logic ported here:
//!   - the evidence tally over each callee's call sites: a "no-flow" indication is
//!     a call whose fall-through is not a valid instruction (`getNoReturnIndices` /
//!     `checkForNoReturn`); a callee with `indications >= EVIDENCE_THRESHOLD` (3) is
//!     marked (`NUMBER_OF_OPERANDS_TO_VOTE` analog).
//!   - the worklist fixpoint: a newly-discovered no-return function feeds back so a
//!     caller calling *it* as its last act is re-evaluated.
//!
//! # Emission + commit (the existing, proven seam)
//!
//! Each discovered callee emits a [`NoReturnFact`] — the SAME fact the Known pass
//! emits, resolved by the SAME commit arm (`engine.rs` `commit_analysis_output`,
//! `find_function_across_scopes`/`query_global_function` → `set_function_no_return`).
//! The flow-repair / dead-code elimination after a no-return call is **inherited**
//! from the engine (the `flow.rs` artificial-halt path), exactly as the Known pass
//! relies on. This pass builds NO new commit arm.
//!
//! # Faithful scope / LOSS
//!
//! - **Evidence threshold = 3**, matching Ghidra's `EVIDENCE_THRESHOLD`. Below the
//!   threshold a callee is left alone (a custom wrapper called only once or twice
//!   is not concluded no-return — the heuristic needs corroboration).
//! - The "no-valid-fall-through" predicate is the Listing-faithful subset Ghidra's
//!   `checkForNoReturn` reduces to at this tier: the fall-through VMA landed in
//!   data (`is_data` — outside every executable range), or it is another
//!   *function's* entry (`function_at(fall) && fall != callee`). The legacy
//!   tally had a third arm ahead of those two: the fall-through VMA is not a
//!   decoded instruction start (`!is_instruction_start`). That arm is a
//!   decode-failure detector (GH-312) — the walk always attempts a call's
//!   successor, so it fired on kuna's own spec gaps and forged the verdict for
//!   a callee that plainly returns; see [`kuna_discstrict`]. Computed/indirect
//!   calls contribute no evidence (no
//!   static callee). A call whose callee is already modeled no-return (Known) or
//!   call-fixup'd is skipped (no double-marking).
//! - The fixpoint is bounded (2 sweeps suffice for the typical wrapper-of-wrapper
//!   depth; more sweeps converge with no new facts). It never *removes* a fact.

use std::collections::{BTreeMap, BTreeSet};

use crate::listing::{Listing, RefKind};
use crate::noreturn_propagate::{goes_on, infer_noreturn, proven_no_return, tracing, Ends, Resumption, ReturnSites, Verdict};
use crate::pass::{AnalysisCtx, AnalysisOutput, AnalysisPass, NoReturnFact, NoReturnRefusal, Phase};

pub mod kuna_discstrict;

/// Ghidra's `FindNoReturnFunctionsAnalyzer` evidence threshold: a callee is
/// concluded no-return once at least this many of its call sites show no valid
/// fall-through (`EVIDENCE_THRESHOLD` / the operand-vote count).
const EVIDENCE_THRESHOLD: usize = 3;

/// The discovered-no-return consumer pass (the first Listing/xref consumer).
///
/// Option-gated (gate id `noreturn_disc`, default on); short-circuits to an empty
/// output when no Listing is built (`ctx.listing.is_none()`).
#[derive(Default)]
pub struct NoReturnDiscoveredPass;

impl AnalysisPass for NoReturnDiscoveredPass {
    fn phase(&self) -> Phase {
        Phase::P1
    }

    fn id(&self) -> &'static str {
        "noreturn_disc"
    }

    fn run(&self, ctx: &AnalysisCtx) -> AnalysisOutput {
        let mut out = AnalysisOutput::default();
        // Listing-dependent: a no-op when the Listing is absent (the `--option
        // listing on` flag is off).
        let Some(listing) = ctx.listing else {
            return out;
        };
        let mut excluded = crate::loader::kuna_elfgotimports::interposable_function_entries(ctx.file);
        // The Go scheduler's `runtime.mcall` resumes its caller without a machine
        // return, as `noreturn_propagate` knows: no rule concludes it.
        excluded.extend(crate::pclntab::kuna_gomcall::resuming_entry(ctx, listing));
        // Where an exception can resume each function: the walk that checks each
        // conclusion takes those points as roots (see `noreturn_propagate::kuna_resume`).
        let resume = Resumption::of_image(ctx, listing);
        if tracing() {
            eprintln!("noreturn-tables disc {}", resume.describe());
        }
        // The starts the file itself states: unwind records, the entry point and the like, and
        // the landing pads, which no call runs into either.
        let starts = std::cell::OnceCell::new();
        let stated = |entry: u64| {
            let starts: &BTreeSet<u64> = starts.get_or_init(|| {
                let pads = crate::entry::scan_eh_frame_landing_pads(ctx.file);
                crate::entry::collect_entries(ctx.file, ctx.bytes).into_iter().chain(pads).collect()
            });
            starts.contains(&entry)
        };
        let (facts, refusals) = discover_noreturn(listing, &excluded, &resume, &ReturnSites::of_image(ctx), &stated);
        out.noreturn.extend(facts);
        out.noreturn_refusals.extend(refusals);
        out
    }
}

/// Is the fall-through of the call instruction at `call_vma` invalid — evidence
/// that the callee did not return?
///
/// The instruction after the call (`call_vma + len`) has no valid fall-through
/// when it landed in data, OR it is the entry of *another* function (the compiler
/// placed the next function immediately after the dead call). A call instruction
/// with no recorded fall-through VMA (terminal — e.g. a tail-call lowered to a
/// jump) is itself evidence.
///
/// The bare "not a decoded instruction start" arm is not evidence (GH-312): the
/// Listing walk always attempts a call's successor, so that arm is a
/// decode-failure detector and would vote a callee no-return on kuna's own spec
/// gaps. Only the terminal arm and the two positive arms count — see
/// [`kuna_discstrict`].
fn call_site_has_no_fallthrough(listing: &Listing, call_vma: u64, callee: u64, stated: &dyn Fn(u64) -> bool) -> bool {
    let Some(insn) = listing.instruction_at(call_vma) else {
        // The call site is not a decoded instruction; no evidence we can read.
        return false;
    };
    // For a mixed transfer the instruction's successor may describe a branch,
    // not a return from this callee.
    if insn.flow.is_jump || insn.flow.is_conditional || !insn.calls().contains(&callee) {
        return false;
    }
    let Some(fall) = insn.fall_through else {
        // A call with no fall-through at all (a lowered tail jump) is evidence.
        return true;
    };
    kuna_discstrict::successor_is_positive_evidence(listing, call_vma, fall, callee, stated)
}

/// Count the call sites of `callee` that show no valid fall-through (the evidence
/// tally over `refs_to(callee)` Call edges — Ghidra's `getNoReturnIndices`).
fn no_fallthrough_evidence(
    listing: &Listing,
    callee: u64,
    stated: &dyn Fn(u64) -> bool,
    limit: usize,
) -> usize {
    listing
        .refs_to(callee)
        .iter()
        .filter(|r| r.kind == RefKind::Call)
        .filter(|r| call_site_has_no_fallthrough(listing, r.from, callee, stated))
        .take(limit)
        .count()
}

/// Caller evidence is independent of the growing terminal set. Stop at
/// the threshold and remember large reference lists across judgments.
fn has_evidence(
    listing: &Listing,
    callee: u64,
    stated: &dyn Fn(u64) -> bool,
    cache: &mut BTreeMap<u64, bool>,
) -> bool {
    let refs = listing.refs_to(callee);
    if refs.len() < EVIDENCE_THRESHOLD {
        return false;
    }
    let tally = || no_fallthrough_evidence(listing, callee, stated, EVIDENCE_THRESHOLD) == EVIDENCE_THRESHOLD;
    if refs.len() <= 8 {
        tally()
    } else {
        *cache.entry(callee).or_insert_with(tally)
    }
}

/// Is `callee` skippable — already modeled no-return / call-fixup'd, already
/// concluded this run, or not a discovered function entry we can name?
fn skip_callee(listing: &Listing, callee: u64, terminal: &BTreeSet<u64>) -> bool {
    if terminal.contains(&callee) {
        // Already concluded no-return (Known-seeded or discovered this run).
        return true;
    }
    match listing.function_at(callee) {
        // Call-fixup'd: marking it again is a no-op — and Ghidra only acts when the
        // function is not already modeled.
        Some(f) => f.call_fixup.is_some(),
        // Not a discovered function entry (e.g. a mid-function branch target that
        // is somehow a Call edge target): nothing to mark.
        None => true,
    }
}

/// Does function `entry` flow ONLY into an already-terminal (no-return) function
/// — the fixpoint promotion rule (a function whose every terminal path is a call
/// to an already-discovered-no-return function, with no returning path, is itself
/// no-return)?
///
/// Sound guard against false positives: we require BOTH (a) the function's
/// instruction span `[entry, next_entry)` contains a terminal call to a function
/// in `terminal` (a no-fall-through call to a no-return callee), AND (b) the
/// function contains NO `RETURN` instruction (no path returns). A function with a
/// `ret` somewhere returns on that path and must not be promoted by this rule
/// (the call-site evidence rule still applies to it independently). This is the
/// cheap, Listing-faithful form of Ghidra's worklist feedback (a newly no-return
/// function re-flags its tail-calling callers). (kuna) It is a candidate test
/// only: [`discover_noreturn`] concludes a candidate when the reach walk proves it.
fn last_act_is_terminal_call(
    listing: &Listing,
    entry: u64,
    terminal: Ends<'_>,
    stated: &dyn Fn(u64) -> bool,
) -> bool {
    let next = listing.next_function_after(entry).map(|f| f.entry);
    let mut has_terminal_call = false;
    for (&vma, insn) in listing.instructions_in_range(entry, next) {
        // (b) Any returning path disqualifies the function from this rule.
        if insn.flow.is_terminal {
            return false;
        }
        if !insn.flow.is_call {
            continue;
        }
        // (a) A call whose static callee is already terminal AND which itself has
        // no valid fall-through (the call is a terminal flow of this function).
        for &callee in insn.calls() {
            if terminal.contains(&callee)
                && call_site_has_no_fallthrough(listing, vma, callee, stated)
            {
                has_terminal_call = true;
            }
        }
    }
    has_terminal_call
}

/// Run the evidence-tally + fixpoint over the Listing and return the discovered
/// no-return functions as [`NoReturnFact`]s (design §6 + Ghidra's
/// `FindNoReturnFunctionsAnalyzer`), with the functions a rule refused.
///
/// Two rules, iterated to a fixpoint:
/// 1. **Call-site evidence**: a callee with `>= EVIDENCE_THRESHOLD` (3) call sites
///    showing no valid fall-through is no-return — when no exception can resume
///    it inside its body ([`Resumption::any_in`]). The rule reads only the
///    callers, so for a body an exception can resume, the reach walk
///    ([`proven_no_return`], landing pads as roots) must prove it, or it is refused.
///    Tables that do not say where it resumes leave the evidence as it is.
/// 2. **Last-act promotion** (the fixpoint feedback): a function whose terminal
///    instruction is a call to an already-discovered-no-return function is itself
///    no-return — so a wrapper-of-a-wrapper converges — when the reach walk proves
///    that no path of it returns.
///
/// The walk only checks: neither rule concludes more than it did without it.
///
/// The result is keyed by entry VMA (a `BTreeMap` so the emitted facts are
/// address-ordered and deduped). The `terminal` set seeds with the Known-list
/// no-return functions so a tail-call to (e.g.) `exit` already counts.
fn discover_noreturn(
    listing: &Listing,
    excluded: &BTreeSet<u64>,
    resume: &Resumption,
    returns: &ReturnSites,
    stated: &dyn Fn(u64) -> bool,
) -> (Vec<NoReturnFact>, Vec<NoReturnRefusal>) {
    // As in propagation, short runs never allocate a dependency index.
    discover_with_index_from(listing, excluded, resume, returns, stated, 3)
}

fn discover_with_index_from(
    listing: &Listing,
    excluded: &BTreeSet<u64>,
    resume: &Resumption,
    returns: &ReturnSites,
    stated: &dyn Fn(u64) -> bool,
    index_from: usize,
) -> (Vec<NoReturnFact>, Vec<NoReturnRefusal>) {
    // A fact inferred about the local body would also reach callers through
    // its dynamically bound slot. Only an explicit prototype applies there.
    let candidates: Vec<u64> = listing.functions().map(|(&entry, _)| entry)
        .filter(|entry| !excluded.contains(entry))
        .collect();
    let mut evidence = BTreeMap::new();
    let result = infer_noreturn(
        listing, &candidates, index_from, "disc",
        |entry, terminal| skip_callee(listing, entry, terminal),
        |entry, ends| {
            // Rule 1: direct call-site evidence, for a body no exception resumes.
            if has_evidence(listing, entry, stated, &mut evidence) {
                let next = listing.next_function_after(entry).map(|f| f.entry);
                match resume.any_in(listing, entry, next) {
                    None => (Verdict::NoReturn, "evidence"),
                    // The walk may still prove what the evidence alone cannot, and
                    // tables that do not say leave the evidence as it is.
                    Some(reason) => match proven_no_return(listing, entry, ends, resume, returns) {
                        Verdict::NoReturn | Verdict::Endless => (Verdict::NoReturn, "evidence+walk"),
                        _ if goes_on(reason) => (Verdict::Refused(reason), "evidence"),
                        _ => (Verdict::NoReturn, "evidence"),
                    },
                }
            } else if last_act_is_terminal_call(listing, entry, ends, stated) {
                // Rule 2 needs a proof. Only propagation judges a loop with
                // its callers, so discovery cannot promote it here.
                let verdict = match proven_no_return(listing, entry, ends, resume, returns) {
                    Verdict::Endless => Verdict::MayReturn,
                    other => other,
                };
                (verdict, "promotion")
            } else {
                (Verdict::MayReturn, "")
            }
        },
    );
    (
        result.discovered.into_values().collect(),
        result.refused.into_iter().map(|(addr, reason)| NoReturnRefusal { addr, reason }).collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::listing::{DiscoveredFunction, FlowKind, FlowType, Insn, Reference};

    #[test]
    fn indexed_discovery_matches_full_sweeps_and_walk_dependencies() {
        // The last callee wins by evidence alone. Its wrappers run in
        // both address directions. Only the reach walk (a jump, not the
        // evidence call) makes 0x60 and 0x80 depend on 0x100.
        let chain = [0x100, 0x400, 0x200, 0x300, 0x500, 0x600, 0x700, 0x800, 0x900];
        let funcs = chain.iter().copied().chain([0x50, 0x60, 0x80]).map(|entry| DiscoveredFunction {
            entry, name: None, from_symbol: true, has_no_return: entry == 0x50, call_fixup: None,
        }).collect();
        let call = |addr, to| Insn {
            addr, len: 1, call_count: 1, fall_through: None, flows: vec![to],
            flow: FlowType { is_call: true, ..FlowType::default() },
            mnemonic: "CALL".into(), operands: String::new(), pcode: None,
        };
        let mut insns: Vec<_> = chain.windows(2).map(|p| call(p[0], p[1])).collect();
        for addr in [0x60, 0x80] {
            let mut branch = call(addr, 0x100);
            branch.call_count = 0;
            branch.flow = FlowType { is_jump: true, is_computed: addr == 0x60, ..FlowType::default() };
            insns.push(branch);
            insns.push(call(addr + 1, 0x50));
        }
        let mut refs = Vec::new();
        for from in 0xa00..0xa09 {
            insns.push(call(from, 0x900));
            refs.push(Reference { from, to: 0x900, kind: RefKind::Call, op_index: None });
        }
        let listing = Listing::from_model_for_test(insns, funcs, Vec::new(), vec![(0, 0x1000)])
            .with_refs_for_test(refs);
        for excluded in [BTreeSet::new(), BTreeSet::from([0x300])] {
            let run = |start| discover_with_index_from(
                &listing, &excluded, &Resumption::none(), &ReturnSites::none(), &|_| false, start,
            );
            let full = run(usize::MAX);
            if excluded.is_empty() {
                assert_eq!(full.0.len(), chain.len() + 1);
                assert_eq!(full.0[0].addr, 0x80);
                assert_eq!(full.1.len(), 1);
                assert_eq!(full.1[0].addr, 0x60);
            } else {
                assert_eq!(full.0.len(), 5);
                assert!(full.1.is_empty());
            }
            assert_eq!(run(1), full);
            assert_eq!(run(3), full);
        }
    }

    #[test]
    fn threshold_is_three() {
        assert_eq!(EVIDENCE_THRESHOLD, 3);
    }

    /// Four pieces of code, each a call of 0x900 that runs into the next piece, whose entry
    /// the listing has: the evidence that 0x900 never returns, with the names and callers
    /// of the pieces that `edit` gives and the starts the file states.
    fn evidence(stated: &[u64], edit: impl Fn(&mut Vec<DiscoveredFunction>, &mut Vec<Reference>)) -> usize {
        let pieces = [0x100, 0x105, 0x10a, 0x10f];
        let call = |addr: u64| Insn {
            addr,
            len: 5,
            call_count: 1,
            fall_through: Some(addr + 5),
            flow: FlowType { kind: FlowKind::Call, is_call: true, has_fallthrough: true, ..Default::default() },
            flows: vec![0x900],
            mnemonic: String::new().into(),
            operands: String::new(),
            pcode: None,
        };
        let entry = |entry: u64| DiscoveredFunction {
            entry,
            name: None,
            from_symbol: false,
            has_no_return: false,
            call_fixup: None,
        };
        let refer = |from: u64, to: u64, kind| Reference { from, to, kind, op_index: None };
        let mut funcs: Vec<_> = pieces.iter().chain(&[0x114, 0x900]).map(|&e| entry(e)).collect();
        let mut refs: Vec<_> = pieces.iter().map(|&from| refer(from, 0x900, RefKind::Call)).collect();
        refs.extend(pieces.iter().map(|&from| refer(from, from + 5, RefKind::Code)));
        edit(&mut funcs, &mut refs);
        let listing = Listing::from_model_for_test(pieces.map(call).to_vec(), funcs, Vec::new(), vec![(0, 0x1000)]);
        let listing = listing.with_refs_for_test(refs);
        let is_stated = |entry| stated.contains(&entry);
        let count = no_fallthrough_evidence(&listing, 0x900, &is_stated, usize::MAX);
        assert_eq!(has_evidence(&listing, 0x900, &is_stated, &mut BTreeMap::new()), count >= EVIDENCE_THRESHOLD);
        count
    }

    #[test]
    fn a_switch_case_that_runs_into_the_next_is_no_evidence() {
        assert_eq!(evidence(&[], |_, _| {}), 0);
        let pieces = [0x100, 0x105, 0x10a, 0x10f];
        assert_eq!(evidence(&pieces, |_, _| {}), 4, "functions with an unwind record each");
        let named = |funcs: &mut Vec<DiscoveredFunction>, _: &mut Vec<Reference>| {
            for f in funcs {
                f.name = Some(format!("f{:x}", f.entry));
            }
        };
        assert_eq!(evidence(&[], named), 4, "functions with names");
        let called = |_: &mut Vec<DiscoveredFunction>, refs: &mut Vec<Reference>| {
            refs.extend([0x100, 0x105, 0x10a, 0x10f].map(|to| Reference {
                from: 0x800,
                to,
                kind: RefKind::Call,
                op_index: None,
            }));
        };
        assert_eq!(evidence(&[], called), 4, "functions that are called, the last one before a guess");
    }

    #[test]
    fn empty_listing_consumer_is_inert_via_pass() {
        // With no Listing, the pass short-circuits to an empty output (the
        // default-off / no-listing path; structurally the parity-safe no-op).
        // Constructing an AnalysisCtx requires a real object::File/image, so this
        // is covered by the e2e; here we only assert the pass identity wiring.
        let p = NoReturnDiscoveredPass;
        assert_eq!(p.id(), "noreturn_disc");
        assert_eq!(p.phase(), Phase::P1);
    }
}
