use super::*;

#[test]
fn a_caller_is_due_once_the_callee_it_copied_in_is_filed() {
    let mut ledger = Ledger { recording: true, ..Ledger::default() };
    let (caller, other, callee) = ((1, 0x10), (1, 0x20), (1, 0x30));
    ledger.wait_for(caller, callee, false);
    ledger.wait_for(other, callee, false);
    assert!(ledger.take_due().is_empty());
    ledger.set_callable(callee, Some(Callee { stated: true, returns: true }));
    assert_eq!(ledger.take_due(), BTreeSet::from([caller, other]));
    assert!(ledger.waiting.is_empty());
    assert!(ledger.take_due().is_empty());
}

#[test]
fn nothing_is_due_outside_a_callee_first_run() {
    let mut ledger = Ledger::default();
    ledger.wait_for((1, 0x10), (1, 0x30), false);
    ledger.set_callable((1, 0x30), Some(Callee { stated: false, returns: false }));
    assert!(ledger.take_due().is_empty());
    assert_eq!(ledger.waiting.len(), 1);
}

#[test]
fn a_refused_caller_is_due_again_once() {
    let mut ledger = Ledger { recording: true, ..Ledger::default() };
    let (caller, callee) = ((1, 0x10), (1, 0x30));
    ledger.set_callable(callee, Some(Callee { stated: true, returns: true }));
    ledger.wait_for(caller, callee, true);
    assert_eq!(ledger.take_due(), BTreeSet::from([caller]));
    assert!(ledger.take_due().is_empty());
    assert!(ledger.refused.contains(&(caller, callee)));
}

#[test]
fn a_caller_waits_for_every_planned_callee_it_copied_in() {
    let (caller, a, b, unplanned) = ((1, 0x10), (1, 0x20), (1, 0x30), (1, 0x40));
    let mut ledger = Ledger { recording: true, ..Ledger::default() };
    ledger.planned.extend([caller, a, b]);
    ledger.mark_seen(caller);
    for k in [a, b, unplanned] {
        ledger.wait_for(caller, k, false);
    }
    ledger.mark_seen(a);
    ledger.set_callable(a, Some(Callee { stated: true, returns: true }));
    assert!(ledger.take_due().is_empty());
    ledger.mark_seen(b);
    assert_eq!(ledger.take_due(), BTreeSet::from([caller]));
    assert!(ledger.waiting.is_empty());
}

#[test]
fn a_refusal_is_due_before_the_other_callees_are_decompiled() {
    let (caller, callee, later) = ((1, 0x10), (1, 0x30), (1, 0x50));
    let mut ledger = Ledger { recording: true, ..Ledger::default() };
    ledger.planned.extend([caller, callee, later]);
    ledger.mark_seen(caller);
    ledger.mark_seen(callee);
    ledger.set_callable(callee, Some(Callee { stated: true, returns: true }));
    ledger.wait_for(caller, callee, true);
    ledger.wait_for(caller, later, false);
    assert_eq!(ledger.take_due(), BTreeSet::from([caller]));
    assert!(ledger.waiting.is_empty());
}

#[test]
fn discarded_filings_and_refused_duplicate_edges_update_readiness() {
    let mut ledger = Ledger { recording: true, ..Ledger::default() };
    let (caller, a, b) = ((1, 1), (1, 2), (1, 3));
    let yes = Some(Callee { stated: true, returns: false });
    ledger.planned.insert(b);
    ledger.wait_for(caller, a, false);
    ledger.set_callable(a, yes);
    ledger.set_callable(a, None);
    assert!(ledger.take_due().is_empty());
    ledger.set_callable(a, yes);
    ledger.wait_for(caller, b, false);
    assert!(ledger.take_due().is_empty());
    ledger.wait_for(caller, a, true);
    ledger.wait_for(caller, a, true);
    ledger.set_callable(a, None);
    assert!(ledger.take_due().is_empty());
    ledger.set_callable(a, yes);
    assert_eq!(ledger.take_due(), BTreeSet::from([caller]));
    assert!(ledger.pending.is_empty() && ledger.waiting.is_empty());
}

#[test]
fn incremental_polls_match_rebuilding_the_wait_lists() {
    let mut ledger = Ledger { recording: true, ..Ledger::default() };
    ledger.planned.extend((0..32).map(|i| (1, i)));
    let mut waiting = BTreeMap::<Key, BTreeSet<Key>>::new();
    let mut random = 17u64;
    for step in 0..2000 {
        random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
        let callee = (1, (random >> 32) % 40);
        let caller = (1, 100 + (random >> 24) % 64);
        match step % 7 {
            0..=3 => {
                ledger.wait_for(caller, callee, step % 13 == 0);
                waiting.entry(caller).or_default().insert(callee);
            }
            4 => ledger.mark_seen(callee),
            _ => ledger.set_callable(callee, (random >> 63 != 0).then_some(Callee { stated: true, returns: true })),
        }
        if step % 5 == 0 {
            let filed = |k: &Key| ledger.callable.contains_key(k);
            let mut due = BTreeSet::new();
            waiting.retain(|&c, targets| {
                let ready = targets.iter().any(|k| filed(k) && ledger.refused.contains(&(c, *k)))
                    || (targets.iter().any(filed)
                        && targets.iter().all(|k| ledger.seen.contains(k) || !ledger.planned.contains(k)));
                if ready {
                    due.insert(c);
                }
                !ready
            });
            assert_eq!(ledger.take_due(), due, "step {step}");
            assert_eq!(ledger.pending.len(), waiting.len());
            assert!(ledger.take_due().is_empty());
        }
    }
}
