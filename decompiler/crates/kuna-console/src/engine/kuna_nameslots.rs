//! A loader may supply many functions with the same spelling, and even several
//! records at the same address. DWARF publication reads the first record at
//! that address, removes all of them, and appends the replacement last.

use super::{Address, HashMap, ProgramSymbol};

const SMALL: usize = 8;
type Record = Option<ProgramSymbol>;

#[derive(Debug)]
pub(super) enum NameSlots {
    Small(Vec<usize>),
    Indexed(Box<IndexedSlots>),
}

impl Default for NameSlots {
    fn default() -> Self {
        Self::Small(Vec::new())
    }
}

#[derive(Debug, Default)]
pub(super) struct IndexedSlots {
    // Address hashes the address-space identity and offset, exactly its Eq.
    by_addr: HashMap<Address, Vec<usize>>,
    order: Vec<usize>,
    first: usize,
    live: usize,
}

impl IndexedSlots {
    fn push(&mut self, slot: usize, records: &[Record]) {
        let address = &records[slot].as_ref().unwrap().addr;
        self.by_addr.entry(address.clone()).or_default().push(slot);
        self.order.push(slot);
        self.live += 1;
    }
}

impl NameSlots {
    pub(super) fn push(&mut self, slot: usize, records: &[Record]) {
        match self {
            Self::Indexed(index) => index.push(slot, records),
            Self::Small(slots) if slots.len() < SMALL => slots.push(slot),
            Self::Small(slots) => {
                let mut index = Box::<IndexedSlots>::default();
                for &prior in slots.iter() {
                    index.push(prior, records);
                }
                index.push(slot, records);
                *self = Self::Indexed(index);
            }
        }
    }

    /// Starts at the first live slot. The indexed order may have tombstones
    /// after that, which the stream skips just like its global record list.
    pub(super) fn ordered(&self) -> &[usize] {
        match self {
            Self::Small(slots) => slots,
            Self::Indexed(index) => &index.order[index.first..],
        }
    }

    pub(super) fn first_at(&self, addr: &Address, records: &[Record]) -> Option<usize> {
        match self {
            Self::Small(slots) => slots.iter().copied()
                .find(|&slot| records[slot].as_ref().is_some_and(|s| s.addr == *addr)),
            Self::Indexed(index) => index.by_addr.get(addr)?.first().copied(),
        }
    }

    pub(super) fn remove_at(&mut self, addr: &Address, records: &mut [Record]) -> usize {
        match self {
            Self::Small(slots) => {
                let before = slots.len();
                slots.retain(|&slot| {
                    let here = records[slot].as_ref().is_some_and(|record| record.addr == *addr);
                    if here {
                        records[slot] = None;
                    }
                    !here
                });
                before - slots.len()
            }
            Self::Indexed(index) => {
                let Some(stale) = index.by_addr.remove(addr) else { return 0 };
                for &slot in &stale {
                    records[slot] = None;
                }
                index.live -= stale.len();
                // Skip each dead prefix slot once. Compact locally as well as
                // globally so replacing one busy name cannot grow its scan.
                if index.live * 2 <= index.order.len() {
                    index.order.retain(|&slot| records[slot].is_some());
                    index.first = 0;
                } else {
                    while records[index.order[index.first]].is_none() {
                        index.first += 1;
                    }
                }
                stale.len()
            }
        }
    }

    /// A stream-wide retain may have tombstoned records anywhere.
    pub(super) fn retain_live(&mut self, records: &[Record]) {
        match self {
            Self::Small(slots) => slots.retain(|&slot| records[slot].is_some()),
            Self::Indexed(index) => {
                index.order.retain(|&slot| records[slot].is_some());
                index.first = 0;
                index.live = index.order.len();
                index.by_addr.retain(|_, slots| {
                    slots.retain(|&slot| records[slot].is_some());
                    !slots.is_empty()
                });
            }
        }
    }
}
