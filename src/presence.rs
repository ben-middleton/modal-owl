//! Compile local existence into ordinary EL before the S4 saturation.
//!
//! A rigid name has an internal singleton (its identity) in each local test.
//! The public nominal is the intersection of this singleton with the fresh
//! class E of objects present here. Require E on every name at the point.
//! In particular a diamond transferred across an intermediate world must not
//! create an occurrence there. Its guarded operand must hold at the witness.
use super::*;
use std::borrow::Cow;
use std::collections::BTreeMap;

pub(crate) struct Presence {
    pub length: usize,
    pub live: Id,
    pub slots: BTreeMap<Id, Id>,
}

impl Presence {
    pub fn term(&self, c: Id) -> Id {
        if c == TOP {
            self.live
        } else {
            c
        }
    }

    pub fn slot(&self, name: Id) -> Id {
        *self.slots.get(&name).expect("expected a nominal")
    }

    /// Hide the private vocabulary. Every live node already has ordinary top.
    pub fn project(&self, labels: &mut BTreeSet<Id>) {
        if !labels.contains(&self.live) {
            labels.clear();
        } else if self.live != TOP {
            labels.retain(|&c| c < self.length);
        }
    }

    pub fn compile(source: &Ontology) -> (Self, Cow<'_, Ontology>) {
        let length = source.concepts.len();
        let mut map = Self {
            length,
            live: TOP,
            slots: BTreeMap::new(),
        };
        if !source.concepts.contains(&Concept::Nominal) {
            assert!(source.actual.is_empty(), "expected a nominal");
            return (map, Cow::Borrowed(source));
        }

        // Keep the source IDs for all public expressions except top. Every
        // initial trial and every diamond witness is seeded with a live term,
        // so there is no need to generate a separate nonempty-domain witness.
        let mut o = source.clone();
        let live = o.add(Concept::Atom);
        map.live = live;
        for (i, c) in source.concepts.iter().enumerate().skip(2) {
            let raw = match c {
                Concept::And(parts) => {
                    let mut parts: Vec<_> = parts.iter().map(|&p| map.term(p)).collect();
                    if parts.is_empty() {
                        parts.push(live);
                    }
                    o.concepts[i] = Concept::And(parts);
                    continue;
                }
                Concept::Possible(body) => Concept::Possible(map.term(*body)),
                Concept::Some(r, body) => Concept::Some(*r, map.term(*body)),
                _ => c.clone(),
            };
            let internal = o.add(raw);
            if *c == Concept::Nominal {
                map.slots.insert(i, internal);
            }
            o.concepts[i] = Concept::And(vec![live, internal]);
        }
        o.inclusions = source
            .inclusions
            .iter()
            .map(|&(a, b)| (map.term(a), map.term(b)))
            .collect();
        o.actual = source
            .actual
            .iter()
            .map(|&(a, c)| (map.slot(a), map.term(c)))
            .collect();
        // Include declarations and names occurring only in a query. This
        // requirement is a point assertion, never an all-worlds inclusion.
        o.actual
            .extend(map.slots.values().map(|&slot| (slot, live)));
        // A reflexive or universal edge may also reach an absent identity.
        // Require the range only where the endpoint exists. Reuse a
        // marker for equal ranges to retain the EL chain-range condition.
        let mut markers = BTreeMap::new();
        o.ranges.clear();
        for &(r, c) in &source.ranges {
            let marker = *markers.entry(c).or_insert_with(|| {
                let marker = o.add(Concept::Atom);
                let active = o.add(Concept::And(vec![live, marker]));
                o.inclusions.insert((active, map.term(c)));
                marker
            });
            o.ranges.push((r, marker));
        }
        for key in &mut o.keys {
            key.class = map.term(key.class);
        }
        (map, Cow::Owned(o))
    }
}
