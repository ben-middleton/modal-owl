use modalowl::{Concept::*, *};

fn run(s: &str) -> String {
    let mut output = vec![];
    protocol::run(s.as_bytes(), &mut output).unwrap();
    String::from_utf8(output).unwrap()
}

#[test]
fn even_a_bare_name_exists_at_the_point_only() {
    let program = "def nom\ndef nom\ndef some 0 2\n";
    let queries = "consistent\ninstance 2 0\ninstance 3 4\nquery 0 4\ntypes 2\nsatisfiable 2\n";
    assert_eq!(
        run(&format!("{program}{queries}")),
        "true\ntrue\ntrue\nfalse\n0 2 4 \ntrue\n"
    );
    assert_eq!(run(&format!("{program}sub 2 1\nconsistent\n")), "false\n");
    assert_eq!(
        run(&format!("{program}sub 2 3\ninstance 3 2\nquery 3 2\n")),
        "true\ntrue\n"
    );
    assert_eq!(run(&format!("{program}sub 0 4\nquery 0 4\n")), "true\n");
}

#[test]
fn an_actual_name_can_be_absent_at_a_required_witness() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let present = o.add(Some(UNIVERSAL, a));
    let missing = o.add(Atom);
    let impossible = o.add(And(vec![missing, present]));
    let possible_missing = o.add(Possible(missing));
    let possible_a = o.add(Possible(a));
    o.inclusions.insert((impossible, BOTTOM));
    o.actual.insert((b, possible_missing));
    let mut c = Classifier::new(&o);
    assert!(c.is_consistent());
    assert!(c.is_instance(a, TOP));
    assert!(c.is_instance(b, present));
    assert!(!c.is_satisfiable(missing));
    assert!(!c.superclasses(missing).contains(&BOTTOM));
    assert!(c.superclasses(possible_a).contains(&a));
    assert!(c.superclasses(a).contains(&possible_a));
    o.inclusions.insert((TOP, present));
    assert!(!Classifier::new(&o).is_consistent());
}

#[test]
fn presence_can_skip_an_intermediate_world_on_an_s4_path() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let middle = o.add(Atom);
    let end = o.add(Atom);
    let here = o.add(Some(UNIVERSAL, a));
    let clash = o.add(And(vec![middle, here]));
    let at_end = o.add(And(vec![a, end]));
    let find_end = o.add(Some(UNIVERSAL, at_end));
    let future = o.add(Possible(find_end));
    let visits = o.add(Possible(middle));
    let sees = o.add(Possible(end));
    o.inclusions.extend([(clash, BOTTOM), (middle, future)]);
    o.actual.extend([(b, visits), (a, TOP)]);
    let mut c = Classifier::new(&o);
    assert!(c.is_consistent());
    assert!(c.is_instance(a, sees));
    assert!(!c.is_instance(a, end));
    assert!(c.superclasses(middle).contains(&future));
    o.inclusions.insert((TOP, here));
    assert!(!Classifier::new(&o).is_consistent());
}

#[test]
fn ranges_and_keys_use_the_local_domain() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let k = o.add(Atom);
    let missing = o.add(Atom);
    let present = o.add(Some(UNIVERSAL, a));
    let clash = o.add(And(vec![missing, present]));
    let later = o.add(Possible(missing));
    o.inclusions.insert((clash, BOTTOM));
    o.chains.push((vec![], 2));
    o.ranges.push((2, k));
    o.ranges.push((UNIVERSAL, k));
    o.keys.push(Key {
        class: missing,
        objects: vec![UNIVERSAL],
        data: vec![],
    });
    o.actual.insert((b, later));
    let mut c = Classifier::new(&o);
    assert!(c.is_consistent());
    assert!(c.is_instance(a, k));
    assert!(c.superclasses(TOP).contains(&k));
    assert!(c.superclasses(missing).contains(&k));
    // A key on top now fires at the actual world and identifies a with b.
    o.keys[0].class = TOP;
    assert!(!Classifier::new(&o).is_consistent());
}

#[test]
fn subclass_failure_can_be_in_a_disjoint_world() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let a_here = o.add(Some(UNIVERSAL, a));
    o.inclusions.insert((a_here, a));
    let mut c = Classifier::new(&o);
    assert!(c.is_consistent());
    assert!(c.is_instance(a, a_here));
    assert!(!c.superclasses(TOP).contains(&a));
    // At the point a is the only individual. An unrelated object can
    // witness a failure at a world without a.
    let other = o.add(Atom);
    let clash = o.add(And(vec![a, other]));
    o.inclusions.insert((clash, BOTTOM));
    let mut c = Classifier::new(&o);
    assert!(!c.is_satisfiable(other));
    assert!(!c.superclasses(other).contains(&BOTTOM));
}

// In this fragment the only quantifiers test whether a named object
// exists or has a type. A counterexample needs at most the two names
// and its distinguished object. Keep an actual world and, for a failed
// subclass query, any second world respecting the same identity pattern.
#[test]
fn compare_with_all_local_domains_and_aliases() {
    let mut base = Ontology::default();
    let a = base.add(Nominal);
    let b = base.add(Nominal);
    let k = base.add(Atom);
    let a_here = base.add(Some(UNIVERSAL, a));
    let b_here = base.add(Some(UNIVERSAL, b));
    let both = base.add(And(vec![a_here, b_here]));
    let a_k = base.add(And(vec![a, k]));
    let has_a_k = base.add(Some(UNIVERSAL, a_k));
    let options = [
        (both, a),
        (a, k),
        (b_here, a_here),
        (has_a_k, b),
        (k, b_here),
        (a_k, BOTTOM),
    ];
    for mask in 0..1 << options.len() {
        let mut o = base.clone();
        for (i, law) in options.iter().enumerate() {
            if mask & (1 << i) != 0 {
                o.inclusions.insert(*law);
            }
        }
        // b is always a K at the point. Even when this forces equality
        // at the point, the public nominals can both be empty elsewhere.
        o.actual.insert((b, k));
        let mut actual = Vec::new();
        let mut accessible = Vec::new();
        for id_b in [1u8, 2] {
            let mut local = Vec::new();
            let mut feasible = false;
            for domain in 1u8..8 {
                for types in 0u8..8 {
                    if types & !domain != 0 {
                        continue;
                    }
                    let exists = |x| if x == 0 { 0 } else { domain };
                    let x = domain & 1;
                    let y = domain & id_b;
                    let row = [
                        domain,
                        0,
                        x,
                        y,
                        types,
                        exists(x),
                        exists(y),
                        exists(x) & exists(y),
                        x & types,
                        exists(x & types),
                    ];
                    if o.inclusions.iter().any(|&(c, d)| row[c] & !row[d] != 0) {
                        continue;
                    }
                    if x != 0 && y & types != 0 {
                        feasible = true;
                        actual.push(row);
                    }
                    local.push(row);
                }
            }
            if feasible {
                accessible.extend(local);
            }
        }
        let mut engine = Classifier::new(&o);
        assert_eq!(engine.is_consistent(), !actual.is_empty(), "laws {mask}");
        for c in 0..o.concepts.len() {
            assert_eq!(
                engine.is_satisfiable(c),
                actual.iter().any(|w| w[c] != 0),
                "sat {mask} {c}"
            );
            for n in [a, b] {
                assert_eq!(
                    engine.is_instance(n, c),
                    actual.iter().all(|w| w[n] & w[c] != 0),
                    "instance {mask} {n} {c}"
                );
            }
            let supers = engine.superclasses(c);
            for d in 0..o.concepts.len() {
                assert_eq!(
                    supers.contains(&d),
                    accessible.iter().all(|w| w[c] & !w[d] == 0),
                    "subclass {mask} {c} {d}"
                );
            }
        }
    }
}
