use modalowl::{Concept::*, *};

fn run(program: &str) -> String {
    let mut output = Vec::new();
    protocol::run(program.as_bytes(), &mut output).unwrap();
    String::from_utf8(output).unwrap()
}

#[test]
fn property_values_at_the_point() {
    // Names 3 and 4 coincide. The chain 2;3 implies a 4-edge to 5.
    // The 5-edge only requires an anonymous witness. The 6-edge to 5
    // and data value 12 are only possible.
    let program = "def nom\ndef nom\ndef nom\ndef nom\nsub 4 3\n\
        def some 2 3\ndef some 3 5\ndef some 4 5\nchain 4 2 3\n\
        def some 5 0\ndef some 6 5\ndef possible 10\n\
        def data 2 1 11\ndsub 2 3\ndef data 3 1 11\ndef data 4 1 -\n\
        def data 4 1 12\ndef possible 15\n\
        actual 2 6\nactual 3 7\nactual 2 9\nactual 2 11\n\
        actual 2 12\nactual 2 14\nactual 2 16\n";
    assert_eq!(
        run(&format!(
            "{program}values 2\nvalues 3\nvalues 4\nvalues 5\n"
        )),
        "o 2 3 o 2 4 o 4 5 d 2 11 d 3 11 \no 3 5 \no 3 5 \n\n"
    );
    assert_eq!(
        run(&format!(
            "{program}instance 2 8\ninstance 2 10\ninstance 2 13\ninstance 2 15\n"
        )),
        "true\nfalse\ntrue\nfalse\n"
    );
    assert_eq!(run(&format!("{program}actual 2 1\nvalues 2\n")), "*\n");
    assert!(protocol::run("values 0".as_bytes(), Vec::new()).is_err());
}

#[test]
fn actual_and_necessary_membership_in_one_batch() {
    // 2 = p, 3 = Child, 4 = Adult, 5 = possible Adult
    let laws = "def nom\ndef atom\ndef atom\ndef possible 4\ndef and 3 4\nsub 6 1\nsub 3 5\n";
    let queries =
        "consistent\ninstance 2 3\nquery 2 3\ninstance 2 4\ninstance 2 5\nquery 3 5\nquery 0 1\n";
    assert_eq!(
        run(&format!("{laws}actual 2 3\n{queries}")),
        "true\ntrue\nfalse\nfalse\ntrue\ntrue\nfalse\n"
    );
    assert_eq!(run(&format!("{laws}sub 2 3\nconsistent\n")), "false\n");
    assert_eq!(
        run(&format!("{laws}actual 2 3\ntypes 2\nconsistent\ntypes 2\n")),
        "0 2 3 5 \ntrue\n0 2 3 5 \n"
    );
    assert_eq!(
        run(&format!(
            "{laws}sub 2 3\ntypes 2\ninstance 2 4\nsatisfiable 0\n"
        )),
        "*\ntrue\nfalse\n"
    );
    assert_eq!(
        run(&format!("{laws}actual 2 3\nactual 2 4\nconsistent\n")),
        "false\n"
    );
    let rows = run(&format!("{laws}actual 2 3\nclassify 0 2 3 4 5 1\n"));
    assert_eq!(
        rows.lines().map(str::trim).collect::<Vec<_>>(),
        ["0", "0 2", "0 3 5", "0 4 5", "0 5", "*"]
    );
    for bad in [
        "actual 0 1",
        "instance 1 0",
        "actual 2 1",
        "consistent\nclassify 0",
    ] {
        assert!(protocol::run(bad.as_bytes(), Vec::new()).is_err(), "{bad}");
    }
}

#[test]
fn the_evaluation_world_and_a_larger_successor_are_distinct_tests() {
    let mut o = Ontology::default();
    let p = o.add(Nominal);
    let child = o.add(Atom);
    let other = o.add(Atom);
    let p_child = o.add(And(vec![p, child]));
    let here = o.add(Some(UNIVERSAL, p_child));
    let forbidden = o.add(And(vec![p, other]));
    o.actual.insert((p, child));
    o.inclusions.extend([(here, p), (forbidden, BOTTOM)]);
    let mut c = Classifier::new(&o);
    // Only p exists at the point, but a successor can add another object.
    assert!(c.is_consistent());
    assert!(!c.is_satisfiable(other));
    assert!(!c.superclasses(TOP).contains(&p));
    assert!(!c.superclasses(other).contains(&BOTTOM));
    assert!(!c.superclasses(p).contains(&child));
    assert!(c.is_instance(p, child));
    assert!(!c.is_instance(p, other));
}

#[test]
fn actual_facts_constrain_necessary_conclusions_through_named_proxies() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let p = o.add(Atom);
    let q = o.add(Atom);
    let possible_q = o.add(Possible(q));
    let forbidden = o.add(And(vec![p, possible_q]));
    let aq = o.add(And(vec![a, q]));
    let target = o.add(Atom);
    let witness = o.add(Some(2, aq));
    o.inclusions
        .extend([(forbidden, BOTTOM), (target, witness)]);
    assert!(!o.superclasses(target).contains(&BOTTOM));
    o.actual.insert((a, p));
    assert!(o.superclasses(target).contains(&BOTTOM));
    assert!(o.superclasses(aq).contains(&BOTTOM));
    // An unnamed Q at a successor is still possible.
    assert!(!o.superclasses(q).contains(&BOTTOM));
    compare_translation(&o);
}

#[test]
fn actual_equality_reaches_a_successor_and_returns_through_keys() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let c = o.add(Nominal);
    let p = o.add(Atom);
    let q = o.add(Atom);
    let pc = o.add(And(vec![p, c]));
    let at_c = o.add(Some(UNIVERSAL, pc));
    let possible = o.add(Possible(q));
    o.keys.push(Key {
        class: p,
        objects: vec![UNIVERSAL],
        data: vec![],
    });
    o.inclusions.extend([(q, p), (q, at_c)]);
    o.actual.extend([(a, b), (b, possible)]);
    let mut classifier = Classifier::new(&o);
    assert!(classifier.is_consistent());
    assert!(classifier.is_instance(a, possible));
    assert!(classifier.is_instance(a, c));
    assert!(classifier.superclasses(c).contains(&a));
    assert!(!classifier.superclasses(a).contains(&q));
    compare_translation(&o);
}

#[test]
fn a_successor_key_can_make_actual_edges_clash() {
    let mut o = Ontology::default();
    let a = o.add(Nominal);
    let b = o.add(Nominal);
    let edge = o.add(Some(2, b));
    let marker = o.add(Atom);
    let clash = o.add(And(vec![marker, a, edge]));
    o.inclusions.insert((clash, BOTTOM));
    // Deny r(a,b) and require r(b,b) at the point. At a successor a
    // can also have that edge, without b necessarily retaining its loop.
    let possible = o.add(Possible(edge));
    o.actual.extend([(a, marker), (b, edge), (a, possible)]);
    o.keys.push(Key {
        class: TOP,
        objects: vec![2],
        data: vec![],
    });
    assert!(Classifier::new(&o).is_consistent());
    compare_translation(&o);

    // Requiring the loop everywhere triggers the key at the witness.
    // The rigid equality a=b contradicts the denial back at the point.
    o.inclusions.insert((b, edge));
    assert!(!Classifier::new(&o).is_consistent());
    compare_translation(&o);
}

// Compare the direct method with an independent point translation using
// a shared anchor. The unrestricted reduction uses an internal slot since
// two public domains may be disjoint (see tests/presence.rs).
fn compare_translation(o: &Ontology) {
    let mut anchored = o.clone();
    let anchor = anchored.add(Nominal);
    let present = anchored.add(Some(UNIVERSAL, anchor));
    anchored.inclusions.insert((TOP, present));
    let mut translated = anchored.clone();
    let mut guard = vec![TOP];
    for (i, c) in o.concepts.iter().enumerate() {
        if *c == Nominal {
            guard.push(translated.add(Some(UNIVERSAL, i)));
        }
    }
    for (a, c) in std::mem::take(&mut translated.actual) {
        let at_a = translated.add(And(vec![a, c]));
        guard.push(translated.add(Some(UNIVERSAL, at_a)));
    }
    let guard = translated.add(And(guard));
    let marker = translated.add(Atom);
    let ids = 0..o.concepts.len();
    let probes: Vec<_> = ids
        .clone()
        .map(|i| {
            let marked = translated.add(And(vec![marker, i]));
            let exists = translated.add(Some(UNIVERSAL, marked));
            translated.add(Possible(exists))
        })
        .collect();
    let left: Vec<_> = ids
        .clone()
        .map(|i| translated.add(And(vec![guard, probes[i]])))
        .collect();
    let here: Vec<_> = ids
        .clone()
        .map(|i| translated.add(And(vec![guard, i])))
        .collect();
    let mut global = Classifier::new(&translated);
    let mut pointed = Classifier::new(&anchored);
    assert_eq!(
        pointed.is_consistent(),
        !global.superclasses(guard).contains(&BOTTOM)
    );
    for i in ids.clone() {
        let necessary = global.superclasses(left[i]);
        let actual = global.superclasses(here[i]);
        let supers = pointed.superclasses(i);
        assert_eq!(
            pointed.is_satisfiable(i),
            !actual.contains(&BOTTOM),
            "satisfiable {i}"
        );
        for j in ids.clone() {
            assert_eq!(
                supers.contains(&j),
                necessary.contains(&probes[j]),
                "query {i} {j}"
            );
            if o.concepts[i] == Nominal {
                assert_eq!(
                    pointed.is_instance(i, j),
                    actual.contains(&j),
                    "instance {i} {j}"
                );
            }
        }
    }
}
