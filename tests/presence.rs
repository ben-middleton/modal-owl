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
