use detour_algebra::{
    Attribute, Error, Heading, Integer, Relation, Relconst, Type, Value, and, and_not,
    and_not_relconst, and_relconst, compose, extend, group, not, or, remove, rename, rename_all,
    replace, restrict, tclose, ungroup, unwrap, wrap,
};

/// `rel!({a: Integer, b: Text} [1, "x"] [2, "y"])` builds a relation in the given layout.
macro_rules! rel {
    ({ $($attr:ident : $ty:ident),* $(,)? } $([ $($value:expr),* $(,)? ])*) => {{
        let rows: Vec<Vec<Value>> = vec![$(vec![$(Value::from($value)),*]),*];
        Relation::new(vec![$(Attribute::new(stringify!($attr), Type::$ty)),*], rows).unwrap()
    }};
}

fn names(r: &Relation) -> Vec<&str> {
    r.layout().iter().map(|attr| &*attr.name).collect()
}

fn suppliers() -> Relation {
    rel!({s: Text, city: Text} ["S1", "London"] ["S2", "Paris"] ["S3", "Paris"])
}

fn shipments() -> Relation {
    rel!({s: Text, p: Text} ["S1", "P1"] ["S1", "P2"] ["S2", "P1"])
}

#[test]
fn construction_discards_duplicate_tuples() {
    assert_eq!(rel!({a: Integer} [1] [1] [2]).cardinality(), 2);
}

#[test]
fn construction_checks_headings_and_tuples() {
    let layout = || vec![Attribute::new("a", Type::Integer)];
    assert_eq!(
        Relation::new(layout(), vec![vec![Value::from("x")]]).unwrap_err(),
        Error::TypeMismatch {
            attribute: "a".into(),
            expected: Type::Integer,
            found: Type::Text
        }
    );
    assert_eq!(
        Relation::new(layout(), vec![vec![Value::from(1), Value::from(2)]]).unwrap_err(),
        Error::Arity {
            expected: 1,
            found: 2
        }
    );
    let twice = vec![
        Attribute::new("a", Type::Integer),
        Attribute::new("a", Type::Text),
    ];
    assert_eq!(
        Relation::new(twice, Vec::<Vec<Value>>::new()).unwrap_err(),
        Error::DuplicateAttribute("a".into())
    );
}

#[test]
fn equality_ignores_layout() {
    assert_eq!(
        rel!({a: Integer, b: Text} [1, "x"] [2, "y"]),
        rel!({b: Text, a: Integer} ["y", 2] ["x", 1])
    );
    assert_ne!(rel!({a: Integer} [1]), rel!({b: Integer} [1]));
    assert_ne!(rel!({a: Integer}), rel!({a: Text}));
    assert_ne!(Relation::dee(), Relation::dum());
}

#[test]
fn with_prefix_reorders_and_resorts() {
    let r = rel!({a: Integer, b: Integer} [1, 2] [2, 1]);
    let by_b = r.with_prefix(&["b"]).unwrap();
    assert_eq!(names(&by_b), ["b", "a"]);
    assert_eq!(*by_b.tuples()[0], [Value::from(1), Value::from(2)]);
    assert_eq!(by_b, r);
}

#[test]
fn with_prefix_shares_tuples_when_already_in_order() {
    let r = rel!({a: Integer, b: Integer} [1, 2] [2, 1]);
    let same = r.with_prefix(&["a"]).unwrap();
    assert!(std::ptr::eq(r.tuples(), same.tuples()));
}

#[test]
fn rename_renames_one_attribute() {
    assert_eq!(
        rename(&suppliers(), "city", "town").unwrap(),
        rel!({s: Text, town: Text} ["S1", "London"] ["S2", "Paris"] ["S3", "Paris"])
    );
    assert_eq!(
        rename(&suppliers(), "city", "s").unwrap_err(),
        Error::DuplicateAttribute("s".into())
    );
    assert_eq!(
        rename(&suppliers(), "x", "y").unwrap_err(),
        Error::UnknownAttribute("x".into())
    );
}

#[test]
fn rename_all_renames_at_once() {
    // Each renaming sees the attributes as they were, so two can swap names.
    assert_eq!(
        rename_all(&suppliers(), &[("s", "city"), ("city", "s")]).unwrap(),
        rel!({city: Text, s: Text} ["S1", "London"] ["S2", "Paris"] ["S3", "Paris"])
    );
    assert_eq!(
        rename_all(&suppliers(), &[("s", "x"), ("city", "x")]).unwrap_err(),
        Error::DuplicateAttribute("x".into())
    );
    assert_eq!(
        rename_all(&suppliers(), &[("s", "x"), ("s", "y")]).unwrap_err(),
        Error::DuplicateAttribute("s".into())
    );
    assert_eq!(
        rename_all(&suppliers(), &[("x", "y")]).unwrap_err(),
        Error::UnknownAttribute("x".into())
    );
}

#[test]
fn remove_projects_and_discards_duplicates() {
    assert_eq!(
        remove(&suppliers(), &["s"]).unwrap(),
        rel!({city: Text} ["London"] ["Paris"])
    );
    assert_eq!(
        remove(&suppliers(), &["s", "city"]).unwrap(),
        Relation::dee()
    );
    assert_eq!(
        remove(&suppliers(), &["x"]).unwrap_err(),
        Error::UnknownAttribute("x".into())
    );
}

#[test]
fn and_is_natural_join_with_common_attributes_first() {
    let joined = and(&suppliers(), &shipments()).unwrap();
    assert_eq!(
        joined,
        rel!({s: Text, city: Text, p: Text}
            ["S1", "London", "P1"] ["S1", "London", "P2"] ["S2", "Paris", "P1"])
    );
    assert_eq!(names(&joined), ["s", "city", "p"]);
}

#[test]
fn and_without_common_attributes_is_product() {
    let product = and(&rel!({a: Integer} [1] [2]), &rel!({b: Text} ["x"] ["y"])).unwrap();
    assert_eq!(
        product,
        rel!({a: Integer, b: Text} [1, "x"] [1, "y"] [2, "x"] [2, "y"])
    );
}

#[test]
fn and_with_dee_and_dum() {
    assert_eq!(and(&suppliers(), &Relation::dee()).unwrap(), suppliers());
    assert_eq!(
        and(&suppliers(), &Relation::dum()).unwrap(),
        rel!({s: Text, city: Text})
    );
}

#[test]
fn and_rejects_conflicting_types() {
    assert_eq!(
        and(&rel!({a: Integer}), &rel!({a: Text})).unwrap_err(),
        Error::ConflictingTypes {
            attribute: "a".into(),
            left: Type::Integer,
            right: Type::Text
        }
    );
}

#[test]
fn and_not_keeps_unmatched_tuples() {
    let shipped = remove(&shipments(), &["p"]).unwrap();
    assert_eq!(
        and_not(&suppliers(), &shipped).unwrap(),
        rel!({s: Text, city: Text} ["S3", "Paris"])
    );
    assert_eq!(
        and_not(&suppliers(), &rel!({n: Integer})).unwrap_err(),
        Error::TooMany {
            operator: "◄NOT►",
            attribute: "n".into()
        }
    );
}

#[test]
fn not_of_listable_headings() {
    assert_eq!(not(&Relation::dee()).unwrap(), Relation::dum());
    assert_eq!(not(&Relation::dum()).unwrap(), Relation::dee());
    assert_eq!(
        not(&rel!({p: Boolean, q: Boolean} [true, true])).unwrap(),
        rel!({p: Boolean, q: Boolean} [false, false] [false, true] [true, false])
    );
    assert_eq!(
        not(&rel!({a: Integer} [1])).unwrap_err(),
        Error::TooMany {
            operator: "◄NOT►",
            attribute: "a".into()
        }
    );
}

#[test]
fn or_is_union_for_equal_headings() {
    assert_eq!(
        or(&rel!({a: Integer} [1] [2]), &rel!({a: Integer} [2] [3])).unwrap(),
        rel!({a: Integer} [1] [2] [3])
    );
}

#[test]
fn or_ranges_over_listable_missing_attributes() {
    assert_eq!(
        or(
            &rel!({a: Integer} [1]),
            &rel!({a: Integer, flag: Boolean} [2, true])
        )
        .unwrap(),
        rel!({a: Integer, flag: Boolean} [1, false] [1, true] [2, true])
    );
    assert_eq!(
        or(&rel!({a: Integer}), &rel!({b: Integer})).unwrap_err(),
        Error::TooMany {
            operator: "◄OR►",
            attribute: "b".into()
        }
    );
}

#[test]
fn compose_removes_common_attributes() {
    assert_eq!(
        compose(&suppliers(), &shipments()).unwrap(),
        rel!({city: Text, p: Text} ["London", "P1"] ["London", "P2"] ["Paris", "P1"])
    );
}

#[test]
fn tclose_follows_paths() {
    assert_eq!(
        tclose(&rel!({x: Integer, y: Integer} [1, 2] [2, 3] [3, 4])).unwrap(),
        rel!({x: Integer, y: Integer} [1, 2] [1, 3] [1, 4] [2, 3] [2, 4] [3, 4])
    );
    assert_eq!(
        tclose(&rel!({x: Integer, y: Integer} [1, 2] [2, 1])).unwrap(),
        rel!({x: Integer, y: Integer} [1, 1] [1, 2] [2, 1] [2, 2])
    );
}

#[test]
fn tclose_self_loops_sinks_and_empty_input() {
    // 1 reaches itself only through its own edge; 2 has no edges out, so no tuples start there.
    assert_eq!(
        tclose(&rel!({x: Integer, y: Integer} [1, 1] [1, 2])).unwrap(),
        rel!({x: Integer, y: Integer} [1, 1] [1, 2])
    );
    assert_eq!(
        tclose(&rel!({x: Integer, y: Integer})).unwrap(),
        rel!({x: Integer, y: Integer})
    );
}

/// The transitive closure worked out the slow, obvious way: keep adding paths one edge longer
/// until nothing changes.
fn closure_by_composition(r: &Relation) -> Relation {
    let edges = rename(r, "x", "m").unwrap();
    let mut closure = r.clone();
    loop {
        let longer = compose(&rename(&closure, "y", "m").unwrap(), &edges).unwrap();
        let next = or(&closure, &longer).unwrap();
        if next == closure {
            return closure;
        }
        closure = next;
    }
}

#[test]
fn tclose_agrees_with_repeated_composition() {
    // A fixed-seed generator, so the same graphs are tried on every run. Sparse graphs give
    // long paths and many small components; dense ones give large cycles.
    let mut seed = 1u64;
    let mut below = |n: i64| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) as i64 % n
    };

    for nodes in [1, 2, 3, 5, 8, 13, 21] {
        for edges in [0, nodes / 2, nodes, 2 * nodes, 4 * nodes] {
            for _ in 0..8 {
                let rows: Vec<Vec<Value>> = (0..edges)
                    .map(|_| vec![Value::from(below(nodes)), Value::from(below(nodes))])
                    .collect();
                let layout = vec![
                    Attribute::new("x", Type::Integer),
                    Attribute::new("y", Type::Integer),
                ];
                let r = Relation::new(layout, rows).unwrap();

                assert_eq!(tclose(&r).unwrap(), closure_by_composition(&r), "graph {r}");
            }
        }
    }
}

#[test]
fn tclose_needs_two_attributes_of_one_type() {
    assert_eq!(
        tclose(&rel!({x: Integer})).unwrap_err(),
        Error::TCloseHeading
    );
    assert_eq!(
        tclose(&rel!({x: Integer, y: Text})).unwrap_err(),
        Error::TCloseHeading
    );
}

#[test]
fn display_uses_relation_literal_syntax() {
    assert_eq!(Relation::dee().to_string(), "Relation {} { {} }");
    assert_eq!(Relation::dum().to_string(), "Relation {} {}");
    assert_eq!(
        rel!({a: Integer, b: Text} [1, "x"]).to_string(),
        r#"Relation {a: Integer, b: Text} { {a: 1, b: "x"} }"#
    );
}

/// The type of the relations `{pet: Text}`.
fn pets_type() -> Type {
    Type::Relation(Heading::new(vec![Attribute::new("pet", Type::Text)]).unwrap())
}

/// A relation of people, each with a relation of pets.
fn owners(rows: Vec<(&str, Relation)>) -> Result<Relation, Error> {
    Relation::new(
        vec![
            Attribute::new("name", Type::Text),
            Attribute::new("pets", pets_type()),
        ],
        rows.into_iter()
            .map(|(name, pets)| vec![Value::from(name), Value::from(pets)])
            .collect::<Vec<_>>(),
    )
}

#[test]
fn a_heading_is_its_attributes_in_the_order_of_their_names() {
    let heading = Heading::new(vec![
        Attribute::new("b", Type::Text),
        Attribute::new("a", Type::Integer),
    ])
    .unwrap();
    let names: Vec<&str> = heading.attributes().iter().map(|a| &*a.name).collect();
    assert_eq!(names, ["a", "b"]);
    assert_eq!(
        Type::Relation(heading).to_string(),
        "Relation {a: Integer, b: Text}"
    );
    assert_eq!(
        Heading::new(vec![
            Attribute::new("a", Type::Text),
            Attribute::new("a", Type::Integer),
        ]),
        Err(Error::DuplicateAttribute("a".into()))
    );
}

#[test]
fn relations_can_be_attribute_values() {
    let cats = rel!({pet: Text} ["cat"]);
    let none = rel!({pet: Text});
    let table = owners(vec![("Ann", cats), ("Bo", none)]).unwrap();
    assert_eq!(table.cardinality(), 2);
    assert_eq!(
        table.to_string(),
        r#"Relation {name: Text, pets: Relation {pet: Text}} { {name: "Ann", pets: Relation {pet: Text} { {pet: "cat"} }}, {name: "Bo", pets: Relation {pet: Text} {}} }"#
    );

    // A relation with another heading is a value of another type.
    let numbers = rel!({pet: Integer} [1]);
    assert!(matches!(
        owners(vec![("Cy", numbers)]),
        Err(Error::TypeMismatch { .. })
    ));
}

#[test]
fn equal_relations_are_one_value_whatever_their_layouts() {
    // The same relation, laid out in two ways, is the same value, so the two tuples are one.
    let one = rel!({pet: Text, legs: Integer} ["cat", 4] ["bird", 2]);
    let other = one.with_prefix(&["legs"]).unwrap();
    assert_ne!(names(&one), names(&other));
    let pets = Value::from(one.clone());
    assert_eq!(pets, Value::from(other.clone()));

    let heading = Type::Relation(
        Heading::new(vec![
            Attribute::new("pet", Type::Text),
            Attribute::new("legs", Type::Integer),
        ])
        .unwrap(),
    );
    assert_eq!(pets.ty(), heading);
    let owners = Relation::new(
        vec![
            Attribute::new("name", Type::Text),
            Attribute::new("pets", heading),
        ],
        vec![
            vec![Value::from("Ann"), Value::from(one)],
            vec![Value::from("Ann"), Value::from(other)],
        ],
    )
    .unwrap();
    assert_eq!(owners.cardinality(), 1);
}

#[test]
fn relation_values_join_and_project_like_any_values() {
    let cats = rel!({pet: Text} ["cat"]);
    let dogs = rel!({pet: Text} ["dog"]);
    let owners = owners(vec![
        ("Ann", cats.clone()),
        ("Bo", dogs),
        ("Cy", cats.clone()),
    ])
    .unwrap();

    // Joining on a relation-valued attribute matches equal relations.
    let wanted = Relation::new(
        vec![Attribute::new("pets", pets_type())],
        vec![vec![Value::from(cats)]],
    )
    .unwrap();
    let cat_owners = and(&owners, &wanted).unwrap();
    assert_eq!(cat_owners.cardinality(), 2);

    // Projecting onto it keeps each relation once.
    assert_eq!(remove(&owners, &["name"]).unwrap().cardinality(), 2);
}

#[test]
fn group_gathers_tuples_by_their_other_attributes() {
    let owned = rel!({name: Text, pet: Text} ["Ann", "cat"] ["Ann", "dog"] ["Bo", "cat"]);
    let grouped = group(&owned, &["pet"], "pets").unwrap();
    assert_eq!(names(&grouped), ["name", "pets"]);
    assert_eq!(grouped.cardinality(), 2);
    assert_eq!(
        grouped.to_string(),
        r#"Relation {name: Text, pets: Relation {pet: Text}} { {name: "Ann", pets: Relation {pet: Text} { {pet: "cat"}, {pet: "dog"} }}, {name: "Bo", pets: Relation {pet: Text} { {pet: "cat"} }} }"#
    );

    // Grouping every attribute makes one tuple holding the whole relation, unless it is empty.
    let all = group(&owned, &["name", "pet"], "everything").unwrap();
    assert_eq!(all.cardinality(), 1);
    assert_eq!(
        group(
            &rel!({name: Text, pet: Text}),
            &["name", "pet"],
            "everything"
        )
        .unwrap()
        .cardinality(),
        0
    );

    // The new attribute can't take a name the relation keeps, nor group one it lacks.
    assert_eq!(
        group(&owned, &["pet"], "name"),
        Err(Error::DuplicateAttribute("name".into()))
    );
    assert_eq!(
        group(&owned, &["legs"], "pets"),
        Err(Error::UnknownAttribute("legs".into()))
    );
}

#[test]
fn restrict_keeps_the_tuples_it_is_told_to() {
    let r = rel!({a: Integer, b: Text} [1, "x"] [2, "y"] [3, "z"]);
    let at = r.position("a").unwrap();
    let odd = restrict(&r, |tuple| match &tuple[at] {
        Value::Integer(n) => n % 2 == 1,
        other => panic!("{other} isn't an Integer"),
    });
    assert_eq!(odd, rel!({a: Integer, b: Text} [1, "x"] [3, "z"]));
    assert_eq!(r.restrict(|_| false), rel!({a: Integer, b: Text}));
}

#[test]
fn extend_adds_attributes_computed_from_each_tuple() {
    let s = suppliers();
    let at = s.position("s").unwrap();
    let extended = extend(
        &s,
        &[
            Attribute::new("code", Type::Text),
            Attribute::new("number", Type::Integer),
        ],
        |tuple| {
            let Value::Text(name) = &tuple[at] else {
                unreachable!()
            };
            vec![Value::from(format!("{name}!").as_str()), Value::from(1)]
        },
    )
    .unwrap();
    assert_eq!(
        extended,
        rel!({s: Text, city: Text, code: Text, number: Integer}
            ["S1", "London", "S1!", 1] ["S2", "Paris", "S2!", 1] ["S3", "Paris", "S3!", 1])
    );

    assert_eq!(
        extend(&s, &[Attribute::new("city", Type::Text)], |_| vec![]).unwrap_err(),
        Error::DuplicateAttribute("city".into())
    );
    assert_eq!(
        extend(&s, &[Attribute::new("n", Type::Integer)], |_| vec![
            Value::from("x")
        ])
        .unwrap_err(),
        Error::TypeMismatch {
            attribute: "n".into(),
            expected: Type::Integer,
            found: Type::Text,
        }
    );
}

#[test]
fn replace_changes_values_and_their_types() {
    // Every city becomes the Integer 2. Where every name becomes 0, the tuples that become
    // equal are one.
    let s = suppliers();
    let replaced = replace(&s, &[Attribute::new("city", Type::Integer)], |_| {
        vec![Value::from(2)]
    })
    .unwrap();
    assert_eq!(
        replaced,
        rel!({s: Text, city: Integer} ["S1", 2] ["S2", 2] ["S3", 2])
    );
    let replaced = replace(&s, &[Attribute::new("s", Type::Integer)], |_| {
        vec![Value::from(0)]
    })
    .unwrap();
    assert_eq!(
        replaced,
        rel!({s: Integer, city: Text} [0, "London"] [0, "Paris"])
    );

    assert_eq!(
        replace(&s, &[Attribute::new("x", Type::Integer)], |_| vec![]).unwrap_err(),
        Error::UnknownAttribute("x".into())
    );
}

#[test]
fn ungroup_undoes_group() {
    let owned = rel!({name: Text, pet: Text} ["Ann", "cat"] ["Ann", "dog"] ["Bo", "cat"]);
    let grouped = group(&owned, &["pet"], "pets").unwrap();
    assert_eq!(ungroup(&grouped, "pets").unwrap(), owned);

    // A tuple whose relation is empty pairs with nothing, so it goes.
    let with_none = owners(vec![
        ("Ann", rel!({pet: Text} ["cat"])),
        ("Bo", rel!({pet: Text})),
    ])
    .unwrap();
    let flat = ungroup(&with_none, "pets").unwrap();
    assert_eq!(flat, rel!({name: Text, pet: Text} ["Ann", "cat"]));

    // And grouping what was ungrouped gives back the groups that had tuples.
    assert_eq!(
        group(&flat, &["pet"], "pets").unwrap(),
        owners(vec![("Ann", rel!({pet: Text} ["cat"]))]).unwrap()
    );

    assert_eq!(
        ungroup(&owned, "pet"),
        Err(Error::NotRelationValued("pet".into()))
    );
    let clash = owners(vec![("Ann", rel!({pet: Text} ["cat"]))]).unwrap();
    let clash = rename(&clash, "name", "pet").unwrap();
    assert_eq!(
        ungroup(&clash, "pets"),
        Err(Error::DuplicateAttribute("pet".into()))
    );
}

#[test]
fn a_relation_contains_its_tuples() {
    let pets = rel!({name: Text, legs: Integer} ["Rex", 4] ["Tweety", 2]);
    let wrapped = wrap(&pets, &["legs", "name"], "pet").unwrap();
    for tuple in wrapped.tuples() {
        let Value::Tuple(pet) = &tuple[0] else {
            panic!("{} isn't a tuple", tuple[0]);
        };
        assert!(pets.contains(pet));
    }

    // Laid out in another order, a relation has the same tuples. Tweety comes first, by legs.
    let Value::Tuple(tweety) = &wrapped.tuples()[0][0] else {
        panic!("not a tuple");
    };
    assert_eq!(tweety.value("name"), Some(&Value::from("Tweety")));
    assert_eq!(tweety.value("owner"), None);
    let reordered = rel!({legs: Integer, name: Text} [2, "Tweety"]);
    assert!(reordered.contains(tweety));
    assert!(!rel!({legs: Integer, name: Text} [3, "Tweety"]).contains(tweety));

    // A tuple of values is found in the order of the layout.
    assert!(reordered.has(&[&Value::from(2), &Value::from("Tweety")]));
    assert!(!reordered.has(&[&Value::from("Tweety"), &Value::from(2)]));
}

#[test]
fn unwrap_undoes_wrap() {
    let pets =
        rel!({name: Text, legs: Integer, owner: Text} ["Rex", 4, "Ann"] ["Tweety", 2, "Ann"]);
    let wrapped = wrap(&pets, &["owner", "name"], "who").unwrap();
    assert_eq!(names(&wrapped), ["legs", "who"]);
    assert_eq!(wrapped.cardinality(), 2);
    let Type::Tuple(heading) = &wrapped.layout()[1].ty else {
        panic!("`who` holds {}", wrapped.layout()[1].ty);
    };
    assert_eq!(heading.to_string(), "{name: Text, owner: Text}");
    assert_eq!(unwrap(&wrapped, "who").unwrap(), pets);

    // The new attribute can be named like one it wraps, but not like one it keeps.
    assert!(wrap(&pets, &["name"], "name").is_ok());
    assert_eq!(
        wrap(&pets, &["name"], "legs"),
        Err(Error::DuplicateAttribute("legs".into()))
    );
    assert_eq!(
        wrap(&pets, &["name", "name"], "n"),
        Err(Error::DuplicateAttribute("name".into()))
    );

    // Only a tuple-valued attribute unwraps, into attributes the relation doesn't keep.
    assert_eq!(
        unwrap(&pets, "name"),
        Err(Error::NotTupleValued("name".into()))
    );
    let clash = rename(&wrapped, "legs", "name").unwrap();
    assert_eq!(
        unwrap(&clash, "who"),
        Err(Error::DuplicateAttribute("name".into()))
    );
}

#[test]
fn relconsts_restrict_when_both_attributes_are_supplied() {
    let r = rel!({a: Integer, b: Integer} [1, 1] [1, 2] [2, 2] [3, 1]);
    assert_eq!(
        and_relconst(&r, &Relconst::equal("a", "b")).unwrap(),
        rel!({a: Integer, b: Integer} [1, 1] [2, 2])
    );
    assert_eq!(
        and_relconst(&r, &Relconst::not_equal("a", "b")).unwrap(),
        rel!({a: Integer, b: Integer} [1, 2] [3, 1])
    );
}

#[test]
fn equal_extends_with_a_copy_when_one_attribute_is_supplied() {
    let r = rel!({a: Integer} [1] [2]);
    let expected = rel!({a: Integer, b: Integer} [1, 1] [2, 2]);
    assert_eq!(
        and_relconst(&r, &Relconst::equal("a", "b")).unwrap(),
        expected
    );
    assert_eq!(
        and_relconst(&r, &Relconst::equal("b", "a")).unwrap(),
        expected
    );
}

#[test]
fn not_equal_extends_only_over_listable_types() {
    assert_eq!(
        and_relconst(&rel!({p: Boolean} [true]), &Relconst::not_equal("p", "q")).unwrap(),
        rel!({p: Boolean, q: Boolean} [true, false])
    );
    assert_eq!(
        and_relconst(&rel!({a: Integer} [1]), &Relconst::not_equal("a", "b")).unwrap_err(),
        Error::TooMany {
            operator: "◄AND►",
            attribute: "b".into()
        }
    );
}

#[test]
fn relconsts_need_an_attribute_of_one_type_from_the_relation() {
    let r = rel!({a: Integer, b: Text} [1, "x"]);
    assert_eq!(
        and_relconst(&r, &Relconst::equal("x", "y")).unwrap_err(),
        Error::TooMany {
            operator: "◄AND►",
            attribute: "x".into()
        }
    );
    assert_eq!(
        and_relconst(&r, &Relconst::equal("a", "b")).unwrap_err(),
        Error::Signature {
            operator: "=",
            types: vec![("a".into(), Type::Integer), ("b".into(), Type::Text)]
        }
    );
    assert_eq!(
        and_relconst(&r, &Relconst::equal("a", "a")).unwrap_err(),
        Error::DuplicateAttribute("a".into())
    );
}

#[test]
fn and_not_relconst_uses_the_complement() {
    let r = rel!({a: Integer, b: Integer} [1, 1] [1, 2]);
    assert_eq!(
        and_not_relconst(&r, &Relconst::equal("a", "b")).unwrap(),
        and_relconst(&r, &Relconst::not_equal("a", "b")).unwrap()
    );
    assert_eq!(
        and_not_relconst(&r, &Relconst::not_equal("a", "b")).unwrap(),
        rel!({a: Integer, b: Integer} [1, 1])
    );
}

#[test]
fn ordering_relconsts_restrict() {
    let r = rel!({a: Integer, b: Integer} [1, 2] [2, 2] [3, 2]);
    let restrict = |c: Relconst| and_relconst(&r, &c).unwrap();
    assert_eq!(
        restrict(Relconst::less("a", "b")),
        rel!({a: Integer, b: Integer} [1, 2])
    );
    assert_eq!(
        restrict(Relconst::less_or_equal("a", "b")),
        rel!({a: Integer, b: Integer} [1, 2] [2, 2])
    );
    assert_eq!(
        restrict(Relconst::greater("a", "b")),
        rel!({a: Integer, b: Integer} [3, 2])
    );
    assert_eq!(
        restrict(Relconst::greater_or_equal("a", "b")),
        rel!({a: Integer, b: Integer} [2, 2] [3, 2])
    );

    // Text is ordered by its characters.
    let names = rel!({x: Text, y: Text} ["ab", "b"] ["b", "ab"]);
    assert_eq!(
        and_relconst(&names, &Relconst::less("x", "y")).unwrap(),
        rel!({x: Text, y: Text} ["ab", "b"])
    );
}

#[test]
fn orderings_are_for_integers_and_texts() {
    assert_eq!(
        and_relconst(
            &rel!({p: Boolean, q: Boolean} [false, true]),
            &Relconst::less("p", "q")
        )
        .unwrap_err(),
        Error::Signature {
            operator: "<",
            types: vec![("p".into(), Type::Boolean), ("q".into(), Type::Boolean)]
        }
    );
    assert_eq!(
        and_relconst(&rel!({a: Integer} [1]), &Relconst::less("a", "b")).unwrap_err(),
        Error::TooMany {
            operator: "◄AND►",
            attribute: "b".into()
        }
    );
}

#[test]
fn each_ordering_is_the_complement_of_another() {
    let r = rel!({a: Integer, b: Integer} [1, 2] [2, 2] [3, 2]);
    for (c, opposite) in [
        (
            Relconst::less("a", "b"),
            Relconst::greater_or_equal("a", "b"),
        ),
        (
            Relconst::less_or_equal("a", "b"),
            Relconst::greater("a", "b"),
        ),
    ] {
        assert_eq!(
            and_not_relconst(&r, &c).unwrap(),
            and_relconst(&r, &opposite).unwrap()
        );
        assert_eq!(
            and_not_relconst(&r, &opposite).unwrap(),
            and_relconst(&r, &c).unwrap()
        );
    }
}

#[test]
fn methods_do_what_the_operators_do() {
    let r = rel!({a: Integer, b: Integer} [1, 2] [2, 3]);
    let s = rel!({b: Integer, c: Integer} [2, 5] [3, 6]);

    assert_eq!(r.and(&s).unwrap(), and(&r, &s).unwrap());
    let some_b = rel!({b: Integer} [2]);
    assert_eq!(r.and_not(&some_b).unwrap(), and_not(&r, &some_b).unwrap());
    assert_eq!(r.remove(&["b"]).unwrap(), remove(&r, &["b"]).unwrap());
    assert_eq!(r.rename("b", "x").unwrap(), rename(&r, "b", "x").unwrap());
    assert_eq!(r.tclose().unwrap(), tclose(&r).unwrap());

    // Projecting keeps the named attributes, and several renames happen one after another.
    assert_eq!(r.project(&["a"]).unwrap(), remove(&r, &["b"]).unwrap());
    assert_eq!(
        r.rename_all(&[("a", "x"), ("b", "y")]).unwrap(),
        rename(&rename(&r, "a", "x").unwrap(), "b", "y").unwrap()
    );
}

#[test]
fn projecting_onto_an_unknown_attribute_is_an_error() {
    let r = suppliers();
    assert_eq!(
        r.project(&["s", "z"]).unwrap_err(),
        Error::UnknownAttribute("z".into())
    );
}

#[test]
fn arithmetic_relconsts_extend_with_their_result() {
    let r = rel!({a: Integer, b: Integer} [7, 2] [-7, 2]);
    assert_eq!(
        and_relconst(&r, &Relconst::add("a", "b", "c")).unwrap(),
        rel!({a: Integer, b: Integer, c: Integer} [7, 2, 9] [-7, 2, -5])
    );
    assert_eq!(
        and_relconst(&r, &Relconst::divide("a", "b", "q")).unwrap(),
        rel!({a: Integer, b: Integer, q: Integer} [7, 2, 3] [-7, 2, -4])
    );
    assert_eq!(
        and_relconst(&rel!({a: Integer} [3]), &Relconst::negate("a", "n")).unwrap(),
        rel!({a: Integer, n: Integer} [3, -3])
    );
    assert_eq!(
        and_relconst(
            &rel!({x: Text, y: Text} ["ab", "c"]),
            &Relconst::concatenate("x", "y", "z")
        )
        .unwrap(),
        rel!({x: Text, y: Text, z: Text} ["ab", "c", "abc"])
    );
}

#[test]
fn arithmetic_relconsts_run_backwards_from_any_key() {
    // a - 1 = v, with v known, determines a.
    let v = rel!({one: Integer, v: Integer} [1, 10]);
    assert_eq!(
        and_relconst(&v, &Relconst::subtract("a", "one", "v")).unwrap(),
        rel!({one: Integer, v: Integer, a: Integer} [1, 10, 11])
    );

    // The sum and one operand determine the other operand.
    assert_eq!(
        and_relconst(
            &rel!({b: Integer, c: Integer} [2, 9]),
            &Relconst::add("a", "b", "c")
        )
        .unwrap(),
        rel!({b: Integer, c: Integer, a: Integer} [2, 9, 7])
    );

    // A concatenation has a prefix only if it starts with it.
    assert_eq!(
        and_relconst(
            &rel!({x: Text, z: Text} ["ab", "abc"] ["b", "abc"]),
            &Relconst::concatenate("x", "y", "z")
        )
        .unwrap(),
        rel!({x: Text, z: Text, y: Text} ["ab", "abc", "c"])
    );

    // A product doesn't determine its operands, since 0 * x is 0 for every x.
    assert_eq!(
        and_relconst(
            &rel!({a: Integer, c: Integer} [0, 0]),
            &Relconst::multiply("a", "b", "c")
        )
        .unwrap_err(),
        Error::TooMany {
            operator: "◄AND►",
            attribute: "b".into()
        }
    );
}

#[test]
fn arithmetic_relconsts_restrict_when_every_attribute_is_supplied() {
    let r = rel!({a: Integer, b: Integer, c: Integer} [1, 2, 3] [1, 2, 4] [7, 2, 1]);
    assert_eq!(
        and_relconst(&r, &Relconst::add("a", "b", "c")).unwrap(),
        rel!({a: Integer, b: Integer, c: Integer} [1, 2, 3])
    );
    assert_eq!(
        and_relconst(&r, &Relconst::modulo("a", "b", "c")).unwrap(),
        rel!({a: Integer, b: Integer, c: Integer} [7, 2, 1])
    );
    assert_eq!(
        and_not_relconst(&r, &Relconst::add("a", "b", "c")).unwrap(),
        rel!({a: Integer, b: Integer, c: Integer} [1, 2, 4] [7, 2, 1])
    );

    // Without every attribute, the complement would be infinite.
    assert_eq!(
        and_not_relconst(
            &rel!({a: Integer, b: Integer} [1, 2]),
            &Relconst::add("a", "b", "c")
        )
        .unwrap_err(),
        Error::TooMany {
            operator: "◄NOT►",
            attribute: "c".into()
        }
    );
}

#[test]
fn integers_of_any_size_are_one_type() {
    // Integers too large for a machine word are held in another form, but are Integers like
    // any other: they sort among the rest by number, and compare with them.
    let past = Integer::from_digits("100000000000000000000").unwrap();
    let values = [
        Value::from(past.clone()),
        Value::from(5),
        Value::from(past.negate()),
        Value::from(past.subtract(&past)),
    ];
    assert!(values.iter().all(|value| value.is_of(&Type::Integer)));
    let r = Relation::new(
        vec![Attribute::new("a", Type::Integer)],
        values.iter().map(|value| vec![value.clone()]),
    )
    .unwrap();
    let sorted: Vec<String> = r.tuples().iter().map(|t| t[0].to_string()).collect();
    assert_eq!(
        sorted,
        ["-100000000000000000000", "0", "5", "100000000000000000000"]
    );

    // An Integer that fits in a machine word is held as one, however it was made.
    assert_eq!(Value::from(past.subtract(&past)), Value::from(0));
    // Only the big one is more than 5.
    let pairs = r.and(&rel!({b: Integer} [5])).unwrap();
    let more = and_relconst(&pairs, &Relconst::less("b", "a")).unwrap();
    assert_eq!(more.cardinality(), 1);

    // A sum of machine words that doesn't fit in one is the big Integer it is, and no other.
    let max = Value::from(i64::MAX);
    let next = Integer::from(i64::MAX).add(&1.into());
    let sums = Relation::new(
        ["a", "b", "c"]
            .map(|name| Attribute::new(name, Type::Integer))
            .to_vec(),
        [
            vec![max.clone(), Value::from(1), Value::from(next)],
            vec![max, Value::from(1), Value::from(i64::MIN)],
        ],
    )
    .unwrap();
    let held = and_relconst(&sums, &Relconst::add("a", "b", "c")).unwrap();
    assert_eq!(held.cardinality(), 1);
    assert_eq!(held.tuples()[0][2].to_string(), "9223372036854775808");
}

#[test]
fn a_division_by_zero_is_no_match() {
    // Integers have no bound, so a sum always has a tuple in its relconst, even one past what
    // a machine word holds; only a division by zero has none.
    let r = rel!({a: Integer, b: Integer} [9223372036854775807, 1] [1, 1] [1, 0]);
    let past = Integer::from_digits("9223372036854775808").unwrap();
    let layout = || {
        ["a", "b", "c"]
            .map(|name| Attribute::new(name, Type::Integer))
            .to_vec()
    };
    let sums = Relation::new(
        layout(),
        [
            vec![Value::from(1), Value::from(0), Value::from(1)],
            vec![Value::from(1), Value::from(1), Value::from(2)],
            vec![Value::from(i64::MAX), Value::from(1), Value::from(past)],
        ],
    )
    .unwrap();
    assert_eq!(
        and_relconst(&r, &Relconst::add("a", "b", "c")).unwrap(),
        sums
    );
    assert_eq!(
        and_relconst(&r, &Relconst::divide("a", "b", "c")).unwrap(),
        rel!({a: Integer, b: Integer, c: Integer} [1, 1, 1] [9223372036854775807, 1, 9223372036854775807])
    );
}

#[test]
fn arithmetic_relconsts_take_their_types() {
    assert_eq!(
        and_relconst(
            &rel!({a: Text, b: Text} ["x", "y"]),
            &Relconst::add("a", "b", "c")
        )
        .unwrap_err(),
        Error::Signature {
            operator: "+",
            types: vec![("a".into(), Type::Text), ("b".into(), Type::Text)]
        }
    );
}
