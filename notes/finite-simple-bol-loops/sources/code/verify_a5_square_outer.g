# GAP 4.15.1. Check all factor-permuting outer quotients for A5 squared.
# Run: gap --quitonbreak -q -b verify_a5_square_outer.g
CheckOuterQuotients := function()
    local ambient, base, socle, quotientMap, quotient, baseImage, tops, top,
          group, normalizer, remaining, classes, orbit, profile, candidates,
          index, inversion, sameCoset, selection, markedSize, translations;

    ambient := WreathProduct(SymmetricGroup(5), SymmetricGroup(2));
    base := Stabilizer(ambient, [1..5], OnSets);
    socle := DerivedSubgroup(base);
    Assert(0, List([ambient, base, socle], Size) = [28800, 14400, 3600]);
    quotientMap := NaturalHomomorphismByNormalSubgroup(ambient, socle);
    quotient := Image(quotientMap);
    baseImage := Image(quotientMap, base);
    tops := Filtered(List(ConjugacyClassesSubgroups(quotient), Representative),
                     subgroup -> not IsSubgroup(baseImage, subgroup));
    Assert(0, SortedList(List(tops, Size)) = [2, 4, 4, 8]);

    for top in tops do
        group := PreImage(quotientMap, top);
        normalizer := Normalizer(ambient, group);
        remaining := Set(Filtered(Elements(normalizer),
                                  x -> x^2 = One(ambient) and not x in group));
        classes := [];
        while not IsEmpty(remaining) do
            orbit := Set(Orbit(group, remaining[1], OnPoints));
            Add(classes, orbit);
            remaining := Difference(remaining, orbit);
        od;
        profile := SortedList(List(classes, c ->
            [Length(c), OnSets([1..5], c[1]) = [6..10]]));
        candidates := [];
        for index in [1..Length(classes)] do
            inversion := classes[index][1];
            sameCoset := Filtered([1..Length(classes)],
                                  i -> classes[i][1] * inversion in group);
            for selection in Combinations(sameCoset) do
                if index in selection then
                    markedSize := Sum(selection, i -> Length(classes[i]));
                    if Size(group) mod markedSize = 0 then
                        translations := Concatenation(List(selection,
                            i -> List(classes[i], x -> inversion * x)));
                        if Size(Group(translations)) = Size(group) then
                            Add(candidates, [markedSize, Size(group) / markedSize]);
                        fi;
                    fi;
                fi;
            od;
        od;

        if Size(top) = 2 then
            Assert(0, profile = [[60,true], [100,false]]);
            Assert(0, candidates = [[160,45], [160,45]]);
        elif IsCyclic(top) then
            Assert(0, profile = [[20,false], [120,true], [300,false]]);
            Assert(0, IsEmpty(candidates));
        elif Size(top) = 4 then
            Assert(0, profile = [[20,false], [300,false]]);
            Assert(0, IsEmpty(candidates));
        else
            Assert(0, IsEmpty(profile) and IsEmpty(candidates));
        fi;
        Print(StructureDescription(top), "  [class size, exchanges factors] ",
              profile, "  [marked size, stabilizer order] ", candidates, "\n");
    od;
end;

CheckOuterQuotients();
QUIT;
