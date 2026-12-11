# GAP 4.15.1. Factor pairs of the degree-nine group PΓL(2,8).
# Run: gap --quitonbreak -q -b verify_psl2_eight_square.g
field := GF(8);;
points := Concatenation([infinity], AsList(field));;
asPermutation := map -> PermList(List(points, x -> Position(points, map(x))));;
affineMap := function(multiplier, offset)
    return asPermutation(function(x)
        if x = infinity then return infinity; fi;
        return multiplier * x + offset;
    end);
end;;
reciprocal := asPermutation(function(x)
    if x = infinity then return Zero(field); fi;
    if IsZero(x) then return infinity; fi;
    return x^-1;
end);;
frobenius := asPermutation(function(x)
    if x = infinity then return infinity; fi;
    return x^2;
end);;
linear := Group(affineMap(One(field), One(field)),
                affineMap(Z(8), Zero(field)), reciprocal);;
ambient := ClosureGroup(linear, frobenius);;
Assert(0, Size(linear) = 504 and Size(ambient) = 1512);
Assert(0, DerivedSubgroup(ambient) = linear);

# Both projections have order dividing 504 and map onto the field quotient.
classes := ConjugacyClassesSubgroups(ambient);;
Assert(0, Length(classes) = 25);
eligible := Filtered(List(classes, Representative),
                     a -> not IsSubgroup(linear, a) and 504 mod Size(a) = 0);;
rows := [];;
for first in eligible do
    for second in eligible do
        if Size(first) * Size(second) >= Size(ambient) then
            # Conjugates second^g, up to simultaneous conjugacy preserving first.
            positions := DoubleCosets(ambient, Normalizer(ambient, second),
                                      Normalizer(ambient, first));
            for position in positions do
                partner := second^Representative(position);
                overlap := Size(Intersection(first, partner));
                if Size(first) * Size(partner) = Size(ambient) * overlap then
                    Add(rows, [Size(first), Size(partner), overlap,
                               StructureDescription(first), StructureDescription(partner)]);
                    if Size(first) = 9 then
                        Assert(0, IsCyclic(first) and overlap = 1);
                        Assert(0, Size(Intersection(first, linear)) = 3);
                        Assert(0, Size(Intersection(partner, linear)) = 56);
                        for a in first do
                            for b in partner do
                                if a*b in linear and not (IsOne(a) and IsOne(b)) then
                                    Assert(0, not IsConjugate(ambient, a^-1, b));
                                fi;
                            od;
                        od;
                    fi;
                fi;
            od;
        fi;
    od;
od;
Assert(0, SortedList(List(rows, row -> row{[1..3]})) = [[9,168,1],[168,9,1]]);
Print("GAP ", GAPInfo.Version, ", 25 subgroup classes. Ordered factor pairs: ",
      rows, "\nNo marked-square collision.\n");
QUIT;
