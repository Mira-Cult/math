# Factor-preserving involutions and regular subgroups for AGL(3,2).
# Tested with GAP 4.15.1. Construct the action directly on the eight points.
field := GF(2);;
points := Tuples(Elements(field), 3);;
asPermutation := map -> PermList(List(points, x -> Position(points, map(x))));;
translations := Group(List(IdentityMat(3,field), v -> asPermutation(x -> x+v)));;
linear := Group(List(GeneratorsOfGroup(GL(3,2)), m -> asPermutation(x -> x*m)));;
affine := ClosureGroup(linear, translations);;
Assert(0, Size(linear)=168 and Size(translations)=8 and Size(affine)=1344);
Assert(0, PCore(affine,2)=translations and Centralizer(affine,translations)=translations);
Assert(0, IsTrivial(Centre(affine)));

automorphisms := AutomorphismGroup(affine);;
inner := InnerAutomorphismsAutomorphismGroup(automorphisms);;
involutions := Filtered(ConjugacyClasses(automorphisms), c -> Order(Representative(c))<=2);;
profile := SortedList(List(involutions,
    c -> [Order(Representative(c)), Size(c), Representative(c) in inner]));;
Assert(0, Size(automorphisms)=2688 and Size(inner)=1344);
Assert(0, profile=[[1,1,true],[2,7,true],[2,8,false],[2,84,true]]);
outerClass := First(involutions, c -> not Representative(c) in inner);;
for automorphism in Elements(outerClass) do
    Assert(0, ForAll(GeneratorsOfGroup(translations), x -> Image(automorphism,x)=x));
od;

classes := ConjugacyClasses(affine);;
labels := Filtered(classes, c -> Order(Representative(c))<=2);;
SortBy(labels, Size);
Assert(0, List(labels,Size)=[1,7,42,42]);
Assert(0, Set(Elements(labels[2]))=Difference(Set(Elements(translations)),[One(affine)]));
quotient := NaturalHomomorphismByNormalSubgroup(affine, translations);;
required := Set(Concatenation(List(
    Filtered(classes, c -> Order(Representative(c)) in [1,2,3]), Elements)));;
for label in labels{[3,4]} do
    Assert(0, ForAll(Elements(label), x -> Order(Image(quotient,x))=2));
    elements := Elements(label);;
    square := Set(ListX(elements,elements,{x,y} -> x*y));;
    Assert(0, Size(square)=484 and IsSubset(square,required));
od;
Assert(0, 92^2*49 < 1344^2 and (64+2*84*8)*1176 < 1344^2);
# Four low-low pairs, then two high-singleton pairs in each orientation.
weights := [1,7,7,49,42,42,42,42];;
possible := [];;
for mask in [0..255] do
    bits := List([0..7], i -> QuoInt(mask,2^i) mod 2);;
    if bits[5]+bits[6]>0 and bits[7]+bits[8]>0 then
        Add(possible, Sum([1..8], i -> bits[i]*weights[i]));
    fi;
od;
Assert(0, Maximum(possible)=232 and not 192 in possible);
Print("GAP ", GAPInfo.Version, "  |Aut(X)|=", Size(automorphisms),
    "  outer involutions fixing V pointwise: ", Size(outerClass),
    "  both high class squares have size 484\n");

# Every regular subgroup has 2-power linear image, conjugate into the fixed
# Sylow by a linear conjugator. Fuse the subgroups using the full linear group.
sylow := ClosureGroup(translations, SylowSubgroup(linear,2));;
Assert(0, Size(sylow)=64);
regularClasses := Filtered(ConjugacyClassesSubgroups(sylow),
    c -> Size(Representative(c))=8 and IsTransitive(Representative(c),[1..8]));;
regular := Set(Concatenation(List(regularClasses, Elements)));;
remaining := ShallowCopy(regular);;
rows := [];;
while not IsEmpty(remaining) do
    subgroup := remaining[1];;
    orbit := Set(Orbit(linear,subgroup,OnPoints));;
    inSylow := Intersection(orbit,regular);;
    Assert(0, subgroup in inSylow);
    Add(rows,[Size(Image(quotient,subgroup)),StructureDescription(subgroup),
              Size(orbit),Size(inSylow)]);
    remaining := Difference(remaining,inSylow);;
od;
Sort(rows);
Assert(0, Size(regularClasses)=14 and Size(regular)=28);
Assert(0, rows=[[1,"C2 x C2 x C2",1,1],[2,"C4 x C2",21,5],[2,"D8",42,10],
    [4,"C2 x C2 x C2",7,1],[4,"C4 x C2",21,3],[4,"C4 x C2",42,2],
    [4,"Q8",14,2],[8,"D8",84,4]]);
Assert(0, Sum(rows,r -> r[4])=Size(regular) and Sum(rows,r -> r[3])=232);
Print("Regular subgroup rows [projection, type, linear orbit, in Sylow]:\n",rows,
    "\nSeven nontranslation orbits.\n");
QUIT;
