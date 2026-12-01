# Exact factorization of ASL(3,3), in the row-vector affine convention.
# Tested with GAP 4.15.1. This does not enumerate the loop multiplication.
field := GF(3);;
extension := GF(27);;
zero := Zero(field);;
one := One(field);;
trace := x -> x + x^3 + x^9;;
tracePlane := Filtered(Elements(extension), x -> IsZero(trace(x)));;
firstVector := First(tracePlane, x -> not IsZero(x));;
basisVectors := [
    firstVector,
    First(tracePlane, x -> not x in [Zero(extension), firstVector, -firstVector]),
    First(Elements(extension), x -> not IsZero(trace(x)))
];;
fieldBasis := Basis(extension, basisVectors);;
actionMatrix := map -> List(basisVectors, x -> Coefficients(fieldBasis, map(x)));;
rotation := actionMatrix(x -> x * Z(27)^2);;
frobenius := actionMatrix(x -> x^3);;
singerNormalizer := Group(rotation, frobenius);;
linearGroup := SL(3,3);;
parabolic := Group(Filtered(Elements(linearGroup),
    a -> IsZero(a[1][3]) and IsZero(a[2][3])));;

levi := GL(2,3);;
quaternion := First(NormalSubgroups(levi), h -> Size(h) = 8 and not IsAbelian(h));;
pointGroup := SylowSubgroup(levi, 2);;
action := ActionHomomorphism(levi, RightCosets(levi, pointGroup), OnRight);;
Assert(0, Size(Image(action)) = 6 and Kernel(action) = quaternion);

affine := function(a, translation)
    local matrix, i;
    matrix := NullMat(4, 4, field);
    for i in [1..3] do
        matrix[i]{[1..3]} := a[i];
    od;
    matrix[4]{[1..3]} := translation;
    matrix[4][4] := one;
    return matrix;
end;;

# Label the three cosets by 0,1,2. The image of 0 is the translation
# coordinate in the row action of S3 = AGL(1,3).
lift := function(a)
    local restriction, permutation, displacement;
    restriction := a{[1,2]}{[1,2]};
    permutation := Image(action, restriction);
    displacement := ((1^permutation) - 1) * one;
    return affine(a, [zero, zero, displacement]);
end;;
generatorsP := SmallGeneratingSet(parabolic);;
Assert(0, ForAll(Cartesian(Elements(parabolic), generatorsP),
    pair -> (lift(pair[1]) * lift(pair[2]))[4][3] = lift(pair[1] * pair[2])[4][3]));

unit := IdentityMat(3, field);;
zeroVector := [zero, zero, zero];;
translationGenerators := List(unit, v -> affine(unit, v));;
translations := Group(translationGenerators);;
firstFactor := Group(Concatenation(List(generatorsP, lift), translationGenerators{[1,2]}));;
secondFactor := Group(List(GeneratorsOfGroup(singerNormalizer), a -> affine(a, zeroVector)));;
ambient := Group(Concatenation(GeneratorsOfGroup(firstFactor), GeneratorsOfGroup(secondFactor)));;

Assert(0, Size(singerNormalizer) = 39 and Order(rotation) = 13
    and Order(frobenius) = 3 and not IsAbelian(singerNormalizer));
Assert(0, Size(parabolic) = 432 and Size(Intersection(parabolic, singerNormalizer)) = 3);
Assert(0, Size(Intersection(firstFactor, translations)) = 9);
Assert(0, Size(firstFactor) = 3888 and Size(secondFactor) = 39);
Assert(0, Size(ambient) = 151632 and Size(Intersection(firstFactor, secondFactor)) = 1);
Assert(0, Size(ambient) = Size(firstFactor) * Size(secondFactor));
Assert(0, Size(Core(ambient, firstFactor)) = 1 and Size(Core(ambient, secondFactor)) = 1);
Print("GAP ", GAPInfo.Version, "  |X|=", Size(ambient), "  |Y|=", Size(firstFactor),
    "  |C|=", Size(secondFactor), "  |Y intersection C|=1  both cores trivial\n");
QUIT;
