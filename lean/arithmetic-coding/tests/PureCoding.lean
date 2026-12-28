import ArithmeticCoding

open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.KB Aperture.PRA.Object

#check_failure Aperture.Tree
#check_failure Aperture.KB.valid
#check_failure Aperture.PRA.Object.Derives
#check_failure Aperture.Code.Transition

example : decode (encode 17 29) = (17, 29) := decoded _ _
example : unpack (pack [4,2,7]) = [4,2,7] := unpack_pack _
example : test plus 2 3 = 5 := runPlus _ _
example : test remainder 21 4 = 1 := runRem _ _
example {k} {f g : PR k} (h : prCode f = prCode g) : f = g := prInj h
#print axioms decoded
#print axioms unpack_pack
#print axioms prInj
#print axioms runMap
