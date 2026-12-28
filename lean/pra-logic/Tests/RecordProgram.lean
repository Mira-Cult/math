import PRALogic.ModelAutomation.RecordProgram

namespace PRALogic.ModelAutomation.RecordProgramTests
open Aperture.Bridge Aperture.PRA
variable {M : Type} [Ops M] {k : Nat}

-- A client supplies the local model laws once, not a separate field theorem
-- for each record schema. The compiler itself stays a literal PR term.
theorem allThreePayloads (p : RecordProgram k) (c : RecordCodec M)
    (h : RecordProgram.Exact p c) (tag a b d : PR k) (v : Fin k → M)
    (i : Fin 3) : eval (p.field (p.node tag [a,b,d]) (i.val+1)) v = eval ([a,b,d].get i) v :=
  RecordProgram.payloadReadback h tag [a,b,d] v i

#print axioms RecordProgram.readback
#print axioms RecordProgram.allFields
#print axioms RecordProgram.nodeReadback
#print axioms RecordProgram.tagReadback
#print axioms RecordProgram.payloadReadback
#print axioms allThreePayloads
end PRALogic.ModelAutomation.RecordProgramTests
