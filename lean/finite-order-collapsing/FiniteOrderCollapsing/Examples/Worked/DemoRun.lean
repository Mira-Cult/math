import FiniteOrderCollapsing.Examples.Worked.LeastClassDemo

namespace LeastClassDemo
open Z3Source FlatBH.GeneralProof FiniteTrace

def nodes : Pf → Nat
  | .id _ | .botL | .comp _ _ | .ext _ | .ind _ | .eqRefl _ _
  | .eqSubst _ _ _ _ | .pa _ => 1
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p
  | .orR1 _ p | .orR2 _ p | .allL _ _ _ p | .allR _ _ _ p | .exR _ _ _ p
  | .exL _ _ _ p => nodes p + 1
  | .cut _ p q | .impL p q | .andR p q | .orL p q => nodes p + nodes q + 1

def cuts : Pf → Nat
  | .id _ | .botL | .comp _ _ | .ext _ | .ind _ | .eqRefl _ _
  | .eqSubst _ _ _ _ | .pa _ => 0
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p
  | .orR1 _ p | .orR2 _ p | .allL _ _ _ p | .allR _ _ _ p | .exR _ _ _ p
  | .exL _ _ _ p => cuts p
  | .cut _ p q => cuts p + cuts q + 1
  | .impL p q | .andR p q | .orL p q => cuts p + cuts q

#eval (nodes proof, cuts proof)
#eval (reprStr proof).length
#eval FiniteTrace.OperatorCertificate.actualGrade (operator input)
#eval (bound? 3 proof statement).map FlatBH.Surface.level
#eval (run input 2 12).length
#eval traceTags input 2 12
#eval LazyMajorant.auditPath (sourceProgram input) (run input 2 12)
#eval (do let x ← lazyMark input (LazyMajorant.Shadow.start (sourceProgram input)); let s ← LazyMajorant.sourceStep 2 (LazyMajorant.Shadow.start (sourceProgram input)); let y ← lazyMark input s; return ordinalCompare y x)
end LeastClassDemo

