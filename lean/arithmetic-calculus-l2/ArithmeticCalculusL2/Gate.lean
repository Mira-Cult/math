import ArithmeticCalculus.Scope
set_option autoImplicit false
namespace ArithmeticCalculusL2
open Z3Source
def arith : Fm → Bool
  | .bot | .eq .. | .mem .. => true
  | .neg a => arith a
  | .imp a b | .and a b | .or a b => arith a && arith b
  | .all .nat a | .ex .nat a => arith a
  | .all _ _ | .ex _ _ => false


namespace Scoped.Aca
def ACA : Pf → Prop
  | .comp .nat a | .ind a => ArithmeticCalculusL2.arith a=true
  | .comp _ _ => False
  | .cut _ p q | .impL p q | .andR p q | .orL p q => ACA p ∧ ACA q
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p |
    .allL _ _ _ p | .allR _ _ _ p | .exL _ _ _ p | .exR _ _ _ p => ACA p
  | _ => True


end Scoped.Aca
end ArithmeticCalculusL2
