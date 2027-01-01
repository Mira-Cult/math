import FirstOnly
import ModeAcaFirstTotal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2
open Z3Source Subclock.Deduction Subclock.Deduction.Aca Subclock.FiniteType.Extract
theorem firstArithOriginal (a:Fm):arith a=Subclock.arith a:=by
 induction a with
 | all s a ih | ex s a ih=>cases s <;> simp [arith,Subclock.arith,ih]
 | _=>simp [arith,Subclock.arith, *]
theorem firstGateMono {l L:Nat}(h:l≤L)(n r:Nat)(p:Pf):
 FirstOrderGate l n r p→FirstOrderGate L n r p:=by
 intro ok
 induction p generalizing n r with
 | cut a p q ihp ihq=>exact ⟨ok.1,ihp n r ok.2.1,ihq n r ok.2.2⟩
 | impL p q ihp ihq | andR p q ihp ihq | orL p q ihp ihq=>exact ⟨ihp n r ok.1,ihq n r ok.2⟩
 | wkL a p ih | wkR a p ih | ctrL p ih | ctrR p ih | unfocusL a p ih | unfocusR a p ih | negL p ih | negR p ih | impR p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih=>exact ih n r ok
 | allL s a w p ih | exR s a w p ih=>cases s with
   | nat=>exact ih n r ok
   | set _=>contradiction
 | allR s a side p ih | exL s a side p ih=>cases s with
   | nat=>exact ih (n+1) r ok
   | set _=>contradiction
 | ind a=>exact ⟨ok.1,Nat.le_trans ok.2 h⟩
 | eqSubst s a b f=>cases s with
   | nat=>exact ok
   | set _=>contradiction
 | eqRefl s t=>cases s with
   | nat=>trivial
   | set _=>contradiction
 | id _ | botL | pa _=>trivial
 | comp _ _ | ext _=>contradiction
theorem firstOnlyCap (n r:Nat)(p:Pf)(h:FirstOnly p):∃ l,FirstOrderGate l n r p:=by
  induction p generalizing n r with
  | cut a p q ihp ihq =>
    obtain ⟨l,hl⟩:=ihp n r h.2.1
    obtain ⟨L,hL⟩:=ihq n r h.2.2
    exact ⟨max l L,(firstArithOriginal a) ▸ h.1,firstGateMono (Nat.le_max_left _ _) n r p hl,firstGateMono (Nat.le_max_right _ _) n r q hL⟩
  | impL p q ihp ihq | andR p q ihp ihq | orL p q ihp ihq =>
    obtain ⟨l,hl⟩:=ihp n r h.1
    obtain ⟨L,hL⟩:=ihq n r h.2
    exact ⟨max l L,firstGateMono (Nat.le_max_left _ _) n r p hl,firstGateMono (Nat.le_max_right _ _) n r q hL⟩
  | wkL a p ih | wkR a p ih | ctrL p ih | ctrR p ih | unfocusL a p ih | unfocusR a p ih | negL p ih | negR p ih | impR p ih | andL1 a p ih | andL2 a p ih | orR1 a p ih | orR2 a p ih =>
    exact ih n r h
  | allL s a w p ih | exR s a w p ih =>
    cases s with
    | nat=>exact ih n r h
    | set _=>contradiction
  | allR s a side p ih | exL s a side p ih =>
    cases s with
    | nat=>exact ih (n+1) r h
    | set _=>contradiction
  | ind a=>exact ⟨_,(firstArithOriginal a) ▸ h,Nat.le_refl _⟩
  | eqSubst s x y a=>cases s with
    | nat=>
      refine ⟨0,?_⟩
      change Subclock.arith a=true
      exact (firstArithOriginal a) ▸ h
    | set _=>contradiction
  | eqRefl s a=>cases s with
    | nat=>exact ⟨0,trivial⟩
    | set _=>contradiction
  | id _ | botL | pa _=>exact ⟨0,trivial⟩
  | comp _ _ | ext _ => contradiction
#print axioms firstOnlyCap
end ArithmeticCalculusL2
