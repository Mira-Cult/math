import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.LeastBeta

/-! Empty-context literal source equivalences are congruences for
both number and set quantification. No truth-to-proof shortcut. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T:Form→Prop} {Γ:List Form} {P Q R S:Form}
def Eqv (T:Form→Prop)(P Q:Form):Prop:=
  D T [] (.imp P Q) ∧ D T [] (.imp Q P)
namespace Eqv
theorem ofRules (forward:∀ Δ,D T Δ P→D T Δ Q)(reverse:∀ Δ,D T Δ Q→D T Δ P):Eqv T P Q:=
  ⟨introImp (forward [P] (hyp (by simp))),introImp (reverse [Q] (hyp (by simp)))⟩
theorem mp (h:Eqv T P Q)(d:D T Γ P):D T Γ Q:=L2Logic.ACA0.Context.mp (weaken h.1 (by simp)) d
theorem mpr (h:Eqv T P Q)(d:D T Γ Q):D T Γ P:=L2Logic.ACA0.Context.mp (weaken h.2 (by simp)) d
theorem refl (P:Form):Eqv T P P:=ofRules (fun _ d=>d) (fun _ d=>d)
theorem symm (h:Eqv T P Q):Eqv T Q P:=⟨h.2,h.1⟩
theorem trans (h:Eqv T P Q)(k:Eqv T Q R):Eqv T P R:=
  ofRules (fun _ d=>k.mp (h.mp d)) (fun _ d=>h.mpr (k.mpr d))
theorem neg (h:Eqv T P Q):Eqv T (.neg P) (.neg Q):=
  ⟨(under T []).contrapos h.2,(under T []).contrapos h.1⟩
theorem imp (h:Eqv T P Q)(k:Eqv T R S):Eqv T (.imp P R) (.imp Q S):=by
  constructor
  · apply introImp
    apply introImp
    exact k.mp (L2Logic.ACA0.Context.mp (hyp (by simp)) (h.mpr (hyp (by simp))))
  · apply introImp
    apply introImp
    exact k.mpr (L2Logic.ACA0.Context.mp (hyp (by simp)) (h.mp (hyp (by simp))))
theorem and (h:Eqv T P Q)(k:Eqv T R S):Eqv T (.and P R) (.and Q S):=
  (h.imp k.neg).neg
theorem all0 (h:Eqv T P Q)(x:Nat):Eqv T (.all0 x P) (.all0 x Q):=by
  constructor
  · apply introImp
    apply gen0 (h.mp (all0Self (x:=x) (hyp (by simp))))
    intro f hf
    simp only [List.nil_append,List.mem_singleton] at hf
    subst f
    simp [Form.freeNumVars]
  · apply introImp
    apply gen0 (h.mpr (all0Self (x:=x) (hyp (by simp))))
    intro f hf
    simp only [List.nil_append,List.mem_singleton] at hf
    subst f
    simp [Form.freeNumVars]
theorem all1 (h:Eqv T P Q)(X:Nat):Eqv T (.all1 X P) (.all1 X Q):=by
  constructor
  · apply introImp
    apply gen1 (h.mp (all1Self (X:=X) (hyp (by simp))))
    intro f hf
    simp only [List.nil_append,List.mem_singleton] at hf
    subst f
    simp [Form.freeSetVars]
  · apply introImp
    apply gen1 (h.mpr (all1Self (X:=X) (hyp (by simp))))
    intro f hf
    simp only [List.nil_append,List.mem_singleton] at hf
    subst f
    simp [Form.freeSetVars]
theorem ex0 (h:Eqv T P Q)(x:Nat):Eqv T (.ex0 x P) (.ex0 x Q):=(h.neg.all0 x).neg
theorem ex1 (h:Eqv T P Q)(X:Nat):Eqv T (.ex1 X P) (.ex1 X Q):=(h.neg.all1 X).neg
end Eqv
#print axioms Eqv.all0
#print axioms Eqv.all1
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
