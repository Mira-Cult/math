import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalProofCompiler
/-! Resolve the literal numerical arithmetic leaves of the input
checker. Only Sigma1 induction and the genuine extra axioms
(Delta1 comprehension and WKL) remain separately typed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Ground.Negative
open L2Logic.ACA0 (AxCertificate)
abbrev InductionCompiler :=
  (Γ : List Ty)→Env Γ→(x : Nat)→(p : Form)→
    (AxCertificate.ind x p).Valid→RCA0.SigmaOne p→
    SequentCode Γ [] (AxCertificate.ind x p).conclusion

def InductionSound (c : InductionCompiler) : Prop :=
  ∀ Γ e x p v a, (c Γ e x p v a).Valid e

def arithmeticCode (ind : InductionCompiler) (Γ : List Ty) (e : Env Γ)
    (a : AxCertificate) (h : ArithmeticLeaf a) (v : a.Valid) (allowed : RCA0.Allowed a) :
    SequentCode Γ [] a.conclusion :=
  match a with
  | .pa1 _ | .pa2 _ _ | .pa3 _ | .pa4 _ _ | .pa5 _ | .pa6 _ _ | .ltZero _ | .ltSucc _ _=>
    SequentCode.closed (Pack.defaults Γ _)
  | .ind x p=>ind Γ e x p v allowed
  | .k1 .. | .k2 .. | .k3 .. | .all0Dist .. | .all0Vacuous .. | .all0Elim ..
  | .all1Dist .. | .all1Vacuous .. | .all1Elim .. | .eqRefl .. | .eqSubst .. | .arithComp .. =>
    False.elim (by cases h)

theorem arithmeticCode_valid (ind : InductionCompiler) (sound : InductionSound ind)
    (Γ : List Ty) (e : Env Γ) (a : AxCertificate) (h : ArithmeticLeaf a) (v : a.Valid)
    (allowed : RCA0.Allowed a) : (arithmeticCode ind Γ e a h v allowed).Valid e := by
  cases h with
  | pa1 t=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval]
  | pa2 t u=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval]
  | pa3 t=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval]
  | pa4 t u=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval,Nat.add_assoc]
  | pa5 t=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval]
  | pa6 t u=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval,Nat.mul_succ]
  | ltZero t=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,PALogic.Spec.PA.Term.eval]
  | ltSucc t u=>
    apply SequentCode.closedValid
    intro f ρ y
    cases y
    simp [holds,AxCertificate.conclusion,Form.iff,Form.and,Form.or,PALogic.Spec.PA.Term.eval]
    omega
  | ind x p=>exact sound Γ e x p v allowed

abbrev ExtraCompiler (wkl : Bool) :=
  (Γ : List Ty)→Env Γ→(p : Form)→RCA0.Extra wkl p→SequentCode Γ [] p

def ExtraSound {wkl : Bool} (c : ExtraCompiler wkl) : Prop :=
  ∀ Γ e p h, (c Γ e p h).Valid e

def sourceLeaves (wkl : Bool) (ind : InductionCompiler) (extra : ExtraCompiler wkl) :
    LeafCompiler (Obligation wkl) :=
  fun Γ e _ o=>match o with
    | .arithmetic a h v allowed=>arithmeticCode ind Γ e a h v allowed
    | .extra p h=>extra Γ e p h

theorem sourceLeaves_sound (wkl : Bool) (ind : InductionCompiler) (extra : ExtraCompiler wkl)
    (hs : InductionSound ind) (he : ExtraSound extra) : LeafSound (sourceLeaves wkl ind extra) := by
  intro Γ e p o
  cases o with
  | arithmetic a h v allowed=>exact arithmeticCode_valid ind hs Γ e a h v allowed
  | extra p h=>exact he Γ e p h

#print axioms arithmeticCode
#print axioms arithmeticCode_valid
#print axioms sourceLeaves_sound
end Ground.Elementary.Functional
