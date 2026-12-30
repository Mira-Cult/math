import PrimitiveDescent.Internal.PRDescentCongr

/-!
The one non-variable function inherited by the formula compiler is
queried at exactly one syntactically determined ordinary depth.
-/
namespace Aperture.Graded.PrimitiveDescent.Source
open Z3Source
variable {g : Nat}

def sink (s : SortTy) (i : Nat) : Fm → Nat
  | .bot | .mem _ _ _ | .all _ _ => 0
  | .eq _ a _ => if chosen s i a then 1 else 0
  | .neg _ | .and _ _ | .ex _ _ => 1
  | .or _ _ => 2
  | .imp _ a => 1 + sink s i a

theorem transExt (s : SortTy) {p q x y : E g} (l : Nat)
    (h : p l = x l) (k : q (l+1) = y (l+1)) :
    trans (.set s) p q l = trans (.set s) x y l := by
  simp only [trans,share,app,lam,h,k]

theorem sinkExt (s : SortTy) (i : Nat) (A : Fm) (ns : Env g) (e r u v : E g) (l : Nat)
    (h : u (l+sink (.set s) i A) = v (l+sink (.set s) i A)) :
    congrSet (.set s) A i ns e r u l = congrSet (.set s) A i ns e r v l := by
  induction A generalizing ns i e r u v l with
  | bot => exact h
  | eq t a b =>
    rw [sink] at h
    rw [congrSet,congrSet]
    split
    · apply transExt s _ _ rfl
      split <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,Nat.add_zero]
      exact transExt s _ rfl h
    · split <;> simp_all only [ite_true,ite_false,Bool.false_eq_true,Nat.add_zero]
      exact transExt s _ rfl h
  | mem t a b =>
    simp only [sink,Nat.add_zero] at h
    rw [congrSet,congrSet]
    split
    · simp only [app,h]
    · split
      · simp only [share,app,h]
      · exact h
  | neg | and | or | ex =>
    simp only [sink] at h
    simp only [congrSet,twice,app,lam,h]
  | all =>
    simp only [sink,Nat.add_zero] at h
    simp only [congrSet,share,app,h]
  | imp a b _ ih =>
    rw [sink,←Nat.add_assoc] at h
    simp only [congrSet,lam]
    apply congrArg Raw.Prog.bind
    apply ih
    simp only [app,h]

#print axioms sinkExt
end Aperture.Graded.PrimitiveDescent.Source