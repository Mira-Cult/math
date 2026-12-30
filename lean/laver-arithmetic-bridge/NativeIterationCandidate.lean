import NativeTySubSound
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def iterateAppPR : PR 3 :=
  .recN (.proj 1) (two forkPR (.proj 2) (two forkPR (.proj 0) (numeralPR 4)))

def iterateApp (k f a : X) := at3 iterateAppPR k f a

theorem iterateAppZero (f a : X) : iterateApp Z f a = a := by
  unfold iterateApp iterateAppPR at3
  rw [Equations.recZ,Equations.proj]
  rfl

theorem iterateAppNext (k f a : X) : iterateApp (S k) f a = appN f (iterateApp k f a) := by
  unfold iterateApp iterateAppPR at3
  rw [Equations.recS,twoE,twoE]
  simp only [Equations.proj,numeralModel]
  have e : dbl (lit 2 : X) = lit 4 := by
    unfold dbl
    change S (S Z) ⊕ₚ S (S Z) = _
    rw [addS,addS,addZ]
    rfl
  unfold appN forkN at2
  rw [e]
  rfl

end NativeLongAsk.FinitePlan.Numeric
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem iterateCandidate (C E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrC C C f)
    (f a : Q B) (hf : CValue f) (ha : CValue a)
    (hfm : setMem B E f) (ham : setMem B C a) (k : Q B) :
    Canon .term (iterateApp k f a) ∧ CComp C (iterateApp k f a) := by
  let P (k : Q B) := Canon .term (iterateApp k f a) ∧ CComp C (iterateApp k f a)
  have hP : Predicate B P := by
    have t := termPRA3 iterateAppPR (Term.here B base)
      (Term.fixed (root.next _) f) (Term.fixed (root.next _) a)
    exact Form.conj (witnessCanon (root.next _) .term t)
      (witnessRelComp (canonicalCompRelation B) (root.next _) ((Atom.fixed (.set .nat) C).old) t)
  have fc := relCompValue (canonicalCompRelation B) E f hf hfm
  have P0 : P 0 := by
    change Canon .term (iterateApp (0:Q B) f a) ∧ CComp C (iterateApp (0:Q B) f a)
    rw [← praZero,iterateAppZero]
    exact ⟨ha.1,relCompValue (canonicalCompRelation B) C a ha ham⟩
  have step (i : Q B) (hi : P i) : P (Numerics.S i) := by
    change Canon .term (iterateApp i f a) ∧ CComp C (iterateApp i f a) at hi
    change Canon .term (iterateApp (Numerics.S i) f a) ∧ CComp C (iterateApp (Numerics.S i) f a)
    rw [← praSucc,iterateAppNext]
    have hc := canonTermApp _ _ hf.1 hi.1
    exact ⟨hc,compAppCanonical C C E hE f (iterateApp i f a) fc hi.2 _ hc (appShape _ _)⟩
  exact inductionQ hP P0 step k

#print axioms iterateCandidate
end
end NativeLongAsk.FinitePlan.Numeric
