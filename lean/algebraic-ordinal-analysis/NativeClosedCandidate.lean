import NativeClosedTm
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def ClosedCandidate (C : Nat) : Prop := ∀ t : Q B, setMem B C t → ClosedValue t

theorem witnessClosedCandidate {Y : Type} {a : Y → Assign.Map} {C : Y → Nat}
    (rich : Rich a) (c : Atom a (.set .nat) C) :
    Form B.table a (fun y => ClosedCandidate (B:=B) (C y)) := by
  apply allQ
  apply Form.arr
  · exact witnessMemberVar (Term.here B _) c.old
  · exact witnessClosedValue (fun t n => (rich t n).old) (Term.here B _)

def ClosedArr (C D : Nat) (f : Q B) : Prop :=
  ArrC C D f ∧ TmClosed f Aperture.PRA.Z Aperture.PRA.Z

def ClosedArrEq (C D E : Nat) : Prop := ∀ f : Q B, setMem B E f ↔ ClosedArr C D f

theorem witnessClosedArr {Y : Type} {a : Y → Assign.Map} {C D : Y → Nat} {f : Y → Q B}
    (rich : Rich a) (c : Atom a (.set .nat) C) (d : Atom a (.set .nat) D) (tf : Term a f) :
    Form B.table a (fun y => ClosedArr (C y) (D y) (f y)) :=
  Form.conj (witnessArrC rich c d tf)
    (witnessTmClosed rich tf (Term.fixed rich Aperture.PRA.Z) (Term.fixed rich Aperture.PRA.Z))

theorem witnessClosedArrEq {Y : Type} {a : Y → Assign.Map} {C D E : Y → Nat}
    (rich : Rich a) (c : Atom a (.set .nat) C) (d : Atom a (.set .nat) D) (e : Atom a (.set .nat) E) :
    Form B.table a (fun y => ClosedArrEq (B:=B) (C y) (D y) (E y)) := by
  apply allQ
  exact Form.iff (witnessMemberVar (Term.here B _) e.old)
    (witnessClosedArr (fun t n => (rich t n).old) c.old d.old (Term.here B _))

theorem closedArrExists (C D : Nat) : ∃ E, ClosedArrEq (B:=B) C D E := by
  have h : Predicate B (ClosedArr C D) := witnessClosedArr (root.next _)
      (Atom.fixed (.set .nat) C).old (Atom.fixed (.set .nat) D).old (Term.here B _)
  obtain ⟨E,hE⟩ := h.comprehension B.enough
  exact ⟨E,fun f => by unfold setMem; simpa only [lit_raw] using hE (raw f)⟩

theorem closedArrClosed (C D E : Nat) (h : ClosedArrEq (B:=B) C D E) : ClosedCandidate (B:=B) E :=
  fun f hf => ⟨((h f).mp hf).1.1,((h f).mp hf).2⟩

theorem compMonotone (C D : Nat) (h : ∀ f : Q B, setMem B C f → setMem B D f)
    (t : Q B) (ht : CComp C t) : CComp D t := by
  apply relCompInduct (canonicalCompRelation B) C (CComp D) _ _ _ t ht
  · exact witnessRelComp (canonicalCompRelation B) (root.next _) (Atom.fixed (.set .nat) D).old (Term.here B _)
  · intro f hv hm
    exact relCompValue (canonicalCompRelation B) D f hv (h f hm)
  · intro f hs hu
    exact relCompStep (canonicalCompRelation B) D f hs hu

theorem compValueMember (C : Nat) (t : Q B) (ht : CComp C t) (hv : CValue t) : setMem B C t := by
  have hP : Predicate B (fun t : Q B => CValue t → setMem B C t) :=
    Form.arr ((canonicalCompRelation B).valueWitness (root.next _) (Term.here B _))
      (witnessMemberVar (Term.here B _) (Atom.fixed (.set .nat) C).old)
  apply relCompInduct (canonicalCompRelation B) C _ hP _ _ t ht hv
  · intro _ _ hm _; exact hm
  · rintro f ⟨u,hu⟩ _ hv
    exact False.elim (valueNoTaskStep f hv.2 u hu.2.2)

theorem closedCompApp (C D E : Nat) (hE : ClosedArrEq (B:=B) C D E)
    (f x : Q B) (hf : CComp E f) (hx : CComp C x) : AppliedC D f x := by
  obtain ⟨F,hF⟩ := arrCandidateC (B:=B) C D
  have hf' := compMonotone E F (fun f hm => (hF f).mpr ((hE f).mp hm).1) f hf
  exact compAppCanonical C D F hF f x hf' hx

theorem closedCompLam (C D E : Nat) (hE : ClosedArrEq (B:=B) C D E)
    (f : Q B) (hc : Canon .term f) (hf : tagN f = Aperture.PRA.lit 1)
    (hclosed : TmClosed f Aperture.PRA.Z Aperture.PRA.Z)
    (hbody : ∀ a u : Q B, CValue a → setMem B C a → Canon .term u →
      SubTask a (l (r f)) u → CComp D u) : CComp E f := by
  obtain ⟨F,hF⟩ := arrCandidateC (B:=B) C D
  have hf' := compLamCanonical C D F hF f hc hf hbody
  have hv : CValue f := ⟨hc,.inl hf⟩
  exact relCompValue (canonicalCompRelation B) E f hv ((hE f).mpr ⟨(hF f).mp (compValueMember F f hf' hv),hclosed⟩)

def ClosedPoly {s : SortTy} (F : PolyFamily B s) (f : Q B) : Prop :=
  PolyC F f ∧ TmClosed f Aperture.PRA.Z Aperture.PRA.Z

def ClosedPolyEq {s : SortTy} (F : PolyFamily B s) (E : Nat) :=
  ∀ f : Q B, setMem B E f ↔ ClosedPoly F f

theorem closedPolyExists {s : SortTy} (F : PolyFamily B s) (hs : s.level < B.level) :
    ∃ E, ClosedPolyEq F E := by
  have h : Predicate B (ClosedPoly F) :=
    Form.conj (witnessPolyC F hs (root.next _) (Term.here B _))
      (witnessTmClosed (root.next _) (Term.here B _) (Term.fixed (root.next _) Aperture.PRA.Z)
        (Term.fixed (root.next _) Aperture.PRA.Z))
  obtain ⟨E,hE⟩ := h.comprehension B.enough
  exact ⟨E,fun f => by unfold setMem; simpa only [lit_raw] using hE (raw f)⟩

theorem closedPolyClosed {s : SortTy} (F : PolyFamily B s) (E : Nat) (h : ClosedPolyEq F E) :
    ClosedCandidate (B:=B) E := fun f hf => ⟨((h f).mp hf).1.1,((h f).mp hf).2⟩

theorem closedPolyGen {s : SortTy} (F : PolyFamily B s) (hs : s.level < B.level) (E : Nat)
    (hE : ClosedPolyEq F E) (f : Q B) (hcf : Canon .term f) (hf : tagN f = Aperture.PRA.lit 3)
    (hclosed : TmClosed f Aperture.PRA.Z Aperture.PRA.Z)
    (hbody : ∀ a : Q B, Canon .ty a → ∀ C : Ob s, ∀ D : Nat, F.rel a C D →
      ∀ u, Canon .term u → TmTySubN a (l (r f)) u Aperture.PRA.Z → CComp D u) :
    CComp E f := by
  obtain ⟨A,hA⟩ := polyCandidate F hs
  have hv : CValue f := ⟨hcf,.inr hf⟩
  have hh := polyGen F A hA f hcf hf hbody
  exact relCompValue (canonicalCompRelation B) E f hv ((hE f).mpr ⟨(hA f).mp (compValueMember A f hh hv),hclosed⟩)

theorem closedPolySpec {s : SortTy} (F : PolyFamily B s) (E D : Nat)
    (hE : ClosedPolyEq F E) (f a : Q B) (ha : Canon .ty a) (C : Ob s) (hF : F.rel a C D)
    (hf : CComp E f) : SpecAppliedC D f a :=
  compSpecCanonical D E f a ha (fun f _ h => ((hE f).mp h).1.2 a ha C D hF) hf

theorem closedCompAsk (C D E : Nat) (hE : ClosedArrEq (B:=B) C D E)
    (hC : ∀ k a : Q B, Canon .term a → ChurchTask k a → setMem B C a)
    (f : Q B) (hf : CComp E f) : AskedC D f := by
  obtain ⟨F,hF⟩ := arrCandidateC (B:=B) C D
  have hf' := compMonotone E F (fun f hm => (hF f).mpr ((hE f).mp hm).1) f hf
  exact compAskCanonical C D F hF hC f hf'

#print axioms closedCompApp
#print axioms closedCompLam
#print axioms closedPolyGen
#print axioms closedCompAsk
end
end NativeLongAsk.FinitePlan.Numeric
