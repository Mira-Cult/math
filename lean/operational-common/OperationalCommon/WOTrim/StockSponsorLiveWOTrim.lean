import OperationalCommon.WOPatch.StockSponsorLiveWOPatch


/-!
**Search terms** · deletion test for padding inside any accepted proof.
Minimize the count of forbidden cuts and then source nodes. The
extremality propagates down every scoped route. This is an existence
argument only and is absent from the operational compiler.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


open StockInferVisitBound (nodes)
variable {C D : Ctx} {p q : Pf} {z : Z3Source.Seq} {j : Nat} {P : Fm → Bool}

/-- Lexicographic minimization includes ordinary shortest proofs by
taking P constantly true. -/
structure Trim (P : Fm → Bool) (C : Ctx) (p : Pf) : Prop where
  cuts : ∀ x, infer C x = infer C p → count P p ≤ count P x
  tie : ∀ x, infer C x = infer C p → count P p = count P x → nodes p ≤ nodes x

theorem minOn {A : Type} (r : A → Prop) (f : A → Nat) {a : A} (h : r a) :
    ∃ y, r y ∧ ∀ x, r x → f y ≤ f x := by
  generalize e : f a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases u : ∃ x, r x ∧ f x < n
    · obtain ⟨x,v,w⟩ := u
      exact ih _ w v rfl
    · exact ⟨a,h,fun x v => Nat.le_of_not_gt (fun l => u ⟨x,v,e ▸ l⟩)⟩

theorem trim (P : Fm → Bool) (a : infer C p = some z) :
    ∃ q, infer C q = some z ∧ Trim P C q := by
  obtain ⟨y,v,f⟩ := minOn (fun x => infer C x = some z) (count P) a
  obtain ⟨q,⟨h,u⟩,l⟩ := minOn (fun x => infer C x = some z ∧ count P x = count P y)
    nodes (a := y) ⟨v,rfl⟩
  refine ⟨q,h,fun x e => ?_,fun x e w => ?_⟩
  · rw [u]
    exact f _ (e.trans h)
  · exact l _ ⟨e.trans h,w.symm.trans u⟩

theorem Trim.child (h : Trim P C p) (e : scopedChild (C,p) j = some (D,q)) :
    Trim P D q := by
  constructor
  · intro x i
    obtain ⟨_,w,_,z⟩ := congruent (P := P) e i
    have := h.cuts _ w
    omega
  · intro x i t
    obtain ⟨_,w,u,z⟩ := congruent (P := P) e i
    have := h.tie _ w (by omega)
    omega

theorem Trim.subproof (h : Trim P C p) {s}
    (e : lookupScope ⟨C,p⟩ s = some (D,q)) : Trim P D q := by
  induction s generalizing C p with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (C,p) = (D,q) from Option.some.inj e)
    exact h
  | cons j s ih =>
    change List.foldlM scopedChild (C,p) (j::s) = _ at e
    rw [List.foldlM_cons] at e
    cases u : scopedChild (C,p) j with
    | none => rw [u] at e; contradiction
    | some a =>
      obtain ⟨c,p⟩ := a
      rw [u] at e
      exact ih (h.child u) e

def all : Fm → Bool := fun _ => true

theorem uncharged (p : Pf) : count all p = 0 := by
  induction p <;> simp_all [count,all]

theorem Trim.shortest (h : Trim all C p) {x : Pf} (e : infer C x = infer C p) :
    nodes p ≤ nodes x :=
  h.tie x e (by rw [uncharged,uncharged])

/-- In particular, neither selected premise can be discarded by any
sequent-preserving modification saving a charged cut. -/
theorem Trim.pivotal {a : Fm} {l r : Pf} (h : Trim P C (.cut a l r))
    (b : P a = false) {x} (e : infer C x = infer C (.cut a l r)) :
    count P l + count P r < count P x := by
  have u := h.cuts x e
  rw [count,b] at u
  simp only [Bool.false_eq_true,↓reduceIte] at u
  omega

end Pivot

end StockSponsor.Live.WOEditor
