import Mathlib.Data.Nat.Nth
import Mathlib.Computability.Primrec.List

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.NumericalReindex
open Primrec
noncomputable section

variable (p : Nat→Prop) [DecidablePred p]

theorem countPR (hp : PrimrecPred p) : Primrec (Nat.count p) := by
  exact (Primrec.list_length.comp ((Primrec.listFilter hp).comp Primrec.list_range)).of_eq (fun n => by simp [Nat.count,List.countP_eq_length_filter])

/-- Independent primitive-recursive numerical bound on the nth legal
code guarantees actual PR reindexing, not an arbitrary choice of an
enumeration of an infinite recursive set. -/
theorem nthPR (hp : PrimrecPred p) (inf : (Set.ofPred p).Infinite)
    (B : Nat→Nat) (hB : Primrec B) (cover : ∀ n, Nat.nth p n≤B n) :
    Primrec (Nat.nth p) := by
  let pred : Nat→Nat→Prop := fun n m => p m ∧ Nat.count p m=n
  let : DecidableRel pred := fun n m => inferInstanceAs (Decidable (p m ∧ Nat.count p m=n))
  have pr : PrimrecRel pred :=
    (hp.comp Primrec.snd).and (Primrec.eq.comp ((countPR p hp).comp Primrec.snd) Primrec.fst)
  refine (Primrec.nat_findGreatest hB pr).of_eq (fun n => ?_)
  have ok : pred n (Nat.nth p n) :=
    ⟨Nat.nth_mem_of_infinite inf n,Nat.count_nth_of_infinite inf n⟩
  have h := Nat.findGreatest_spec (cover n) ok
  exact (Nat.nth_count h.1).symm.trans (congrArg (Nat.nth p) h.2)

omit [DecidablePred p] in
theorem boundOfEndpoints (f : Nat→Nat) (mono : StrictMono f) (legal : ∀ n, p (f n)) :
    ∀ n, Nat.nth p n≤f n := fun _ => Nat.nth_le_of_strictMonoOn_of_mapsTo f
      (fun n _ => legal n) (mono.strictMonoOn _)

noncomputable def equiv (inf : (Set.ofPred p).Infinite) : Nat ≃ {n // p n} where
  toFun n := ⟨Nat.nth p n,Nat.nth_mem_of_infinite inf n⟩
  invFun x := Nat.count p x.val
  left_inv := Nat.count_nth_of_infinite inf
  right_inv x := Subtype.ext (Nat.nth_count x.property)

def relation (r : Nat→Nat→Prop) (a b : Nat) := r (Nat.nth p a) (Nat.nth p b)

theorem relationPR (hp : PrimrecPred p) (inf : (Set.ofPred p).Infinite)
    (B : Nat→Nat) (hB : Primrec B) (cover : ∀ n, Nat.nth p n≤B n)
    (r : Nat→Nat→Prop) [DecidableRel r] (hr : PrimrecRel r) :
    letI : DecidableRel (relation p r) := fun a b => inferInstanceAs (Decidable (r (Nat.nth p a) (Nat.nth p b)))
    PrimrecRel (relation p r) := by
  let : DecidableRel (relation p r) := fun a b => inferInstanceAs (Decidable (r (Nat.nth p a) (Nat.nth p b)))
  have e := nthPR p hp inf B hB cover
  exact hr.comp (e.comp Primrec.fst) (e.comp Primrec.snd)

noncomputable def relIso (inf : (Set.ofPred p).Infinite) (r : Nat→Nat→Prop) :
    relation p r ≃r Subrel r p := ⟨equiv p inf,by rfl⟩

#print axioms nthPR
#print axioms relationPR
end
end OrdinalAnalysisMathlib.NumericalReindex
