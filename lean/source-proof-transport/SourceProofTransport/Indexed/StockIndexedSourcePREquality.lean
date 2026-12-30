import SourceProofTransport.Indexed.StockIndexedSourcePRScope
import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceArena

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePREquality
open Aperture.Batch
open Aperture.KB (pack)
open StockIndexedUnifiedPRSourceArena (vecInjective)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node number term form seq)
open StockIndexedSourcePRScope (packVec)
open Z3Source

theorem packInj : Function.Injective pack := by
  intro a b h
  exact vecInjective (by simpa only [packVec] using h)

theorem nodeEq {l r : Nat} {a b : List Nat} :
    node l a=node r b ↔ l=r ∧ a=b := by
  constructor
  · intro e
    have e' := congrArg decode (Nat.add_right_cancel e)
    rw [decoded,decoded] at e'
    exact ⟨congrArg Prod.fst e',packInj (congrArg Prod.snd e')⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem numberInj : Function.Injective number := by
  intro a
  induction a <;> intro z e <;> cases z <;>
    simp [number,nodeEq,List.cons.injEq] at e ⊢ <;> try contradiction
  all_goals first | exact e | solve_by_elim | (rcases e with ⟨x,y⟩; constructor <;> solve_by_elim)

theorem termInj : Function.Injective term := by
  intro a b e
  cases a <;> cases b <;> simp [term,nodeEq,List.cons.injEq] at e ⊢ <;> try contradiction
  · exact numberInj e
  · exact ⟨SortTy.level_injective e.1,e.2⟩

theorem formInj : Function.Injective form := by
  intro a
  induction a <;> intro b e <;> cases b <;> simp [form,nodeEq,List.cons.injEq] at e ⊢ <;> try contradiction
  all_goals first | exact e | exact termInj e | solve_by_elim |
    (rcases e with ⟨x,y,z⟩; exact ⟨SortTy.level_injective x,termInj y,termInj z⟩) |
    (rcases e with ⟨x,y⟩; constructor <;> first | exact SortTy.level_injective x | solve_by_elim)

theorem listFormInj : Function.Injective (fun a : List Fm => pack (a.map form)) := by
  intro a b h
  have e := packInj h
  clear h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a p ih =>
    cases b with
    | nil => simp at e
    | cons b q =>
      simp only [List.map_cons,List.cons.injEq] at e
      rw [formInj e.1,ih e.2]

theorem seqInj : Function.Injective seq := by
  rintro ⟨LA,LB⟩ ⟨RA,RB⟩ h
  have e := packInj h
  simp only [List.cons.injEq,and_true] at e
  rw [listFormInj e.1,listFormInj e.2]

#print axioms seqInj
#print axioms formInj
end StockIndexedSourcePREquality
