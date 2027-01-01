import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphModel
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Object (Tm Fm)
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource (graphSymbol graphAtom)

abbrev ClauseProof (history : PR 2) (op : PR 3) (Δ : Sequent) :=
  Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (praClause history op (atomicGuards Δ))

theorem clauseProofOfModel (history : PR 2) (op : PR 3) (Δ : Sequent)
    (ha : ∀ A∈Δ,A.arithmeticLiteral)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),
      ∃ A∈Δ,(praLiteral history op A).holds ν) :
    ClauseProof history op Δ := by
  unfold ClauseProof
  rw [atomicGuardsArith Δ ha]
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  exact (praClauseHolds history op Δ ν).mpr (law M ν)

theorem graphAxiomClausePRA (history : PR 2) (op : PR 3) {n : Nat} (f : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (v : NTerm)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),
      (praNTerm v).val ν=eval f (modelValuation xs ν n)) :
    ClauseProof history op [graphAtom f xs v] := by
  apply clauseProofOfModel _ _ _ (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν
  exact ⟨_,by simp,(graphAtomModel history op f xs hxs v ν).mpr (law M ν)⟩

theorem graphZeroClausePRA (history : PR 2) (op : PR 3) {n : Nat}
    (xs : List NTerm) (hxs : xs.length=n) : ClauseProof history op [graphAtom (PR.zero : PR n) xs (.num 0)] := by
  apply graphAxiomClausePRA _ _ _ xs hxs
  intro M _ _ ν
  rw [modelNTermZero,Equations.zero]

theorem graphSuccClausePRA (history : PR 2) (op : PR 3) (xs : List NTerm) (hxs : xs.length=1) :
    ClauseProof history op [graphAtom PR.succ xs (xs[0]?.getD (NTerm.num 0)).succ] := by
  apply graphAxiomClausePRA _ _ _ xs hxs
  intro M _ _ ν
  rw [modelNTermSucc]
  unfold S at1
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
  unfold modelValuation
  simp only [Fin.val_zero,List.getElem?_map,push]
  have hi:0<xs.length:=by omega
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem graphProjClausePRA (history : PR 2) (op : PR 3) {n : Nat}
    (i : Fin n) (xs : List NTerm) (hxs : xs.length=n) :
    ClauseProof history op [graphAtom (.proj i) xs (xs.get ⟨i.val,by omega⟩)] := by
  apply graphAxiomClausePRA _ _ _ xs hxs
  intro M _ _ ν
  rw [Equations.proj,modelValuationExact xs ν n hxs]

theorem graphRecZeroClausePRA (history : PR 2) (op : PR 3) {n : Nat} (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n) (y : NTerm) :
    ClauseProof history op [graphAtom (.recN b s) (.num 0::xs) y,(graphAtom b xs y).neg] := by
  apply clauseProofOfModel _ _ _ (by simp [graphAtom,Formula.neg,Formula.arithmeticLiteral])
  intro M _ _ ν
  classical
  by_cases h:(praNTerm y).val ν=eval b (modelValuation xs ν n)
  · refine ⟨_,by simp,(graphAtomModel history op (.recN b s) (.num 0::xs) (by simp [hxs]) y ν).mpr ?_⟩
    rw [modelValuationCons,modelNTermZero,Equations.recZ]
    exact h
  · exact ⟨_,by simp,(graphAtomNegModel history op b xs hxs y ν).mpr h⟩

theorem graphRecSuccClausePRA (history : PR 2) (op : PR 3) {n : Nat} (b : PR n) (s : PR (n+2))
    (xs : List NTerm) (hxs : xs.length=n) (k r y : NTerm) :
    ClauseProof history op [graphAtom (.recN b s) (k.succ::xs) y,
      (graphAtom (.recN b s) (k::xs) r).neg,(graphAtom s (r::k::xs) y).neg] := by
  apply clauseProofOfModel _ _ _ (by simp [graphAtom,Formula.neg,Formula.arithmeticLiteral])
  intro M _ _ ν
  classical
  by_cases hr:(praNTerm r).val ν=eval (PR.recN b s) (modelValuation (k::xs) ν (n+1))
  · by_cases he:(praNTerm y).val ν=eval s (modelValuation (r::k::xs) ν (n+2))
    · refine ⟨_,by simp,(graphAtomModel history op (.recN b s) (k.succ::xs) (by simp [hxs]) y ν).mpr ?_⟩
      rw [modelValuationCons,modelNTermSucc,Equations.recS]
      rw [modelValuationCons] at hr
      rw [modelValuationCons,modelValuationCons,hr] at he
      exact he
    · exact ⟨_,by simp,(graphAtomNegModel history op s (r::k::xs) (by simp [hxs]) y ν).mpr he⟩
  · exact ⟨_,by simp,(graphAtomNegModel history op (.recN b s) (k::xs) (by simp [hxs]) r ν).mpr hr⟩

theorem graphFunctionalClausePRA (history : PR 2) (op : PR 3) {n : Nat} (f : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (a b : NTerm) :
    ClauseProof history op [.arith eqSymbol [a,b] true,(graphAtom f xs a).neg,(graphAtom f xs b).neg] := by
  apply clauseProofOfModel _ _ _ (by simp [graphAtom,Formula.neg,Formula.arithmeticLiteral])
  intro M _ _ ν
  classical
  by_cases ha:(praNTerm a).val ν=eval f (modelValuation xs ν n)
  · by_cases hb:(praNTerm b).val ν=eval f (modelValuation xs ν n)
    · exact ⟨_,by simp,(eqAtomModel history op a b ν).mpr (ha.trans hb.symm)⟩
    · exact ⟨_,by simp,(graphAtomNegModel history op f xs hxs b ν).mpr hb⟩
  · exact ⟨_,by simp,(graphAtomNegModel history op f xs hxs a ν).mpr ha⟩

theorem graphCompositionClausePRA (history : PR 2) (op : PR 3) {n m : Nat}
    (f : PR m) (args : Fin m→PR n) (xs vals : List NTerm)
    (hxs : xs.length=n) (hvals : vals.length=m) (y : NTerm) :
    ClauseProof history op (graphAtom (.comp f args) xs y::(graphAtom f vals y).neg::
      List.ofFn (fun i : Fin m=>(graphAtom (args i) xs vals[i.val]).neg)) := by
  apply clauseProofOfModel _ _ _
  · intro A hA
    simp only [List.mem_cons,List.mem_ofFn] at hA
    rcases hA with rfl|rfl|⟨i,rfl⟩ <;> trivial
  intro M _ _ ν
  classical
  by_cases he:(praNTerm y).val ν=eval f (modelValuation vals ν m)
  · by_cases hs:∀ i : Fin m,(praNTerm vals[i.val]).val ν=eval (args i) (modelValuation xs ν n)
    · refine ⟨_,by simp,(graphAtomModel history op (.comp f args) xs hxs y ν).mpr ?_⟩
      rw [he,Equations.comp]
      congr 1
      rw [modelValuationExact vals ν m hvals]
      funext i
      exact hs i
    · obtain ⟨i,hi⟩:=Classical.not_forall.mp hs
      exact ⟨_,List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))),
        (graphAtomNegModel history op (args i) xs hxs vals[i.val] ν).mpr hi⟩
  · exact ⟨_,by simp,(graphAtomNegModel history op f vals hvals y ν).mpr he⟩

#print axioms graphZeroClausePRA
#print axioms graphRecSuccClausePRA
#print axioms graphFunctionalClausePRA
#print axioms graphCompositionClausePRA
end ParameterFreeReaders.Buchholz.ID.Candidates
