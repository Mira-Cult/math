import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralHistoryPRARoster
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Tm Fm)
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource (graphSymbol graphAtom)

variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def modelValuation (xs : List NTerm) (ν : Nat→M) (n : Nat) : Fin n→M :=
  fun i=>((xs.map (fun u=>(praNTerm u).val ν))[i.val]?).getD Aperture.PRA.Z

theorem modelValuationCons (v : NTerm) (xs : List NTerm) (ν : Nat→M) (n : Nat) :
    modelValuation (v::xs) ν (n+1)=push ((praNTerm v).val ν) (modelValuation xs ν n) := by
  funext i
  exact Fin.cases rfl (fun _=>rfl) i

theorem modelValuationExact (xs : List NTerm) (ν : Nat→M) (n : Nat) (h : xs.length=n) :
    modelValuation xs ν n = fun i=>(praNTerm (xs.get ⟨i.val,by omega⟩)).val ν := by
  funext i
  unfold modelValuation
  rw [List.getElem?_map,List.getElem?_eq_getElem (by omega : i.val<xs.length)]
  rfl

theorem modelNTermZero (ν : Nat→M) : (praNTerm (.num 0)).val ν=Aperture.PRA.Z := Tm.valZero ν

theorem modelNTermSucc (ν : Nat→M) (v : NTerm) :
    (praNTerm v.succ).val ν=S ((praNTerm v).val ν) := by
  cases v with
  | var i=>exact Tm.valSucc ν _
  | shifted i k=>exact Tm.valSucc ν _
  | num k=>exact Tm.valSucc ν _

theorem graphAtomModel (history : PR 2) (op : PR 3) {n : Nat} (f : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (v : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom f xs v)).holds ν ↔
      (praNTerm v).val ν=eval f (modelValuation xs ν n) := by
  subst n
  unfold graphAtom praLiteral praArithAtom
  simp only [ite_true,Fm.holds,Tm.valSucc,Tm.valZero]
  change eval (runtimePredicatePR history op (graphSymbol f) (xs.length+1))
    (fun i=>(praNTerm (v::xs)[i.val]).val ν)=Aperture.PRA.O ↔ _
  rw [graphSymbolPR]
  have h := Source.eqBitModel (M:=M) (.proj (0:Fin (xs.length+1)))
    (.comp f (fun i=>.proj i.succ))
    (fun i=>(praNTerm (v::xs)[i.val]).val ν)
  -- The PR code check is the original equality test on the graph output and evaluated arguments.
  change eval (eqBit _ _) (fun i=>(praNTerm (v::xs)[i.val]).val ν)=Aperture.PRA.O ↔ _
  rw [h]
  simp only [Equations.proj,Equations.comp,Fin.val_zero,List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
  rw [modelValuationExact xs ν xs.length rfl]
  rfl

theorem graphAtomNegModel (history : PR 2) (op : PR 3) {n : Nat} (f : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (v : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom f xs v).neg).holds ν ↔
      ¬(praNTerm v).val ν=eval f (modelValuation xs ν n) := by
  have e : praLiteral history op (graphAtom f xs v).neg=(praLiteral history op (graphAtom f xs v)).neg := rfl
  rw [e]
  exact not_congr (graphAtomModel history op f xs hxs v ν)

theorem eqAtomModel (history : PR 2) (op : PR 3) (a b : NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith eqSymbol [a,b] true)).holds ν ↔ (praNTerm a).val ν=(praNTerm b).val ν := by
  unfold praLiteral praArithAtom
  simp only [ite_true,Fm.holds,Tm.valSucc,Tm.valZero]
  change eval (eqBit (.proj (0:Fin 2)) (.proj 1)) (fun i=>(praNTerm [a,b][i.val]).val ν)=Aperture.PRA.O ↔ _
  rw [Source.eqBitModel]
  rw [Equations.proj,Equations.proj]
  rfl

theorem praClauseHolds (history : PR 2) (op : PR 3) (Δ : Sequent) (ν : Nat→M) :
    (praClause history op Δ).holds ν ↔ ∃ A∈Δ,(praLiteral history op A).holds ν := by
  induction Δ with
  | nil=>simp [praClause,Fm.holds]
  | cons A Δ ih=>
    simp only [praClause,Fm.holds,Fm.neg,List.mem_cons]
    change ((¬(praLiteral history op A).holds ν)→(praClause history op Δ).holds ν) ↔ _
    rw [ih]
    constructor
    · intro h
      by_cases ha:(praLiteral history op A).holds ν
      · exact ⟨A,Or.inl rfl,ha⟩
      · obtain ⟨B,hB,hPB⟩:=h ha
        exact ⟨B,Or.inr hB,hPB⟩
    · rintro ⟨B,hB,hPB⟩ hn
      rcases hB with rfl|hB
      · exact False.elim (hn hPB)
      · exact ⟨B,hB,hPB⟩

theorem atomicGuardsArith (Δ : Sequent) (ha : ∀ A∈Δ,A.arithmeticLiteral) : atomicGuards Δ=Δ := by
  unfold atomicGuards
  have he : Δ.filter onlyArith=Δ := List.filter_eq_self.mpr (fun A hA=>by
    have h:=ha A hA
    cases A <;> simp_all [Formula.arithmeticLiteral,onlyArith])
  rw [he]
  have hnil : Δ.flatMap (fun A=>List.filterMap (conflictGuard A) Δ)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro A hh
    obtain ⟨P,hP,hw⟩:=List.mem_flatMap.mp hh
    obtain ⟨Q,hQ,hc⟩:=List.mem_filterMap.mp hw
    obtain ⟨i,a,b,rfl,rfl,rfl⟩:=conflictGuardRead hc
    exact ha _ hP
  simp [hnil]

#print axioms graphAtomModel
#print axioms praClauseHolds
end ParameterFreeReaders.Buchholz.ID.Candidates
