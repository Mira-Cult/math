import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphEquationReady
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA
open Aperture.PRA.Object (Tm Fm)

variable {M : Type} [Ops M] [Model M]

def modelSuccs (a : M) : Nat→M
  | 0=>a
  | k+1=>S (modelSuccs a k)

theorem modelSuccsAdd (a : M) (j k : Nat) :
    modelSuccs (modelSuccs a j) k=modelSuccs a (j+k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [modelSuccs,ih]

theorem praNumeralModel (ν : Nat→M) (k : Nat) : (praNumeral k).val ν=modelSuccs Z k := by
  induction k with
  | zero=>exact Tm.valZero ν
  | succ k ih=>simp [praNumeral,Tm.valSucc,modelSuccs,ih]

theorem praSuccsModel (ν : Nat→M) (t : Tm) (k : Nat) :
    (praSuccs t k).val ν=modelSuccs (t.val ν) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [praSuccs,Tm.valSucc,modelSuccs,ih]

theorem modelNTermAdd (ν : Nat→M) (v : NTerm) (k : Nat) :
    (praNTerm (v.add k)).val ν=modelSuccs ((praNTerm v).val ν) k := by
  cases k with
  | zero=>cases v <;> rfl
  | succ k=>
    cases v with
    | var i=>exact praSuccsModel ν _ (k+1)
    | num i=>
      simp only [NTerm.add,praNTerm,praNumeralModel]
      exact (modelSuccsAdd Z i (k+1)).symm
    | shifted i j=>
      simp only [NTerm.add,praNTerm,praSuccsModel,modelSuccsAdd,Tm.val]
      congr 1
      omega

theorem modelNTermSubst (ν : Nat→M) (v : NTerm) (f : Nat→NTerm) :
    (praNTerm (v.subst f)).val ν=(praNTerm v).val (fun i=>(praNTerm (f i)).val ν) := by
  cases v with
  | var i=>rfl
  | num k=>simp [NTerm.subst,praNTerm,praNumeralModel]
  | shifted i k=>
    change (praNTerm ((f i).add (k+1))).val ν=(praSuccs (.var i) (k+1)).val _
    rw [modelNTermAdd,praSuccsModel]
    rfl

theorem modelNTermRename (ν : Nat→M) (v : NTerm) (f : Nat→Nat) :
    (praNTerm (v.rename f)).val ν=(praNTerm v).val (ν ∘ f) := by
  rw [ntermRenameSub,modelNTermSubst]
  rfl

theorem modelLiteralArith (ν : Nat→M) (history : PR 2) (op : PR 3)
    (s : Nat) (args : List NTerm) (b : Bool) :
    (praLiteral history op (.arith s args b)).holds ν ↔
      if b then eval (runtimePredicatePR history op s args.length) (modelValuation args ν args.length)=Aperture.PRA.O
      else ¬eval (runtimePredicatePR history op s args.length) (modelValuation args ν args.length)=Aperture.PRA.O := by
  have h : (praArithAtom history op s args).holds ν ↔
      eval (runtimePredicatePR history op s args.length) (modelValuation args ν args.length)=Aperture.PRA.O := by
    unfold praArithAtom
    simp only [Fm.holds,Tm.valSucc,Tm.valZero,Tm.val]
    rw [modelValuationExact args ν args.length rfl]
    rfl
  cases b
  · exact not_congr h
  · exact h

theorem modelArithSubst (ν : Nat→M) (history : PR 2) (op : PR 3)
    (s : Nat) (args : List NTerm) (b : Bool) (f : Nat→NTerm) :
    (praLiteral history op ((.arith s args b : Formula).subst f)).holds ν ↔
      (praLiteral history op (.arith s args b)).holds (fun i=>(praNTerm (f i)).val ν) := by
  simp only [Formula.subst,modelLiteralArith]
  have aux (k : Nat) (he : k=args.length) :
      eval (runtimePredicatePR history op s k) (modelValuation (args.map (NTerm.subst f)) ν k)=
        eval (runtimePredicatePR history op s args.length) (modelValuation args (fun i=>(praNTerm (f i)).val ν) args.length) := by
    subst k
    congr 1
    funext i
    rw [modelValuationExact (args.map (NTerm.subst f)) ν args.length (List.length_map _),
      modelValuationExact args _ args.length rfl]
    simp only [List.get_eq_getElem,List.getElem_map]
    exact modelNTermSubst ν _ f
  rw [aux _ (List.length_map _)]

theorem modelArithRename (ν : Nat→M) (history : PR 2) (op : PR 3)
    (P : Formula) (hP : P.arithmeticLiteral) (f : Nat→Nat) :
    (praLiteral history op (P.rename f)).holds ν ↔ (praLiteral history op P).holds (ν ∘ f) := by
  cases P with
  | arith s args b=>
    rw [formulaRenameSub,modelArithSubst]
    rfl
  | _=>cases hP

def ModelEqualUnder (history : PR 2) (op : PR 3) (Δ : Sequent) (f g : Nat→NTerm) : Prop :=
  ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),
    (∀ A∈Δ,¬(praLiteral history op A).holds ν)→∀ i,(praNTerm (f i)).val ν=(praNTerm (g i)).val ν

theorem ModelEqualUnder.lift {history : PR 2} {op : PR 3} {Δ : Sequent} {f g : Nat→NTerm}
    (h : ModelEqualUnder history op Δ f g) (ha : ∀ A∈Δ,A.arithmeticLiteral) :
    ModelEqualUnder history op (Δ.map (Formula.rename Nat.succ)) (subLift f) (subLift g) := by
  intro M _ _ ν hN i
  cases i with
  | zero=>rfl
  | succ i=>
    change (praNTerm ((f i).rename Nat.succ)).val ν=(praNTerm ((g i).rename Nat.succ)).val ν
    rw [modelNTermRename,modelNTermRename]
    apply h M (ν ∘ Nat.succ)
    intro A hA hp
    exact hN _ (List.mem_map.mpr ⟨A,hA,rfl⟩) ((modelArithRename ν history op A (ha A hA) Nat.succ).mpr hp)

#print axioms modelArithSubst
#print axioms ModelEqualUnder.lift
end ParameterFreeReaders.Buchholz.ID.Candidates
