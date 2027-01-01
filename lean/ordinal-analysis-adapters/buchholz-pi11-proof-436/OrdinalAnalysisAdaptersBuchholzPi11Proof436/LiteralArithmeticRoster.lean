import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralHistoryMeaning
import PRAL2Bridge.PRAProgramsModelTransfer
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Tm Fm)
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2Form→Prop} {Γ : List L2Form}

def praNumeral : Nat→Tm
  | 0=>.zero
  | k+1=>(praNumeral k).succ

def praSuccs (t : Tm) : Nat→Tm
  | 0=>t
  | k+1=>(praSuccs t k).succ

def praNTerm : NTerm→Tm
  | .var i=>.var i
  | .shifted i k=>praSuccs (.var i) (k+1)
  | .num k=>praNumeral k

def praArithAtom (p : PR 2) (op : PR 3) (s : Nat) (args : List NTerm) : Fm :=
  .eq (.op (runtimePredicatePR p op s args.length) (fun i=>praNTerm args[i.val])) Tm.zero.succ

def praLiteral (p : PR 2) (op : PR 3) : Formula→Fm
  | .arith s args b=>if b then praArithAtom p op s args else (praArithAtom p op s args).neg
  | _=>.bot

def praClause (p : PR 2) (op : PR 3) : Sequent→Fm
  | []=>.bot
  | f::fs=>.imp (praLiteral p op f).neg (praClause p op fs)

theorem praNumeralGraph (ρ : Nat→PATerm) (k : Nat) :
    Deriv T Γ (termGraph (praNumeral k) ρ (.num k)) := by
  induction k with
  | zero=>exact termZeroGraph _
  | succ k ih=>exact termSuccGraph _ _ _ ih

theorem praSuccsGraph (ρ : Nat→PATerm) (t : Tm) (v : PATerm)
    (h : Deriv T Γ (termGraph t ρ v)) (k : Nat) :
    Deriv T Γ (termGraph (praSuccs t k) ρ (termSuccc v k)) := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact termSuccGraph _ _ _ ih

theorem praNTermGraph {n : Nat} (ts : Fin n→PATerm) (v : NTerm) :
    Deriv T Γ (termGraph (praNTerm v) (termAt ts) (ntermAt ts v)) := by
  cases v with
  | var i=>exact (termVar i (termAt ts) _ Γ).mpr (eqRefl _)
  | num k=>exact praNumeralGraph _ k
  | shifted i k=>exact praSuccsGraph _ _ _ ((termVar i (termAt ts) _ Γ).mpr (eqRefl _)) (k+1)

theorem implicationBot {T : L2Form→Prop} (P : L2Form) :
    FormEquiv T (.imp P Form.bot) (.neg P) := by
  constructor
  · apply introImp
    let Δ : List L2Form:=[.imp P Form.bot]
    -- In the presence of P→false, classical contradiction derives ¬P.
    have h : Deriv T (Δ++[.neg (.neg P)]) Form.bot := by
      have a : Deriv T (Δ++[.neg (.neg P)]) P :=
        (FormEquiv.doubleNeg _).mp (hyp (by simp))
      exact mp (hyp (by simp [Δ])) a
    exact fromFalse h
  · exact introImp (mp ((under T _).ex_falso P Form.bot) (hyp (p:=.neg P) (by simp)))

theorem praArithAtomRead {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    {n : Nat} (ts : Fin n→PATerm) (s : Nat) (args : List NTerm) :
    FormEquiv T (translate (termAt ts) (praArithAtom p op s args)) (litFormula p op ts (.arith s args true)) := by
  apply FormEquiv.ofDerives
  intro Γ
  have h := translateOpEqValues (T:=T) (Γ:=Γ) (runtimePredicatePR p op s args.length)
    (fun i=>praNTerm args[i.val]) Tm.zero.succ (termAt ts) (fun i=>ntermAt ts args[i.val]) (.num 1)
    (fun i=>praNTermGraph ts args[i.val]) (termSuccGraph (termAt ts) Tm.zero .zero (termZeroGraph _))
  exact h.trans (arithAtomReadback ts p op s args).symm

theorem praLiteralRead {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    {n : Nat} (ts : Fin n→PATerm) (A : Formula) (hA : A.arithmeticLiteral) :
    FormEquiv T (translate (termAt ts) (praLiteral p op A)) (litFormula p op ts A) := by
  cases A with
  | arith s args b=>
    cases b
    · exact (implicationBot _).trans (praArithAtomRead p op ts s args).neg
    · exact praArithAtomRead p op ts s args
  | _=>exact False.elim hA

theorem praClauseRead {n : Nat} (p : PR 2) (op : PR 3)
    (ts : Fin n→PATerm) (Δ : Sequent) (ha : ∀ A∈Δ,A.arithmeticLiteral)
    (d : Deriv T Γ (translate (termAt ts) (praClause p op Δ)))
    (neg : ∀ A∈Δ,Deriv T Γ (.neg (litFormula p op ts A))) :
    Deriv T Γ Form.bot := by
  induction Δ with
  | nil=>exact d
  | cons A Δ ih=>
    have a := (praLiteralRead (T:=T) p op ts A (ha A (by simp))).neg.mpr (neg A (by simp))
    have neg' := (implicationBot (translate (termAt ts) (praLiteral p op A))).mpr a
    exact ih (fun F hf=>ha F (List.mem_cons_of_mem _ hf)) (mp d neg') (fun F hf=>neg F (List.mem_cons_of_mem _ hf))

/-- Uniform actual proof-producing transfer of a finite rank-zero
arithmetic clause, if it has a literal PRA derivation. -/
theorem arithmeticRosterLiteral {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    (Δ : Sequent) (ha : ∀ A∈Δ,A.arithmeticLiteral)
    (d : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (praClause p op Δ)) :
    LiteralSequent T p op Δ := by
  intro n ts Γ hn
  exact praClauseRead p op ts Δ ha (lift (praLiteralTransfer d (termAt ts))) hn

/-- Model-generic arithmetic discharges a genuine object PRA proof by
the checked completeness theorem. Standard-Nat Boolean truth is
deliberately insufficient for this interface. -/
theorem arithmeticRosterModelLiteral {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    (Δ : Sequent) (ha : ∀ A∈Δ,A.arithmeticLiteral)
    (law : ∀ (M : Type) [Aperture.PRA.Ops M] [Aperture.PRA.Model M] (ν : Nat→M),
      (praClause p op Δ).holds ν) : LiteralSequent T p op Δ := by
  apply arithmeticRosterLiteral p op Δ ha
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  exact law M ν

#print axioms arithmeticRosterLiteral
#print axioms arithmeticRosterModelLiteral
end ParameterFreeReaders.Buchholz.ID.Candidates
