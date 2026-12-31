import PRAL2BridgeMathlib436.LiteralFormulaScopeTransfer

/-! Exact literal satisfaction agreement for each atomic raw formula
constructor, from the proven numeric assignment-agreement guard. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def scopeP : PR 5 := .proj 4
def scopeA : PR 5 := .proj 3
def scopeB : PR 5 := .proj 2
def scopeC : PR 5 := .proj 1
def scopeD : PR 5 := .proj 0
def scopeLeft : PR 5 := formLeft scopeP
def scopeRight : PR 5 := formRight scopeP
def scopeBodyCode : PR 5 := formBody scopeP

theorem scopeMainRead {M : Type} [Ops M] [Model M] (xs : Fin 5→M) (h:eval scopeMain xs=O) :
    scopedInputs (xs 4) (xs 3) (xs 2) (xs 1) (xs 0) := by
  have r:=(scopeGuardIff (.proj 4 : PR 5) (.proj 3) (.proj 2) (.proj 1) (.proj 0) xs).mp h
  simpa only [Equations.proj] using r

theorem scopeTagRead {M : Type} [Ops M] [Model M] (tag : Nat) (xs : Fin 5→M)
    (h:eval (formTagTest scopeP tag) xs=O) : F (xs 4)=lit tag := by
  have r:=(formTagTestIff scopeP tag xs).mp h
  simpa only [scopeP,Equations.proj] using r

theorem scopeCode2Value (tag : Nat) (p a b c d : Term)
    (h : D T Γ (graph (formTagTest scopeP tag) (scopeArgs p a b c d) (.num 1))) :
    D T Γ (graph (code2 tag scopeLeft scopeRight) (scopeArgs p a b c d) p) := by
  apply (graphConditionalEquality (formTagTest scopeP tag) scopeP (code2 tag scopeLeft scopeRight) ?_ _ _ h).mp (eqRefl _)
  intro M _ _ xs hh
  rw [code2Model,scopeLeft,scopeRight,formLeft,formRight,formBody,oneE,oneE,oneE,oneE,scopeP,Equations.proj]
  change xs 4=pairN (lit tag) (pairN (F (G (xs 4))) (G (G (xs 4))))
  rw [decodePair,←scopeTagRead tag xs hh,decodePair]

theorem scopeCode1Value (tag : Nat) (p a b c d : Term)
    (h : D T Γ (graph (formTagTest scopeP tag) (scopeArgs p a b c d) (.num 1))) :
    D T Γ (graph (code1 tag scopeBodyCode) (scopeArgs p a b c d) p) := by
  apply (graphConditionalEquality (formTagTest scopeP tag) scopeP (code1 tag scopeBodyCode) ?_ _ _ h).mp (eqRefl _)
  intro M _ _ xs hh
  rw [code1Model,scopeBodyCode,formBody,oneE,scopeP,Equations.proj]
  change xs 4=pairN (lit tag) (G (xs 4))
  rw [←scopeTagRead tag xs hh,decodePair]

theorem scopeAtomicValid (tag : Nat) (ht:tag=0∨tag=1) (ts : Fin 5→Term)
    (ok:D T Γ (graph scopeMain ts (.num 1))) (te:D T Γ (graph (formTagTest scopeP tag) ts (.num 1))) :
    D T Γ ((termValid scopeLeft).compile ts) ∧ D T Γ ((termValid scopeRight).compile ts) := by
  have hL : D T Γ (graph (termValidProgram scopeLeft) ts (.num 1)) := by
    apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
    intro M _ _ xs hh htag
    apply (termValidModel _ _).mpr
    rw [scopeLeft,formLeft,formBody,oneE,oneE,scopeP,Equations.proj]
    exact (scopeAtomic tag ht _ _ _ _ _ (scopeMainRead xs hh) (scopeTagRead tag xs htag)).1
  have hR : D T Γ (graph (termValidProgram scopeRight) ts (.num 1)) := by
    apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
    intro M _ _ xs hh htag
    apply (termValidModel _ _).mpr
    rw [scopeRight,formRight,formBody,oneE,oneE,scopeP,Equations.proj]
    exact (scopeAtomic tag ht _ _ _ _ _ (scopeMainRead xs hh) (scopeTagRead tag xs htag)).2.1
  exact ⟨hL,hR⟩

theorem scopeAtomTest (tag : Nat) (ht:tag=0∨tag=1) (ts : Fin 5→Term)
    (ok:D T Γ (graph scopeMain ts (.num 1))) (te:D T Γ (graph (formTagTest scopeP tag) ts (.num 1))) :
    D T Γ (graph (atomTest tag scopeA scopeLeft scopeRight) ts (.num 1)) ↔
      D T Γ (graph (atomTest tag scopeC scopeLeft scopeRight) ts (.num 1)) := by
  let f:=atomTest tag scopeA scopeLeft scopeRight
  let g:=atomTest tag scopeC scopeLeft scopeRight
  let r:=andPR scopeMain (formTagTest scopeP tag)
  have rr : D T Γ (graph r ts (.num 1)) := by
    apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
    intro M _ _ xs a b
    simp only [r,andPRModel,a,b,ite_eq_right (show (O:M)≠Z from Equations.nz Z)]
  apply graphConditionalEquality r f g ?_ ts (.num 1) rr
  intro M _ _ xs hh
  have hb:eval (formTagTest scopeP tag) xs=O := by
    simp only [r,andPRModel] at hh
    by_cases e:eval scopeMain xs=Z
    · rw [ite_eq_left e] at hh;exact False.elim (Equations.nz Z hh.symm)
    · rwa [ite_eq_right e] at hh
  -- Recover the guard directly from its two conjuncts, using its Boolean range.
  have ha:eval scopeMain xs=O := by
    have no:eval scopeMain xs≠Z:=by intro e;simp only [r,andPRModel,ite_eq_left e] at hh;exact Equations.nz Z hh.symm
    rcases scopeGuardBoolean (.proj 4 : PR 5) (.proj 3) (.proj 2) (.proj 1) (.proj 0) xs with hz|ho
    · exact False.elim (no hz)
    · exact ho
  have facts:=scopeAtomic tag ht _ _ _ _ _ (scopeMainRead xs ha) (scopeTagRead tag xs hb)
  simp only [f,g,atomTestM]
  simp only [scopeA,scopeC,scopeLeft,scopeRight,formLeft,formRight,formBody,scopeP,oneE,Equations.proj]
  change (if (if tag=0 then termEvalM (xs 3) (F (G (xs 4)))=termEvalM (xs 3) (G (G (xs 4)))
    else termEvalM (xs 3) (F (G (xs 4)))<ₚtermEvalM (xs 3) (G (G (xs 4)))) then O else Z)=_
  rw [facts.2.2.1,facts.2.2.2]
  rfl

theorem scopeAtomicTruth {R S : Nat} (h:InstanceRules T Γ R S) (tag : Nat) (ht:tag=0∨tag=1)
    (p a b c d : Term) (ok:D T Γ (graph scopeMain (scopeArgs p a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP tag) (scopeArgs p a b c d) (.num 1))) :
    D T Γ (satAt S p a b) ↔ D T Γ (satAt S p c d) := by
  let ts:=scopeArgs p a b c d
  have cv:=scopeCode2Value tag p a b c d te
  obtain ⟨vl,vr⟩:=scopeAtomicValid tag ht ts ok te
  have l:=satValue S (code2 tag scopeLeft scopeRight) scopeA scopeB ts p a b cv (eqRefl _) (eqRefl _)
  have r:=satValue S (code2 tag scopeLeft scopeRight) scopeC scopeD ts p c d cv (eqRefl _) (eqRefl _)
  exact l.symm.trans ((computedAtomTruth h tag ht scopeA scopeB scopeLeft scopeRight ts vl vr).trans
    ((scopeAtomTest tag ht ts ok te).trans ((computedAtomTruth h tag ht scopeC scopeD scopeLeft scopeRight ts vl vr).symm.trans r)))

#print axioms scopeAtomicTruth
end L2Logic.CodedOmega.Literal.L2Transfer
