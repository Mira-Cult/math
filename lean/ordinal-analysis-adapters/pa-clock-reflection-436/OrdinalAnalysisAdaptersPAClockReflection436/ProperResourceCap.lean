import OrdinalAnalysisAdaptersPAClockReflection436.ProperSuccessors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Retained numerical cap, separate from the end-sequent guard.
A resource cut deletes a literal, but may not erase the numerical
budget needed to select its absent premise. The cap also records
the fixed index of every inversion and all embedded source caps. -/
def coreCapStep (leafCap:PR 1):PR 2:=
  let q:=PR.proj (0:Fin 2)
  let w:=PR.proj (1:Fin 2)
  let t:=one tag q
  let A:=one dataP q
  let l:=lookupPrev w q (one leftP q)
  let r:=lookupPrev w q (one rightP q)
  let m:=one resourceBoundPR (one endP q)
  let cutIndex:=eqIf (one first A) (constant 2) (one second A)
    (eqIf (one first A) (constant 3) (one second A) .zero)
  let ext:=eqIf t (constant 1) A
    (eqIf t (constant 2) l
      (eqIf t (constant 3) (normMaxPR cutIndex (normMaxPR l r))
        (eqIf t (constant 4) (normMaxPR (one auxP q) l)
          (eqIf t (constant 5) (normMaxPR l r)
            (eqIf t (constant 6) l (eqIf t (constant 7) (one leafCap q) .zero))))))
  normMaxPR m ext

def coreCapPR (leafCap:PR 1):PR 1:=coursePR (coreCapStep leafCap)
def coreCap (leafCap:PR 1)(q:M):M:=at1 (coreCapPR leafCap) q
noncomputable def cutResourceIndex (A:M):M:=if F A=lit 2∨F A=lit 3 then G A else Z

noncomputable def capExt (leafCap:PR 1)(q:M)(old:M→M):M:=
  if tM q=lit 1 then dM q
  else if tM q=lit 2 then old (lM q)
  else if tM q=lit 3 then normMax (cutResourceIndex (dM q)) (normMax (old (lM q)) (old (rM q)))
  else if tM q=lit 4 then normMax (uM q) (old (lM q))
  else if tM q=lit 5 then normMax (old (lM q)) (old (rM q))
  else if tM q=lit 6 then old (lM q)
  else if tM q=lit 7 then at1 leafCap q
  else Z

theorem coreCapRaw (leafCap:PR 1)(q:M):
    coreCap leafCap q=normMax (resourceBound (endM q))
      (capExt leafCap q (fun p=>tableRead (at1 (tablePR (coreCapStep leafCap)) q) q p)) := by
  unfold coreCap coreCapPR
  rw [courseExact]
  let tab:=at1 (tablePR (coreCapStep leafCap)) q
  change at2 (coreCapStep leafCap) q tab=normMax (resourceBound (endM q))
    (capExt leafCap q (fun p=>tableRead tab q p))
  unfold coreCapStep capExt at2
  dsimp only
  simp only [normMaxExact,oneE,eqIfE',Equations.proj,constE,Equations.zero,
    Aperture.PRA.Packed.Course.lookupExact]
  have e0:push q (push tab Fin.elim0) 0=q:=rfl
  have e1:push q (push tab Fin.elim0) 1=tab:=rfl
  simp only [e0,e1,fE,gE,tableReadUnfold]
  unfold cutResourceIndex
  by_cases h2:F (dM q)=lit 2 <;> by_cases h3:F (dM q)=lit 3 <;>
    simp only [dM] at h2 h3 <;> simp only [h2,h3,true_or,or_true,false_or,ite_true,ite_false,
      resourceBound,endM,tM,lM,rM,uM,dM,show (lit 3:M)≠lit 2 from fun e=> (by decide : (3:Nat)≠2) (litInjective _ _ e)] <;> rfl

theorem capOld (leafCap:PR 1)(q p:M)(hp:p<ₚq):
    tableRead (at1 (tablePR (coreCapStep leafCap)) q) q p=coreCap leafCap p := by
  unfold tableRead tableReadPR at3 coreCap coreCapPR
  have e:=lookupValue (.proj 0) (.proj 1) (.proj 2) (push
    (at1 (tablePR (coreCapStep leafCap)) q) (push q (push p Fin.elim0))) (coreCapStep leafCap)
    (by simp only [Equations.proj];rfl) (by simp only [Equations.proj];exact hp)
  rw [Equations.proj] at e
  have e2:push (at1 (tablePR (coreCapStep leafCap)) q) (push q (push p Fin.elim0)) (2:Fin 3)=p:=rfl
  rw [e2] at e
  exact e

theorem coreCapEnd (leafCap:PR 1)(q:M):resourceBound (endM q)≤ₚcoreCap leafCap q := by
  rw [coreCapRaw]
  exact ((normMaxLe _ _ _).mp (leR _)).1

#print axioms coreCapRaw
#print axioms coreCapEnd
end PALogic.Spec.PA.Signed.Preproof
