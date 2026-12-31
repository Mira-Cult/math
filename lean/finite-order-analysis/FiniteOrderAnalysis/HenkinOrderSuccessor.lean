import FiniteOrderAnalysis.HenkinOrderClosure
import FiniteOrderAnalysis.Internal.ApertureDiagramSubtraction

/-! Adjoin a greatest element to an all-N PR order by reserving
code zero, with original element n represented by n+1. The same
construction is certified in every actual finite-order Henkin
diagram; no standardness of its numerical parameters is assumed. -/
namespace FiniteOrderAnalysis.HenkinOrderClosure
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open scoped Classical
noncomputable section

def successorOrder (p : PR 2) : PR 2 :=
  Aperture.Code.chooseZero (.proj 0) .zero
    (Aperture.Code.chooseZero (.proj 1) (Aperture.Code.inc .zero)
      (imageRel p Aperture.Code.pred))

theorem successorOrderExact (p : PR 2) (y x : Nat) :
    test (successorOrder p) y x =
      if y=0 then 0 else if x=0 then 1 else
        test p (Aperture.Code.unary Aperture.Code.pred y) (Aperture.Code.unary Aperture.Code.pred x) := by
  rw [show test (successorOrder p) y x = (if y=0 then 0 else if x=0 then 1 else test (imageRel p Aperture.Code.pred) y x) by
    unfold test successorOrder
    simp only [Aperture.Code.runChoose,Aperture.Code.runInc]
    rfl]
  rw [imageRelExact]

theorem successorModel (B : Base) (p : PR 2) (y x : Q B) :
    two (successorOrder p) y x =
      if y=0 then 0 else if x=0 then S 0 else
        two p (one Aperture.Code.pred y) (one Aperture.Code.pred x) := by
  unfold two successorOrder
  simp only [choose,evProj,evInc,evZero]
  change (if y=0 then 0 else if x=0 then S 0 else two (imageRel p Aperture.Code.pred) y x)=_
  rw [imageRelModel]
  rfl

theorem plusOneIndex (B : Base) (i : NumTm) :
    Equal B.table (.add (.succ .zero) i) i.succ := by
  apply (lit_eq (B:=B)).mp
  rw [lit_add,lit_next,lit_zero,lit_next,s_add,zero_add]

theorem successorTerminates (B : Base) (p : PR 2)
    (hp : Terminates B.table p) : Terminates B.table (successorOrder p) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  have tailNonzero (i x : NumTm) (hx : B.table.truth (record G (.add (.succ .zero) i) x)) :
      lit B x ≠ 0 := by
    obtain ⟨z,hz⟩:=c.1.1 i
    have h := (relation_iff B _ _ _).mp (c.2 i z x hz (moveTime (plusOneIndex B i) hx))
    rw [successorModel] at h
    intro zero
    rw [ite_eq_left zero] at h
    exact S_ne_zero _ h.symm
  obtain ⟨H,hH,hrel⟩ := projectTail B G Aperture.Code.pred (.succ .zero) c.1
  apply (chain.mpr ⟨H,hH,?_⟩) hp
  intro i x y hx hy
  obtain ⟨v,hv,ev⟩ := (hrel _ _).mp hx
  obtain ⟨u,hu,eu⟩ := (hrel _ _).mp hy
  have h := (relation_iff B _ _ _).mp
    (c.2 _ _ _ hv (moveTime (B:=B) (addNext _ B.enough (.succ .zero) i) hu))
  rw [successorModel,ite_eq_right (tailNonzero i.succ u hu),ite_eq_right (tailNonzero i v hv),eu,ev] at h
  exact (relation_iff B _ _ _).mpr h

/-- Literal source proof of the implication, not just a meta-level
operation on an assumed order type. -/
theorem successorImpStock {k : Nat} (hk : 2≤k) (p : PR 2) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[.imp (WO (formula p)) (WO (formula (successorOrder p)))]⟩ := by
  have fit : (Fm.imp (WO (formula p)) (WO (formula (successorOrder p)))).wf (Ctx.empty k)=true := by
    simp only [Fm.wf,Bool.and_eq_true]
    exact ⟨twoOrMore p hk,twoOrMore (successorOrder p) hk⟩
  apply (iffHenkin fit).mpr
  intro M
  exact (Says.arr (says M p) (says M (successorOrder p)) ⟨Ctx.empty k,by simp [Ctx.empty],fit⟩).mpr
    (successorTerminates ⟨k,hk,M⟩ p)

theorem successorStock {k : Nat} (hk : 2≤k) (p : PR 2)
    (hp : ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula p)]⟩) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (successorOrder p))]⟩ :=
  (iffStock _ hk).mpr fun M=>successorTerminates ⟨k,hk,M⟩ p ((iffStock _ hk).mp hp M)

#print axioms successorOrderExact
#print axioms successorModel
#print axioms successorTerminates
#print axioms successorImpStock
#print axioms successorStock
end
end FiniteOrderAnalysis.HenkinOrderClosure
