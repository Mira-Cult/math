import OrdinalAnalysisAdaptersPAClockReflection436.DynamicSchedule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.Model.DynamicFund
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def leBit {k:Nat}(a b:PR k):PR k:=ltIf b a .zero (constant 1)
theorem leBitExact {k:Nat}(a b:PR k)(v:Fin k→M):eval (leBit a b) v=O↔eval a v≤ₚeval b v:=by
  unfold leBit
  rcases leOrLt (eval a v) (eval b v) with le|lt
  · rw [ltIfNo _ _ _ _ _ le,constE];simp [le];rfl
  · rw [ltIfYes _ _ _ _ _ lt,Equations.zero]
    have no:¬eval a v≤ₚeval b v:=fun h=>notLT _ (leTrans lt h)
    simp [no,show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem consLe (a b x y:M)(ha:a≤ₚx)(hb:b≤ₚy):consN a b≤ₚconsN x y:=by
  unfold consN pairN
  apply leSucc
  exact leTrans (leAddRight (triMono (leTrans (leAddRight ha b) (leAddLeft x hb))) b) (leAddLeft _ hb)
def slotLePR :PR 2:=leBit (two slotPR (.proj 0) (one first (.proj 1))) (two slotPR (.proj 0) (one second (.proj 1)))
theorem slotLeExact (i p q:M):at2 slotLePR i (pairN p q)=O↔slot i p≤ₚslot i q:=by
  unfold slotLePR at2
  rw [leBitExact]
  simp only [twoE,oneE,Equations.proj,fE,gE]
  change at2 slotPR i (F (pairN p q))≤ₚat2 slotPR i (G (pairN p q))↔_
  rw [fstPair,sndPair,slotExact,slotExact]
def pointLePR :PR 2:=eqIf (leBit (one widthCode (.proj 0)) (one widthCode (.proj 1))) (constant 1)
  (two (every slotLePR) (one widthCode (.proj 0)) (pair (.proj 0) (.proj 1))) .zero
def PointLe (p q:M):Prop:= width p≤ₚwidth q ∧ ∀i:M,i<ₚwidth p→slot i p≤ₚslot i q
theorem pointLeExact (p q:M):at2 pointLePR p q=O↔PointLe p q:=by
  unfold pointLePR at2
  rw [eqIfE',constE]
  let v:=push p (push q Fin.elim0)
  have h:eval (leBit (one widthCode (.proj 0)) (one widthCode (.proj 1))) v=O↔width p≤ₚwidth q:=by rw [leBitExact,oneE,oneE,Equations.proj,Equations.proj];rfl
  change (if eval _ v=lit 1 then eval _ v else eval (.zero :PR 2) v)=O↔_
  by_cases le:width p≤ₚwidth q
  · rw [ite_eq_left (show eval _ v=lit 1 from (h.mpr le))]
    simp only [twoE,oneE,Equations.proj,pairE]
    change at2 (every slotLePR) (width p) (pairN p q)=O↔_
    rw [everyIff]
    unfold PointLe
    simp only [slotLeExact,le,true_and]
  · rw [ite_eq_right (show eval _ v≠lit 1 from fun e=>le (h.mp e)),Equations.zero]
    simp [PointLe,le,show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
def pointBoundPR :PR 1:=eqIf (two pointLePR first second) (constant 1) (leBit first second) (constant 1)
theorem pointBoundExact (p q:M):at1 pointBoundPR (pairN p q)=O↔(PointLe p q→p≤ₚq):=by
  unfold pointBoundPR at1
  simp only [eqIfE',twoE,Equations.proj,fE,gE,fstPair,sndPair,constE]
  change (if at2 pointLePR (F (pairN p q)) (G (pairN p q))=(O:M) then eval (leBit first second) (push (pairN p q) Fin.elim0) else (O:M))=O↔_
  rw [fstPair,sndPair]
  by_cases h:PointLe p q
  · rw [ite_eq_left ((pointLeExact _ _).mpr h),leBitExact]
    change F (pairN p q)≤ₚG (pairN p q)↔_
    rw [fstPair,sndPair];simp [h]
  · rw [ite_eq_right (fun e=>h ((pointLeExact _ _).mp e))];simp [h]
theorem pointCodeBound (p q:M)(h:PointLe p q):p≤ₚq := by
  apply (pointBoundExact p q).mp
  have all:∀ z:M,at1 pointBoundPR z=O:=by
    apply strongBool1
    intro z ih
    let p:=F z;let q:=G z
    have eq:pairN p q=z:=decodePair _
    rw [←eq]
    apply (pointBoundExact _ _).mpr
    rintro ⟨wid,slots⟩
    rcases splitWord p with hz|⟨e,r,hp⟩
    · rw [hz];exact leZ _
    · rcases splitWord q with hz|⟨f,s,hq⟩
      · rw [hp,hz,widthCons,widthNil] at wid
        exact False.elim (noSuccZ _ wid)
      · have tail:PointLe r s:=by
          rw [hp,hq,widthCons,widthCons] at wid
          refine ⟨lePred wid,?_⟩
          intro i hi
          have bound:S i<ₚwidth p:=by rw [hp,widthCons];exact leSucc hi
          have h:=slots _ bound
          rw [hp,hq,slotS,slotS] at h;exact h
        have small:pairN r s<ₚz:=eq ▸ pairStrictBoth _ _ _ _ (hp ▸ consGrows e r) (hq ▸ consGrows f s)
        have rle: r≤ₚs:=(pointBoundExact _ _).mp (ih _ small) tail
        have bound:Z<ₚwidth p:=by rw [hp,widthCons];exact leSucc (leZ _)
        have ele:=slots Z bound
        rw [hp,hq,slotZ,slotZ] at ele
        rw [hp,hq]
        exact consLe _ _ _ _ ele rle
  exact all _
  exact h
#print axioms pointCodeBound
end Aperture.PRA.LiteralDiagonal.Model.DynamicFund
