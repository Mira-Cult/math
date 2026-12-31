import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostParameter
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code FiniteTrace.LazyNumeric

def canonicalReceiptPR : PR 1 := mkPR 0 [field 1 (.proj 0),field 2 (.proj 0)]
def canonicalMarkPR : PR 1 :=
  let a : PR 1 := .proj 0
  let x := field 1 a
  let r := one canonicalReceiptPR (field 2 a)
  chooseZero (field 0 a) (mkPR 0 [x,r]) (mkPR 1 [x,r])
def markPayloadPR : PR 1 := chooseZero (field 0 (.proj 0)) .zero (field 1 (.proj 0))
def costSupportPR : PR 2 :=
  two supportPR (.proj 0) (one (mapAllPR markPayloadPR) (.proj 1))
def costValidPR (e : Nat) : PR 2 :=
  eqIf (one (mapAllPR canonicalMarkPR) (.proj 1)) (.proj 1)
    (one (rootValidPR e) (.proj 1)) .zero
end ClassicalBuchholz.DecoratedWordNumeric

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullObject.Words (packedPush)
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z O at1 at2 at3)
noncomputable section
variable {B : Base}

theorem canonicalReceiptE (r : Q B) : at1 canonicalReceiptPR r=nodeM 0 [fieldM 1 r,fieldM 2 r] := by
  unfold canonicalReceiptPR at1
  simp only [mkPRE,List.map_cons,List.map_nil,fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]

theorem canonicalMarkE (a : Q B) : at1 canonicalMarkPR a=if fieldM 0 a=Z then
    nodeM 0 [fieldM 1 a,at1 canonicalReceiptPR (fieldM 2 a)] else
    nodeM 1 [fieldM 1 a,at1 canonicalReceiptPR (fieldM 2 a)] := by
  unfold at1 canonicalMarkPR
  simp only [Aperture.PRA.chooseE,condIf,mkPRE,List.map_cons,List.map_nil,fieldE',Aperture.PRA.oneE,
    Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem canonicalMarkExact (a : Q B) : at1 canonicalMarkPR a=a↔CanonMark a := by
  rw [canonicalMarkE,canonicalReceiptE]
  constructor
  · intro h
    split at h
    · have er:=congrArg (fieldM 2) h
      simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at er
      exact ⟨er.symm,.inl (h.symm.trans (by rw [er]))⟩
    · have er:=congrArg (fieldM 2) h
      simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at er
      exact ⟨er.symm,.inr (h.symm.trans (by rw [er]))⟩
  · rintro ⟨hr,h|h⟩
    · have e:=congrArg (fieldM 0) h
      simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some] at e
      change fieldM 0 a=Z at e
      rw [ite_eq_left e,←hr,←h]
    · have e:=congrArg (fieldM 0) h
      simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some] at e
      have ne : fieldM 0 a≠Z := fun z=>Aperture.PRA.Equations.nz (Z:Q B) (e.symm.trans z)
      rw [ite_eq_right ne,←hr,←h]

theorem payloadE (a : Q B) : at1 markPayloadPR a=if fieldM 0 a=Z then Z else fieldM 1 a := by
  unfold at1 markPayloadPR
  simp only [Aperture.PRA.chooseE,condIf,fieldE',Aperture.PRA.Equations.zero,Aperture.PRA.Equations.proj,
    Aperture.PRA.push,Fin.cases_zero]

theorem mapMember (M : Membership B) (f : PR 1) :
    ∀ w p,M.has (mapM f w) p↔∃ a,M.has w a∧at1 f a=p := by
  apply strongInduction (P:=fun w=>∀ p,M.has (mapM f w) p↔∃ a,M.has w a∧at1 f a=p)
  · apply allQ
    let w:=(Term.here B base).old (s:=.nat)
    let p:=Term.here B (ext .nat base)
    let h:=(root.next .nat).next .nat
    let l:=M.visible h (Term.one (mapAllPR f) w) p
    have r : Form B.table (ext .nat (ext .nat base))
        (fun z=>∃ a,M.has (lit B z.2.1) a∧at1 f a=lit B z.1) := by
      apply someQ
      let a:=Term.here B (ext .nat (ext .nat base))
      exact Form.conj (M.visible (h.next .nat) w.old a) (same (Term.one f a) p.old)
    exact (Form.conj (Form.arr l r) (Form.arr r l)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih p
    rcases word w with e|⟨a,t,rfl⟩
    · subst w
      rw [←zeroExact B,mapNilM,zeroExact B]
      simp [M.zero]
    · rw [←packedPush,mapConsM,packedPush,packedPush,M.cons,ih t (tail_lt _ _)]
      constructor
      · rintro (e|⟨b,h,g⟩)
        · exact ⟨a,(M.cons _ _ _).mpr (.inl rfl),e⟩
        · exact ⟨b,(M.cons _ _ _).mpr (.inr h),g⟩
      · rintro ⟨b,h,g⟩
        rcases (M.cons _ _ _).mp h with e|h
        · exact .inl (by rw [e];exact g)
        · exact .inr ⟨b,h,g⟩

theorem mapFixed (M : Membership B) (f : PR 1) :
    ∀ w,mapM f w=w↔∀ a,M.has w a→at1 f a=a := by
  apply strongInduction (P:=fun w=>mapM f w=w↔∀ a,M.has w a→at1 f a=a)
  · let w:=Term.here B base
    let h:=root.next .nat
    let l:=same (Term.one (mapAllPR f) w) w
    have r : Predicate B (fun w=>∀ a,M.has w a→at1 f a=a) := by
      apply allQ
      let a:=Term.here B (ext .nat base)
      exact Form.arr (M.visible (h.next .nat) w.old a) (same (Term.one f a) a)
    exact (Form.conj (Form.arr l r) (Form.arr r l)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih
    rcases word w with e|⟨a,t,rfl⟩
    · subst w
      rw [←zeroExact B,mapNilM,zeroExact B]
      simp [M.zero]
    · rw [←packedPush,mapConsM,packedPush,packedPush]
      constructor
      · intro h b hb
        obtain ⟨e,g⟩:=push_inj h
        rcases (M.cons _ _ _).mp hb with rfl|hc
        · exact e
        · exact (ih t (tail_lt _ _)).mp g b hc
      · intro h
        have ha:=h a ((M.cons _ _ _).mpr (.inl rfl))
        have ht:= (ih t (tail_lt _ _)).mpr (fun b hb=>h b ((M.cons _ _ _).mpr (.inr hb)))
        rw [ha,ht]

theorem costSupportExact (M : Membership B) (p w : Q B) :
    pathSupport M p w↔at2 costSupportPR p w=O := by
  have eq : at2 costSupportPR p w=ModelSyntax.support p (mapM markPayloadPR w) := by
    unfold costSupportPR at2
    simp only [Aperture.PRA.twoE,Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
      Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]
    rfl
  rw [eq,←supportExactPR M]
  constructor
  · rintro ⟨a,ha,z,hp⟩
    refine ⟨fieldM 1 a,(mapMember M _ _ _).mpr ⟨a,ha,?_⟩,hp⟩
    rw [payloadE,ite_eq_right z]
  · rintro ⟨a,ha,hp⟩
    obtain ⟨b,hb,e⟩:=(mapMember M _ _ _).mp ha
    rw [payloadE] at e
    by_cases z:fieldM 0 b=Z
    · rw [ite_eq_left z] at e
      have hz : M.has (Z : Q B) p := e.symm ▸ hp
      exact False.elim (M.zero p (zeroExact B ▸ hz))
    · rw [ite_eq_right z] at e
      exact ⟨b,hb,z,e.symm ▸ hp⟩

theorem costValidExact (M : Membership B) (e : Nat) (p w : Q B) :
    legalFrom M (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) w↔at2 (costValidPR e) p w=O := by
  have shape : M.supports CanonMark w↔mapM canonicalMarkPR w=w := by
    rw [mapFixed M canonicalMarkPR]
    exact ⟨fun h a ha=>(canonicalMarkExact a).mpr (h a ha),fun h a ha=>(canonicalMarkExact a).mp (h a ha)⟩
  unfold legalFrom costValidPR at2
  rw [shape,←rootValidExact e,Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  change (mapM canonicalMarkPR w=w∧at1 (rootValidPR e) w=O)↔
    (if mapM canonicalMarkPR w=w then at1 (rootValidPR e) w else Z)=O
  by_cases h:mapM canonicalMarkPR w=w
  · simp [h]
  · simp [h,show (Z:Q B)≠O from (Aperture.PRA.Equations.nz _).symm]

theorem costBeforeExact (r : PR 3) (H : Nat) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (hb : ∀ a b,BaseRel (B:=B) H a b↔at3 r p a b=O) (a b : Q B) :
    pathBefore H a b↔at3 (costHistoryPR r) p a b=O := by
  obtain ⟨C⟩:=lexExists false (fun h a b=>baseSeen h (h .real H) a b)
  obtain ⟨D,j⟩:=ParamLex.existsSpec markBefore true markBeforeSeen H
  let L:=ParamLex.ofSpec markBefore true j
  exact (ParamLex.exactCmp markBefore true j a b).trans
    (exactLex L (costMarkPR r) p (fun a b=>(markBeforeExact C a b).trans
      (markExact C r p hb lin.irrefl a b)) (markBeforeIrrefl lin) a b)

theorem field1Cons (a t : Q B) : fieldM 1 (Numerics.push a t)=Aperture.PRA.Packed.head t := by
  rw [←packedPush]
  change Aperture.PRA.Packed.head (Aperture.PRA.Packed.tail (consN a t))=_
  rw [tailCons]

theorem field1Le (a : Q B) : fieldM 1 a≤a := by
  rcases word a with e|⟨h,t,rfl⟩
  · subst a
    rw [←zeroExact B]
    have h : fieldM 1 (Z : Q B)=Z := by
      change Aperture.PRA.Packed.head (Aperture.PRA.Packed.tail (Z:Q B))=Z
      rw [Aperture.PRA.Packed.tail,Aperture.PRA.predZ,sndZ,Aperture.PRA.Packed.head,Aperture.PRA.predZ,fstZ]
    rw [h];exact Numerics.le_refl _
  · rw [field1Cons]
    rcases word t with e|⟨i,t,rfl⟩
    · subst t
      rw [←zeroExact B]
      rw [Aperture.PRA.Packed.head,Aperture.PRA.predZ,fstZ,zeroExact B]
      exact Numerics.zero_le _
    · rw [←packedPush,headCons,packedPush]
      exact Numerics.le_trans (Numerics.lt_le (lt_s (first_le i t))) (Numerics.lt_le (tail_lt _ _))

theorem costSupportBound (M : Membership B) (a w : Q B) : pathSupport M a w→a<w := by
  rintro ⟨b,hb,_,ha⟩
  exact Numerics.lt_trans (Numerics.lt_le_trans (memberBound M _ _ ha) (field1Le b)) (memberBound M _ _ hb)

def costNumeric (M : Membership B) (e : Nat)
    (hc : CostGood (B:=B) (rootCostM (Aperture.PRA.lit e))) :
    NumericInterpretation (costParameter M (rootCostM (Aperture.PRA.lit e)) hc) where
  supportCode:=costSupportPR
  validCode:=fun _=>costValidPR e
  beforeCode:=costHistoryPR
  supportExact:=costSupportExact M
  supportBound:=costSupportBound M
  validExact:=fun _ _ p _ _=>costValidExact M e p
  beforeExact:=costBeforeExact

#print axioms costNumeric
end
end FiniteOrderAnalysis.HenkinCostAccessibility
