import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativePreservation
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeU
import FiniteOrderAnalysis.HenkinVisiblePadding
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinExponentOrder
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ClassicalBuchholz.FullObject.Compare (packedLT packedLE strongInduction)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}

def extSpec (B : Base) : ScanSpec B where
  take _ j := j=0
  takeVisible h _ j := same j (Term.fixed h 0)
  enter _ j := j≠0
  enterVisible h _ j := (same j (Term.fixed h 0)).neg
  emit _ a := a
  emitVisible _ _ a := a

namespace ExtSupport
variable (E : (extSpec B).Scan)
def external (w p : Q B) := E.contains 0 w p
theorem visible : BinaryVisible B (external E) := fun h w p=>E.visible h (Term.fixed h 0) w p
theorem noZero (x : Q B) : ¬external E 0 x := E.zero _ _
theorem onNode (j a t p : Q B) : external E (node j a t) p ↔
    external E t p ∨ (j=0∧a=p)∨(j≠0∧external E a p) := by
  unfold external
  rw [ScanSpec.Scan.onNode]
  rfl

def supported (P : Q B→Prop) (w : Q B) := ∀ x,external E w x→P x
theorem supportVis {P : Q B→Prop} (v : UnaryVisible B P) : UnaryVisible B (supported E P) := by
  intro Y e w h wt
  apply allQ
  exact Form.arr (visible E (h.next .nat) wt.old (Term.here B e)) (v (h.next .nat) (Term.here B e))
theorem supportNode {P : Q B→Prop} {j a t : Q B} :
    supported E P (node j a t) ↔ supported E P t ∧ (j=0→P a) ∧ (j≠0→supported E P a) := by
  constructor
  · intro h
    exact ⟨fun x hx=>h x ((onNode E _ _ _ _).mpr (.inl hx)),
      fun z=>h a ((onNode E _ _ _ _).mpr (.inr (.inl ⟨z,rfl⟩))),
      fun nz x hx=>h x ((onNode E _ _ _ _).mpr (.inr (.inr ⟨nz,hx⟩)))⟩
  · rintro ⟨ht,ha,hr⟩ x hx
    rcases (onNode E _ _ _ _).mp hx with h|⟨z,e⟩|⟨nz,h⟩
    · exact ht x h
    · exact e ▸ ha z
    · exact hr nz x h

variable {P : Q B→Prop} (pv : UnaryVisible B P)
variable {r s : Q B→Q B→Prop} (C : RelativeCompare B r) (D : RelativeCompare B s)
variable (eq : ∀ x y,P x → P y →(r x y↔s x y))

include pv eq in
theorem compareAgree : ∀ w u,supported E P w→supported E P u→(C.lt w u↔D.lt w u) := by
  apply strongInduction (P:=fun w=>∀ u,supported E P w→supported E P u→(C.lt w u↔D.lt w u))
  · apply allQ
    let w:=(Term.here B base).old (s:=.nat)
    let u:=Term.here B (ext .nat base)
    let h := (root.next .nat).next .nat
    let l:=C.visible h w u
    let rr:=D.visible h w u
    exact Form.arr (supportVis E pv h w) (Form.arr (supportVis E pv h u)
      ((Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩))
  · intro w ih u hw hu
    rcases rawCases w with e|⟨i,a,t,e⟩
    · rw [e,zeroExact,C.zeroLeft,D.zeroLeft]
    · subst w
      rcases rawCases u with e|⟨j,b,v,e⟩
      · rw [e,zeroExact]
        exact ⟨fun h=>(C.zeroRight _ h).elim,fun h=>(D.zeroRight _ h).elim⟩
      · subst u
        rw [C.nodeRule,D.nodeRule]
        have ht:=ih t ((packedLT _ _).mp (nodeTail i a t)) v ((supportNode E).mp hw).1 ((supportNode E).mp hu).1
        by_cases ij:i=j
        · subst j
          by_cases iz:i=0
          · have h := eq a b (((supportNode E).mp hw).2.1 iz) (((supportNode E).mp hu).2.1 iz)
            simp [iz,h,ht]
          · have h := ih a ((packedLT _ _).mp (nodeArg i a t)) b
                (((supportNode E).mp hw).2.2 iz) (((supportNode E).mp hu).2.2 iz)
            simp [iz,h,ht]
        · simp [ij]

variable (T : ExposureTables B)
include pv in
theorem generatorSupport : ∀ w i q,supported E P w→T.gen i w q→supported E P q := by
  apply strongInduction (P:=fun w=>∀ i q,supported E P w→T.gen i w q→supported E P q)
  · apply allQ;apply allQ
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let q:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (supportVis E pv h w) (Form.arr (T.genSeen h i w q) (supportVis E pv h q))
  · intro w ih i q hw hq
    rcases rawCases w with e|⟨j,a,t,e⟩
    · rw [e,zeroExact] at hq
      exact (T.genZero _ _ hq).elim
    · subst w
      have h := (supportNode E).mp hw
      rcases (T.genNode _ _ _ _ _).mp hq with g|⟨nz,_,e⟩|⟨nz,_,g⟩
      · exact ih t ((packedLT _ _).mp (nodeTail j a t)) _ _ h.1 g
      · exact e ▸ h.2.2 nz
      · exact ih a ((packedLT _ _).mp (nodeArg j a t)) _ _ (h.2.2 nz) g

include pv eq in
theorem headAgree {i a t : Q B} (hw : supported E P (node i a t)) :
    headGuard C i a t↔headGuard D i a t := by
  rcases rawCases t with e|⟨j,b,u,e⟩
  · simp [headGuard,e,zeroExact]
  · subst t
    have h := (supportNode E).mp hw
    have h' := (supportNode E).mp h.1
    unfold headGuard RelativeCompare.headLess
    simp only [tagNode,argNode]
    by_cases ji:j=i
    · subst j
      by_cases iz:i=0
      · have hr := eq b a (h'.2.1 iz) (h.2.1 iz)
        simp [iz,hr]
      · have hr := compareAgree E pv C D eq b a (h'.2.2 iz) (h.2.2 iz)
        simp [iz,hr]
    · simp [ji]

variable (LC : LegalTable C T.genTable) (LD : LegalTable D T.genTable)
include pv eq in
theorem legalAgree : ∀ w,supported E P w→(LC.legal w↔LD.legal w) := by
  apply strongInduction (P:=fun w=>supported E P w→(LC.legal w↔LD.legal w))
  · let w:=Term.here B base
    let h:=root.next .nat
    let l:=LC.visible h w
    let rr:=LD.visible h w
    exact Form.arr (supportVis E pv h w)
      ((Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih hw
    rcases rawCases w with e|⟨j,a,t,e⟩
    · rw [e,zeroExact]
      exact ⟨fun _=>LD.zero,fun _=>LC.zero⟩
    · subst w
      rw [LC.nodeIff,LD.nodeIff]
      have h:=(supportNode E).mp hw
      have tail := ih t ((packedLT _ _).mp (nodeTail j a t)) h.1
      have hd := headAgree E pv C D eq hw
      by_cases jz:j=0
      · rw [hd,tail]
        simp [jz]
      · have ha:=h.2.2 jz
        have child := ih a ((packedLT _ _).mp (nodeArg j a t)) ha
        have cmp (q : Q B) (hq : T.genTable.contains j a q) : C.lt q a↔D.lt q a :=
          compareAgree E pv C D eq _ _ (generatorSupport E pv T a j q ha hq) ha
        have gg : (∀ q,T.genTable.contains j a q→C.lt q a)↔(∀ q,T.genTable.contains j a q→D.lt q a) :=
          ⟨fun h q hq=>(cmp q hq).mp (h q hq),fun h q hq=>(cmp q hq).mpr (h q hq)⟩
        simp [jz,tail,hd,child,gg]

def labelSupported (P : Q B→Prop) (w : Q B) :=
  right w=0 ∨ supported E P (previous (right w))
include pv in
theorem labelSupportVis : UnaryVisible B (labelSupported E P) := fun h t=>
  Form.disj (same (rightVisible h t) (Term.fixed h 0)) (supportVis E pv h (previousVisible h (rightVisible h t)))

include pv eq in
theorem labelLegalAgree (K : (boundSpec B).Scan) (w : Q B) (h : labelSupported E P w) :
    labelLegal C T LC K w↔labelLegal D T LD K w := by
  rcases h with h|h
  · simp [labelLegal,h]
  · unfold labelLegal
    rw [legalAgree E pv C D eq T LC LD _ h]

include pv eq in
theorem labelCmpAgree (w u : Q B) (hw : labelSupported E P w) (hu : labelSupported E P u) :
    labelBefore C w u↔labelBefore D w u := by
  rcases hw with h|h <;> rcases hu with g|g
  · simp [labelBefore,h,g]
  · simp [labelBefore,h]
  · simp [labelBefore,g]
  · unfold labelBefore
    rw [compareAgree E pv C D eq _ _ h g]

#print axioms compareAgree
#print axioms legalAgree
end ExtSupport

namespace UModel
open ExtSupport
variable {r : Q B→Q B→Prop} (U : UModel B r) (E : (extSpec B).Scan)
variable {P : Q B→Prop} (pv : UnaryVisible B P)
variable (rv : BinaryVisible B r) (lin : RelativeCompare.LinearBase r)
include pv rv lin in
theorem preservesRestricted (wf : NoBad B (Restrict P r)) :
    NoBad B (Restrict (fun t=>U.valid t∧labelSupported E P t) U.before) := by
  let s := HenkinVisiblePadding.padded P r
  have sv : BinaryVisible B s := HenkinVisiblePadding.visible pv rv
  have swf : NoBad B s := HenkinVisiblePadding.wellFounded pv wf
  have slin : RelativeCompare.LinearBase s :=
    ⟨HenkinVisiblePadding.trans lin.trans,HenkinVisiblePadding.irrefl lin.irrefl,HenkinVisiblePadding.total lin.total⟩
  obtain ⟨D⟩ := existsCompare sv
  obtain ⟨LD⟩ := existsLegal D sv U.tables.genTable
  let V : UModel B s := ⟨D,U.tables,LD,U.bounds⟩
  have eq : ∀ x y,P x→P y→(r x y↔s x y) :=
    fun _ _ hx hy=>(HenkinVisiblePadding.agrees hx hy).symm
  apply NoBad.mono (V.wf sv slin swf)
  intro a b h
  exact ⟨(labelLegalAgree E pv U.compare D eq U.tables U.legal LD U.bounds a h.1.2).mp h.1.1,
    (labelLegalAgree E pv U.compare D eq U.tables U.legal LD U.bounds b h.2.1.2).mp h.2.1.1,
    (labelCmpAgree E pv U.compare D eq a b h.1.2 h.2.1.2).mp h.2.2⟩
#print axioms preservesRestricted
end UModel
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

