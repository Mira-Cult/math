import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeExposure
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FullHenkinWords
import FiniteOrderAnalysis.HenkinExponentOrder
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinExponentOrder FiniteOrderAnalysis.HenkinWordPrefix
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ClassicalBuchholz.FullObject.Compare (packedLT packedLE strongInduction)
open ClassicalBuchholz.FullObject.Words (flattenRoundtrip unflattenRoundtrip unflattenPush)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
variable {r : Q B→Q B→Prop} (C : RelativeCompare B r) (rv : BinaryVisible B r) (lin : RelativeCompare.LinearBase r)
variable (T : ExposureTables B) (L : LegalTable C T.genTable)

def pArgBefore (p q : Q B) := C.headLess (left p) (right p) (left q) (right q)
def allowed (P : Q B→Prop) (p : Q B) := left p=0 ∨ P p

include rv in
theorem pArgSeen : BinaryVisible B (pArgBefore C) := by
  intro Y e p q h pt qt
  let i := leftVisible h pt
  let j := leftVisible h qt
  let a := rightVisible h pt
  let b := rightVisible h qt
  let z := Term.fixed h (0 : Q B)
  exact Form.disj (seenLt i j) (Form.conj (same i j) (Form.disj
    (Form.conj (same i z) (rv h a b))
    (Form.conj (same i z).neg (Form.conj (same a b).neg (C.visible h a b)))))

theorem allowedSeen {P : Q B→Prop} (v : UnaryVisible B P) : UnaryVisible B (allowed P) :=
  fun h t=>Form.disj (same (leftVisible h t) (Term.fixed h 0)) (v h t)

include lin in
theorem pArgTrans {a b c : Q B} (h : pArgBefore C a b) (g : pArgBefore C b c) :
    pArgBefore C a c := C.headTrans lin h g (C.trans lin _ _ _)

include lin in
theorem pArgIrrefl (p : Q B) : ¬pArgBefore C p p := by
  rintro (h|⟨_,⟨_,h⟩|⟨_,ne,_⟩⟩)
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact lin.irrefl _ h
  · exact ne rfl

theorem atomDown {p q : Q B} (h : pArgBefore C p q) (hq : left q=0) :
    left p=0 ∧ r (right p) (right q) := by
  unfold pArgBefore RelativeCompare.headLess at h
  rw [hq] at h
  rcases h with h|⟨e,⟨_,hr⟩|⟨ne,_,_⟩⟩
  · exact (no_lt_zero _ h).elim
  · exact ⟨e,hr⟩
  · exact (ne e).elim

theorem positiveBefore {p q : Q B} (h : pArgBefore C p q) (hp : left p≠0) :
    ExposureTables.pBefore (C:=C) p q := by
  rcases h with h|⟨eq,⟨e,_⟩|⟨_,_,h⟩⟩
  · exact .inl h
  · exact (hp e).elim
  · exact .inr ⟨eq,h⟩

theorem sumWF {P : Q B→Prop} (rWF : NoBad B r)
    (pWF : NoBad B (Restrict P (ExposureTables.pBefore (C:=C)))) :
    NoBad B (Restrict (allowed P) (pArgBefore C)) := by
  rintro ⟨A,⟨x,hx⟩,step⟩
  by_cases atom : ∃ q,Mem B A q ∧ left q=0
  · let Qset (v : Q B) := ∃ q,Mem B A q∧left q=0∧right q=v
    have seen : UnaryVisible B Qset := by
      intro Y e v h vt
      apply someQ
      let q:=Term.here B e
      let hr:=h.next .nat
      exact Form.conj (memVisible A hr q) (Form.conj (same (leftVisible hr q) (Term.fixed hr 0))
        (same (rightVisible hr q) vt.old))
    obtain ⟨D,hD⟩ := (unaryPredicate seen).comprehension B.enough
    have cv (v : Q B) : Mem B D v↔Qset v := by simpa only [Mem,lit_raw] using hD (raw v)
    obtain ⟨q,hq,e⟩:=atom
    apply rWF
    refine ⟨D,⟨right q,(cv _).mpr ⟨q,hq,e,rfl⟩⟩,?_⟩
    intro v hv
    obtain ⟨p,hp,e,eq⟩:=(cv v).mp hv
    obtain ⟨w,hw,_,_,lt⟩:=step p hp
    have d := atomDown C lt e
    exact ⟨right w,(cv _).mpr ⟨w,hw,d.1,rfl⟩,eq ▸ d.2⟩
  · apply pWF
    refine ⟨A,⟨x,hx⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,yp,xp,lt⟩:=step x hx
    have yn : left y≠0 := fun e=>atom ⟨y,hy,e⟩
    have xn : left x≠0 := fun e=>atom ⟨x,hx,e⟩
    exact ⟨y,hy,yp.resolve_left yn,xp.resolve_left xn,positiveBefore C lt yn⟩

def good (P : Q B→Prop) (w : Q B) := L.legal (unflatten w) ∧ ∀ p,T.child (unflatten w) p→P p
def wBefore (P : Q B→Prop) (y x : Q B) :=
  good C T L P y∧good C T L P x∧C.lt (unflatten y) (unflatten x)

theorem goodSeen {P : Q B→Prop} (v : UnaryVisible B P) : UnaryVisible B (good C T L P) := by
  intro Y a w h wt
  let u:=Term.one unflattenPR wt
  apply Form.conj (L.visible h u)
  apply allQ
  let p:=Term.here B a
  let hr:=h.next .nat
  exact Form.arr (T.childSeen hr u.old p) (v hr p)
theorem wbSeen {P : Q B→Prop} (v : UnaryVisible B P) : BinaryVisible B (wBefore C T L P) := fun h y x=>
  Form.conj (goodSeen C T L v h y) (Form.conj (goodSeen C T L v h x) (C.visible h (Term.one unflattenPR y) (Term.one unflattenPR x)))

theorem pushGood {P : Q B→Prop} {p w : Q B} (h : good C T L P (push p w)) :
    good C T L P w ∧ allowed P p := by
  unfold good at h
  rw [unflattenPush] at h
  refine ⟨⟨((L.nodeIff _ _ _).mp h.1).1,fun q eq=>h.2 q ((T.childNode _ _ _ _).mpr (.inl eq))⟩,?_⟩
  by_cases e:left p=0
  · exact .inl e
  · exact .inr (h.2 p ((T.childNode _ _ _ _).mpr (.inr ⟨e,joinEta _⟩)))

theorem pushCompare {P : Q B→Prop} {p q y x : Q B} (h : wBefore C T L P (push p y) (push q x)) :
    Restrict (allowed P) (pArgBefore C) p q ∨ (p=q ∧ wBefore C T L P y x) := by
  obtain ⟨gy,py⟩:=pushGood C T L h.1
  obtain ⟨gx,px⟩:=pushGood C T L h.2.1
  have lt:=h.2.2
  rw [unflattenPush,unflattenPush,C.nodeLex] at lt
  rcases lt with h|⟨e,f,g⟩
  · exact .inl ⟨py,px,h⟩
  · have pq : p=q := by
      change left p=left q at e
      change right p=right q at f
      rw [←joinEta p,←joinEta q,e,f]
    exact .inr ⟨pq,gy,gx,g⟩

theorem pushNoninc {P : Q B→Prop} {p w : Q B} (h : good C T L P (push p w)) :
    good C T L P w ∧ (w≠0→head w=p ∨ Restrict (allowed P) (pArgBefore C) (head w) p) := by
  obtain ⟨gw,gp⟩:=pushGood C T L h
  refine ⟨gw,?_⟩
  intro nz
  rcases word w with e|⟨q,t,e⟩
  · exact (nz e).elim
  · subst w
    have gq := (pushGood C T L gw).2
    have hl:=h.1
    rw [unflattenPush,unflattenPush,L.nodeIff] at hl
    have hd := hl.2.1
    unfold headGuard at hd
    simp only [tagNode,argNode] at hd
    rw [head_push]
    rcases hd with e|lt|⟨e,f⟩
    · exact (RelativeCompare.nodeNZ _ _ _ e).elim
    · exact .inr ⟨gq,gp,lt⟩
    · exact .inl (by
        change left q=left p at e
        change right q=right p at f
        rw [←joinEta q,←joinEta p,e,f])

def wordSpec {P : Q B→Prop} (v : UnaryVisible B P) : WordSpec B (Restrict (allowed P) (pArgBefore C)) where
  good := good C T L P
  before := wBefore C T L P
  goodSeen := goodSeen C T L v
  beforeSeen := wbSeen C T L v
  empty y h := by
    have hh := h.2.2
    rw [←zeroExact B,unflattenZero,zeroExact] at hh
    exact C.zeroRight _ hh
  cons _ _ _ _ h := pushCompare C T L h
  nonincreasing _ _ h := pushNoninc C T L h

include rv lin in
theorem wordWF {P : Q B→Prop} (v : UnaryVisible B P) (rWF : NoBad B r)
    (pWF : NoBad B (Restrict P (ExposureTables.pBefore (C:=C)))) :
    NoBad B (Guard (wordSpec C T L v) (fun _=>True)) :=
  exponentNoBad (wordSpec C T L v) (restrictVisible (allowedSeen v) (pArgSeen C rv))
    (sumWF C rWF pWF)
    (fun _ _ _ h g=>⟨h.1,g.2.1,pArgTrans C lin h.2.2 g.2.2⟩)
    (fun _ _ h g=>pArgIrrefl C lin _ (pArgTrans C lin h.2.2 g.2.2))

include rv lin in
theorem preserve {P : Q B→Prop} (v : UnaryVisible B P) (rWF : NoBad B r)
    (pWF : NoBad B (Restrict P (ExposureTables.pBefore (C:=C)))) :
    NoBad B (Restrict (fun t=>L.PLegal t ∧ Supports T.support P t) (fun t u=>C.lt (right t) (right u))) := by
  have wt := wordWF C rv lin T L v rWF pWF
  rintro ⟨A,⟨x,hx⟩,step⟩
  let map (p : Q B) := flatten (right p)
  have mv : VisibleMap B map := fun h t=>Term.one flattenPR (rightVisible h t)
  obtain ⟨D,hD⟩ := (unaryPredicate (mapImageVisible A (keep:=fun _=>True) (trueVisible B) mv)).comprehension B.enough
  have cv (w : Q B) : Mem B D w ↔ mapImage B A (fun _=>True) map w :=
    by simpa only [Mem,lit_raw] using hD (raw w)
  apply wt
  refine ⟨D,⟨map x,(cv _).mpr ⟨x,hx,trivial,rfl⟩⟩,?_⟩
  intro w hw
  obtain ⟨p,hp,_,rfl⟩ := (cv w).mp hw
  obtain ⟨q,hq,hqP,hpP,hqp⟩ := step p hp
  have gg (t : Q B) (h : L.PLegal t ∧ Supports T.support P t) : good C T L P (map t) := by
    unfold good map
    rw [flattenRoundtrip]
    exact ⟨h.1.2.1,h.2⟩
  have gq := gg q hqP
  have gp := gg p hpP
  refine ⟨map q,(cv _).mpr ⟨q,hq,trivial,rfl⟩,gq,gp,trivial,trivial,gq,gp,?_⟩
  unfold map
  rw [flattenRoundtrip,flattenRoundtrip]
  exact hqp

include rv lin in
def nuFrame (rWF : NoBad B r) : HenkinNuCollapse.Frame B where
  indexBefore i j := i<j
  indexVisible _ := seenLt
  indexWF := natNoBad B
  indexTrans _ _ _ := Numerics.lt_trans
  indexIrrefl i := Numerics.not_lt (Numerics.le_refl i)
  indexTotal := Numerics.trichotomy
  indexAdmitted i := i≠0
  admittedUp i j _ h e := no_lt_zero i (e ▸ h)
  legal := L.PLegal
  legalVisible := L.pVisible
  idx := left
  idxVisible := leftVisible
  legalIdx _ h := h.1
  before := ExposureTables.pBefore (C:=C)
  beforeVisible := ExposureTables.pBeforeVis (C:=C)
  argBefore p q := C.lt (right p) (right q)
  argVisible h p q := C.visible h (rightVisible h p) (rightVisible h q)
  support := T.support
  supportVisible := T.supportVis
  sub := fun a b=>a<b
  subVisible _ := seenLt
  subWF := natNoBad B
  subTrans _ _ _ := Numerics.lt_trans
  childSub p t h := lt_le_trans (T.childBound _ _ h) (ExposureTables.rightLe t)
  sublegal p t h hs := T.childLegal L _ p h.2.1 hs
  E := T.E
  EVisible := T.eVis
  Earg := T.Earg
  EargVisible := T.eargVis
  EargChildren i p t _ := T.decomposition (right t) i p
  Elow i p t _ h := by
    have le : left t ≤ i := h.elim lt_le (fun eq=>eq ▸ Numerics.le_refl _)
    simp [ExposureTables.E,le]
  Ehigh i p t _ h := by
    have no : ¬ (left t ≤ i) := fun le=>Numerics.not_lt le h
    simp [ExposureTables.E,no]
  Elegal i p t ht h := by
    have e := T.eLegal L i p t ht h
    refine ⟨e.1,?_⟩
    rcases Numerics.trichotomy (left p) i with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (Numerics.not_lt e.2 h).elim
  Esub i p t _ h := lt_le_trans (T.expBound _ _ _ h) (ExposureTables.rightLe t)
  Ecompose i j p t z _ h := T.expCompose _ _ _ _ _ (h.elim lt_le (fun e=>e ▸ Numerics.le_refl _))
  Ebefore := T.eBefore L
  tagMonotone _ _ _ _ h := h.elim Or.inl (fun h=>Or.inr h.1)
  sameTag s t _ _ h := by
    unfold ExposureTables.pBefore
    rw [h]
    simp [Numerics.not_lt (Numerics.le_refl (left t))]
  retag t i ht hi h := T.retag L t i ht hi (h.elim lt_le (fun e=>e ▸ Numerics.le_refl _))
  supportBound t _ := by
    refine ⟨t,?_⟩
    intro p hp
    exact .inl (le_lt_trans (ExposureTables.leftLe p) (lt_le_trans (T.childBound _ _ hp) (ExposureTables.rightLe t)))
  beforeTrans s t u h g := by
    rcases h with h|⟨e,h⟩ <;> rcases g with g|⟨f,g⟩
    · exact .inl (Numerics.lt_trans h g)
    · exact .inl (f ▸ h)
    · exact .inl (e ▸ g)
    · exact .inr ⟨e.trans f,C.trans lin _ _ _ h g⟩
  preserve _ v h := preserve C rv lin T L v rWF h

include rv lin in
theorem principalWF (rWF : NoBad B r) : NoBad B (Restrict L.PLegal (ExposureTables.pBefore (C:=C))) :=
  (nuFrame C rv lin T L rWF).wellFounded

include rv lin in
theorem legalWF (rWF : NoBad B r) : NoBad B (Restrict L.legal C.lt) := by
  have wt := wordWF C rv lin T L L.pVisible rWF (principalWF C rv lin T L rWF)
  rintro ⟨A,⟨x,hx⟩,step⟩
  let map (p : Q B) := flatten p
  have mv : VisibleMap B map := fun _ t=>Term.one flattenPR t
  obtain ⟨D,hD⟩ := (unaryPredicate (mapImageVisible A (keep:=fun _=>True) (trueVisible B) mv)).comprehension B.enough
  have cv (w : Q B) : Mem B D w ↔ mapImage B A (fun _=>True) map w :=
    by simpa only [Mem,lit_raw] using hD (raw w)
  apply wt
  refine ⟨D,⟨map x,(cv _).mpr ⟨x,hx,trivial,rfl⟩⟩,?_⟩
  intro w hw
  obtain ⟨p,hp,_,rfl⟩ := (cv w).mp hw
  obtain ⟨q,hq,hqP,hpP,hqp⟩ := step p hp
  have gg (t : Q B) (h : L.legal t) : good C T L L.PLegal (map t) := by
    unfold good map
    rw [flattenRoundtrip]
    exact ⟨h,fun p hp=>T.childLegal L _ p h hp⟩
  have gq := gg q hqP
  have gp := gg p hpP
  refine ⟨map q,(cv _).mpr ⟨q,hq,trivial,rfl⟩,gq,gp,trivial,trivial,gq,gp,?_⟩
  unfold map
  rw [flattenRoundtrip,flattenRoundtrip]
  exact hqp

#print axioms principalWF
#print axioms legalWF
#print axioms preserve
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

