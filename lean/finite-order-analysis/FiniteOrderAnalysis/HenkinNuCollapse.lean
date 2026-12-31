import FiniteOrderAnalysis.HenkinCollapseWellFounded
import FiniteOrderAnalysis.HenkinTransfiniteRecursion
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinNuCollapse
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinLeastRows
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinTransfiniteRecursion
noncomputable section
variable {B : Base}

/-- Numeric presentations of the exposed frontier operations. All
properties are internal to the same Henkin model. -/
structure Frame (B : Base) where
  indexBefore : Q B→Q B→Prop
  indexVisible : BinaryVisible B indexBefore
  indexWF : NoBad B indexBefore
  indexTrans : ∀ a b c,indexBefore a b→indexBefore b c→indexBefore a c
  indexIrrefl : ∀ a,¬indexBefore a a
  indexTotal : ∀ a b,indexBefore a b ∨ a=b ∨ indexBefore b a
  indexAdmitted : Q B→Prop
  admittedUp : ∀ i j,indexAdmitted i→indexBefore i j→indexAdmitted j
  legal : Q B→Prop
  legalVisible : UnaryVisible B legal
  idx : Q B→Q B
  idxVisible : VisibleMap B idx
  legalIdx : ∀ t,legal t→indexAdmitted (idx t)
  before : Q B→Q B→Prop
  beforeVisible : BinaryVisible B before
  argBefore : Q B→Q B→Prop
  argVisible : BinaryVisible B argBefore
  support : Q B→Q B→Prop
  supportVisible : BinaryVisible B support
  sub : Q B→Q B→Prop
  subVisible : BinaryVisible B sub
  subWF : NoBad B sub
  subTrans : ∀ x y z,sub x y→sub y z→sub x z
  childSub : ∀ x y,support x y→sub x y
  sublegal : ∀ x y,legal y→support x y→legal x
  E : Q B→Q B→Q B→Prop
  EVisible : TernaryVisible B E
  Earg : Q B→Q B→Q B→Prop
  EargVisible : TernaryVisible B Earg
  EargChildren : ∀ i r t,legal t→(Earg i r t ↔ ∃ c,support c t ∧ E i r c)
  Elow : ∀ i r t,legal t→(indexBefore (idx t) i ∨ idx t=i)→(E i r t ↔ r=t)
  Ehigh : ∀ i r t,legal t→indexBefore i (idx t)→(E i r t ↔ Earg i r t)
  Elegal : ∀ i r t,legal t→E i r t→legal r ∧ (indexBefore (idx r) i ∨ idx r=i)
  Esub : ∀ i r t,legal t→Earg i r t→sub r t
  Ecompose : ∀ i j r t z,legal t→(indexBefore i j ∨ i=j)→Earg j r t→E i z r→Earg i z t
  Ebefore : ∀ r t,legal t→Earg (idx t) r t→before r t
  tagMonotone : ∀ s t,legal s→legal t→before s t→(indexBefore (idx s) (idx t) ∨ idx s=idx t)
  sameTag : ∀ s t,legal s→legal t→idx s=idx t→(before s t↔argBefore s t)
  retag : ∀ t i,legal t→indexAdmitted i→(indexBefore (idx t) i ∨ idx t=i)→∃ u,legal u ∧ idx u=i ∧
     (∀ x,argBefore x t↔argBefore x u) ∧ (∀ x,argBefore t x↔argBefore u x) ∧
     (∀ j r,Earg j r t↔Earg j r u)
  supportBound : ∀ t,legal t→∃ i,∀ r,support r t→(indexBefore (idx r) i ∨ idx r=i)
  beforeTrans : ∀ s t u,before s t→before t u→before s u
  preserve : ∀ P : Q B→Prop,UnaryVisible B P→NoBad B (Restrict P before)→
    NoBad B (Restrict (fun t=>legal t ∧ Supports support P t) argBefore)

namespace Frame
variable (F : Frame B)
def leI (i j : Q B) : Prop := F.indexBefore i j ∨ i=j
theorem leITrans {i j k} (a : F.leI i j) (b : F.leI j k) : F.leI i k := by
  rcases a with a|rfl
  · rcases b with b|rfl
    · exact .inl (F.indexTrans _ _ _ a b)
    · exact .inl a
  · exact b

theorem leIVisible : BinaryVisible B F.leI := fun h t u=>Form.disj (F.indexVisible h t u) (same t u)

def priorGuard (G : Nat) (i t : Q B) : Prop :=
  F.legal t ∧ F.leI (F.idx t) i ∧ ∀ j,F.indexBefore j i→∀ r,F.E j r t→VGraph B G j r

theorem guardVis : RowVisible B F.priorGuard := by
  intro Y a G i t h g it tt
  apply Form.conj (F.legalVisible h tt)
  apply Form.conj (F.leIVisible h (F.idxVisible h tt) it)
  apply allQ
  let jt := Term.here B a
  let h' := h.next .nat
  apply Form.arr (F.indexVisible h' jt it.old)
  apply allQ
  let rt := Term.here B (ext .nat a)
  exact Form.arr (F.EVisible (h'.next .nat) jt.old rt tt.old.old)
    (graphSeen g.old.old jt.old rt)

theorem guardLocal (G H : Nat) (i : Q B) (h : ∀ j,F.indexBefore j i→∀ x,VGraph B G j x↔VGraph B H j x) (t : Q B) : F.priorGuard G i t↔F.priorGuard H i t := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun j hj r hr=>(h j hj r).mp (c j hj r hr)⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun j hj r hr=>(h j hj r).mpr (c j hj r hr)⟩

theorem rows : ∃ G,∀ i t,VGraph B G i t↔Least B (F.priorGuard G i) F.before t :=
  Recurrence.setRecursion {
    lt:=F.indexBefore,visible:=F.indexVisible,wf:=F.indexWF,trans:=F.indexTrans,
    irrefl:=F.indexIrrefl,total:=F.indexTotal,
    rule:=fun G i t=>Least B (F.priorGuard G i) F.before t,
    ruleVisible:=rowVisible F.guardVis F.beforeVisible,
    localRule:=by
      intro G H i h x
      have eq := F.guardLocal G H i h
      have pr (A : Nat) : Progressive B (F.priorGuard G i) F.before A ↔ Progressive B (F.priorGuard H i) F.before A := by
        constructor
        · intro p u hu ih
          exact p u ((eq _).mpr hu) (fun y hy r=>ih y ((eq _).mp hy) r)
        · intro p u hu ih
          exact p u ((eq _).mp hu) (fun y hy r=>ih y ((eq _).mpr hy) r)
      exact ⟨fun h=>⟨(eq _).mp h.1,fun A pa=>h.2 A ((pr A).mpr pa)⟩,
        fun h=>⟨(eq _).mpr h.1,fun A pa=>h.2 A ((pr A).mp pa)⟩⟩ }

structure Rows where
  G : Nat
  spec : ∀ i t,VGraph B G i t↔Least B (F.priorGuard G i) F.before t

namespace Rows
variable {F} (R : F.Rows)
abbrev W (i t : Q B) := VGraph B R.G i t
abbrev WAll (t : Q B) := ∃ i,R.W i t
abbrev M (i t : Q B) := F.priorGuard R.G i t

theorem wVis (i : Q B) : UnaryVisible B (R.W i) := fun h tt=>
  graphSeen (h .real R.G) (Term.fixed h i) tt
theorem wAllVis : UnaryVisible B R.WAll := by
  intro Y a t h tt
  apply someQ
  exact graphSeen ((h.next .nat) .real R.G) (Term.here B a) tt.old
theorem mVis (i : Q B) : UnaryVisible B (R.M i) := fun h t=>
  F.guardVis h (h .real R.G) (Term.fixed h i) t
theorem wMem {i t} (h : R.W i t) : R.M i t := ((R.spec i t).mp h).1
theorem wClosed {i t} (h : R.M i t) (p : ∀ s,R.M i s→F.before s t→R.W i s) : R.W i t :=
  (R.spec _ _).mpr (leastClosed h (fun s hs hb=>(R.spec _ _).mp (p s hs hb)))

theorem lower {i j t} (h : R.W j t) (ij : F.indexBefore i j) (ti : F.leI (F.idx t) i) : R.W i t :=
  (R.wMem h).2.2 i ij t ((F.Elow _ _ _ (R.wMem h).1 ti).mpr rfl)

theorem coherent (i : Q B) : ∀ j,F.leI i j→∀ t,R.W i t→R.W j t := by
  let Bad (j : Q B) := F.indexBefore i j ∧ ∃ t,R.W i t∧¬R.W j t
  have vis : UnaryVisible B Bad := by
    intro Y a j h tj
    apply Form.conj (F.indexVisible h (Term.fixed h i) tj)
    apply someQ
    let t := Term.here B a
    let hr := h.next .nat
    exact Form.conj (R.wVis i hr t) (graphSeen (hr .real R.G) tj.old t).neg
  have ne : ¬∃ j,Bad j := by
    rintro ⟨j,hj⟩
    obtain ⟨k,hk,min⟩ := minimal F.indexWF vis ⟨j,hj⟩
    have incl (t : Q B) (ht : R.W i t) : R.M k t := by
      have hm := R.wMem ht
      refine ⟨hm.1,F.leITrans hm.2.1 (.inl hk.1),?_⟩
      intro d hd r hr
      rcases F.indexTotal d i with hdi|e|hid
      · exact hm.2.2 d hdi r hr
      · subst d
        have e := (F.Elow _ _ _ hm.1 hm.2.1).mp hr
        exact e.symm ▸ ht
      · have e := (F.Elow _ _ _ hm.1 (F.leITrans hm.2.1 (.inl hid))).mp hr
        subst r
        apply Classical.byContradiction
        intro no
        exact min d ⟨hid,t,ht,no⟩ hd
    obtain ⟨t,ht,hn⟩ := hk.2
    apply hn
    let P (s : Q B) := R.W i s ∧ R.W k s
    have pv : UnaryVisible B P := fun h s=>Form.conj (R.wVis i h s) (R.wVis k h s)
    have prog : ∀ s,R.M i s→(∀ b,R.M i b→F.before b s→P b)→P s := by
      intro s hs ih
      have si := R.wClosed hs (fun b hb hbs=>(ih b hb hbs).1)
      refine ⟨si,R.wClosed (incl s si) ?_⟩
      intro b hb hbs
      have bi : F.leI (F.idx b) i := F.leITrans (F.tagMonotone b s hb.1 hs.1 hbs) hs.2.1
      have bm : R.M i b := ⟨hb.1,bi,fun d hd r hr=>hb.2.2 d (F.indexTrans _ _ _ hd hk.1) r hr⟩
      exact (ih b bm hbs).2
    exact (leastInduction pv prog ((R.spec i t).mp ht)).2
  intro j ij t ht
  rcases F.indexTotal i j with h|e|h
  · apply Classical.byContradiction
    intro hn
    exact ne ⟨j,h,t,ht,hn⟩
  · exact e ▸ ht
  · exact (F.indexIrrefl i ((ij.elim (fun a=>F.indexTrans _ _ _ a h) (fun e=>e.symm ▸ h)))).elim

theorem allToRow {i t} (h : R.WAll t) (ti : F.leI (F.idx t) i) : R.W i t := by
  obtain ⟨j,hj⟩ := h
  rcases F.indexTotal i j with h|e|h
  · exact R.lower hj h ti
  · exact e.symm ▸ hj
  · exact R.coherent j i (.inl h) t hj

theorem wAllWF : NoBad B (Restrict R.WAll F.before) := by
  rintro ⟨A,⟨t,ht⟩,steps⟩
  obtain ⟨s,hs,_,htW,_⟩ := steps t ht
  obtain ⟨i,hi⟩ := htW
  let P (x : Q B) := R.W i x ∧ Mem B A x
  have vis : UnaryVisible B P := fun h t=>Form.conj (R.wVis i h t) (memVisible A h t)
  obtain ⟨C,hC⟩ := (unaryPredicate vis).comprehension B.enough
  have eq (x : Q B) : Mem B C x↔P x := by simpa only [Mem,lit_raw] using hC (raw x)
  apply (leastNoBad (M:=R.M i) (r:=F.before))
  refine ⟨C,⟨t,(eq t).mpr ⟨hi,ht⟩⟩,?_⟩
  intro x hx
  have h := (eq x).mp hx
  obtain ⟨y,hy,hyw,_,hyx⟩ := steps x h.2
  have hyl : F.legal y := by
    obtain ⟨j,hj⟩:=hyw
    exact (R.wMem hj).1
  have yi := R.allToRow hyw (F.leITrans (F.tagMonotone y x hyl (R.wMem h.1).1 hyx) (R.wMem h.1).2.1)
  exact ⟨y,(eq y).mpr ⟨yi,hy⟩,(R.spec i y).mp yi,(R.spec i x).mp h.1,hyx⟩

theorem eArgLegal {i r t} (ht : F.legal t) (h : F.Earg i r t) :
    F.legal r ∧ F.leI (F.idx r) i := by
  obtain ⟨c,hc,he⟩ := (F.EargChildren i r t ht).mp h
  exact F.Elegal i r c (F.sublegal _ _ ht hc) he

def GoodArg (t : Q B) : Prop := F.legal t ∧ ∀ j r,F.Earg j r t→R.WAll r
theorem goodArgVis : UnaryVisible B R.GoodArg := by
  intro Y a t h tt
  apply Form.conj (F.legalVisible h tt)
  apply allQ
  apply allQ
  let jt := (Term.here B a).old (s:=.nat)
  let rt := Term.here B (ext .nat a)
  let hr := (h.next .nat).next .nat
  exact Form.arr (F.EargVisible hr jt rt tt.old.old) (R.wAllVis hr rt)

theorem goodArgSupport {t} (ht : R.GoodArg t) : Supports F.support R.WAll t := by
  obtain ⟨i,hi⟩:=F.supportBound t ht.1
  intro r hr
  apply ht.2 i r
  exact (F.EargChildren _ _ _ ht.1).mpr ⟨r,hr,(F.Elow _ _ _ (F.sublegal _ _ ht.1 hr) (hi r hr)).mpr rfl⟩

theorem goodArgWF : NoBad B (Restrict R.GoodArg F.argBefore) :=
  NoBad.mono (F.preserve R.WAll R.wAllVis R.wAllWF) (fun _ _ h=>
    ⟨⟨h.1.1,R.goodArgSupport h.1⟩,⟨h.2.1.1,R.goodArgSupport h.2.1⟩,h.2.2⟩)

def ArgEquivalent (a t : Q B) : Prop := ∀ x,F.argBefore x a↔F.argBefore x t
theorem equivVis (a : Q B) : UnaryVisible B (ArgEquivalent (F:=F) a) := by
  intro Y e t h tt
  apply allQ
  let xt := Term.here B e
  let hr := h.next .nat
  let p := F.argVisible hr xt (Term.fixed hr a)
  let q := F.argVisible hr xt tt.old
  exact (Form.conj (Form.arr p q) (Form.arr q p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem allGoodArg : ∀ t,R.GoodArg t→R.WAll t := by
  intro t ht
  apply Classical.byContradiction
  intro hn
  let Bad (a : Q B) := R.GoodArg a∧¬R.WAll a
  have bv : UnaryVisible B Bad := fun h t=>Form.conj (R.goodArgVis h t) (R.wAllVis h t).neg
  obtain ⟨a,ha,min⟩:=minimal R.goodArgWF bv ⟨t,ht,hn⟩
  have prior (b : Q B) (hb : R.GoodArg b) (lt : F.argBefore b a) : R.WAll b :=
    Classical.byContradiction fun hn=>min b ⟨hb,hn⟩ ⟨hb,ha.1,lt⟩
  let BadSub (s : Q B) := ∃ t,F.legal t∧ArgEquivalent (F:=F) a t∧R.M (F.idx t) s∧F.before s t∧¬R.W (F.idx t) s
  have sv : UnaryVisible B BadSub := by
    intro Y e s h st
    apply someQ
    let tt := Term.here B e
    let hr := h.next .nat
    let i := F.idxVisible hr tt
    exact Form.conj (F.legalVisible hr tt) (Form.conj (equivVis (F:=F) a hr tt)
      (Form.conj (F.guardVis hr (hr .real R.G) i st.old)
        (Form.conj (F.beforeVisible hr st.old tt) (graphSeen (hr .real R.G) i st.old).neg)))
  have side : ¬∃ s,BadSub s := by
    rintro ⟨s,hs⟩
    obtain ⟨b,⟨u,ul,ue,bm,bl,bn⟩,bmin⟩:=minimal F.subWF sv ⟨s,hs⟩
    let i := F.idx u
    have bi : F.leI (F.idx b) i := bm.2.1
    have beq : F.idx b=i := by
      rcases bi with h|e
      · apply False.elim
        apply bn
        exact R.coherent (F.idx b) i (.inl h) b
          (bm.2.2 (F.idx b) h b ((F.Elow _ _ _ bm.1 (.inr rfl)).mpr rfl))
      · exact e
    have ab : F.argBefore b a := (ue b).mpr ((F.sameTag b u bm.1 ul beq).mp bl)
    have everyExp : ∀ j r,F.Earg j r b→R.WAll r := by
      let P (j : Q B) := ∃ r,F.Earg j r b∧¬R.WAll r
      have pv : UnaryVisible B P := by
        intro Y e j h jt
        apply someQ
        let rt := Term.here B e
        let hr := h.next .nat
        exact Form.conj (F.EargVisible hr jt.old rt (Term.fixed hr b)) (R.wAllVis hr rt).neg
      intro j r h
      apply Classical.byContradiction
      intro rn
      obtain ⟨k,⟨z,hz,zn⟩,kmin⟩:=minimal F.indexWF pv ⟨j,r,h,rn⟩
      have below (d : Q B) (hd : F.indexBefore d k) (v : Q B) (hv : F.Earg d v b) : R.WAll v :=
        Classical.byContradiction fun no=>kmin d ⟨v,hv,no⟩ hd
      rcases F.indexTotal k i with ki|ke|ik
      · apply zn
        have hi : F.indexBefore k (F.idx b) := beq.symm ▸ ki
        exact ⟨k,bm.2.2 k ki z ((F.Ehigh _ _ _ bm.1 hi).mpr hz)⟩
      · have zik := eArgLegal (F:=F) bm.1 hz
        have zm : R.M k z := ⟨zik.1,zik.2,fun d hd v hv=>
          R.allToRow (below d hd v (F.Ecompose _ _ _ _ _ bm.1 (.inl hd) hz hv))
            (F.Elegal _ _ _ zik.1 hv).2⟩
        have bz : F.before z b := F.Ebefore _ _ bm.1 (by rwa [beq,←ke])
        have zbad : BadSub z := by
          refine ⟨u,ul,ue,?_,F.beforeTrans _ _ _ bz bl,?_⟩
          · simpa only [i,←ke] using zm
          · exact fun h=>zn ⟨i,h⟩
        exact bmin z zbad (F.Esub _ _ _ bm.1 hz)
      · have zik := eArgLegal (F:=F) bm.1 hz
        have zm : R.M k z := ⟨zik.1,zik.2,fun d hd v hv=>
          R.allToRow (below d hd v (F.Ecompose _ _ _ _ _ bm.1 (.inl hd) hz hv))
            (F.Elegal _ _ _ zik.1 hv).2⟩
        obtain ⟨u',ul',ui',ub',_,_⟩:=F.retag u k ul (F.admittedUp _ _ (F.legalIdx _ ul) ik) (.inl ik)
        obtain ⟨b',bl',bi',_,ba',be'⟩:=F.retag b k bm.1 (F.admittedUp _ _ (F.legalIdx _ ul) ik) (.inl (beq.symm ▸ ik))
        have ueq : ArgEquivalent (F:=F) a u' := fun x=>(ue x).trans (ub' x)
        have ab' : F.argBefore b' u' := (ub' b').mp ((ba' u).mp ((ue b).mp ab))
        have bt : F.before b' u' := (F.sameTag _ _ bl' ul' (bi'.trans ui'.symm)).mpr ab'
        have hb' : F.Earg k z b' := (be' _ _).mp hz
        have bz : F.before z b' := F.Ebefore _ _ bl' (by rwa [bi'])
        have zbad : BadSub z := by
          refine ⟨u',ul',ueq,?_,F.beforeTrans _ _ _ bz bt,?_⟩
          · rwa [ui']
          · exact fun h=>zn ⟨F.idx u',h⟩
        exact bmin z zbad (F.Esub _ _ _ bm.1 hz)
    exact bn (R.allToRow (prior b ⟨bm.1,everyExp⟩ ab) bi)
  have am : R.M (F.idx a) a := ⟨ha.1.1,.inr rfl,fun d hd r hr=>
    R.allToRow (ha.1.2 d r ((F.Ehigh _ _ _ ha.1.1 hd).mp hr)) (F.Elegal _ _ _ ha.1.1 hr).2⟩
  apply ha.2
  refine ⟨F.idx a,R.wClosed am ?_⟩
  intro s hs lt
  apply Classical.byContradiction
  intro no
  exact side ⟨s,a,ha.1.1,fun _=>Iff.rfl,hs,lt,no⟩

theorem allLegal : ∀ t,F.legal t→R.WAll t := by
  intro t ht
  apply Classical.byContradiction
  intro no
  let P (s : Q B) := F.legal s∧¬R.WAll s
  have pv : UnaryVisible B P := fun h t=>Form.conj (F.legalVisible h t) (R.wAllVis h t).neg
  obtain ⟨a,ha,min⟩:=minimal F.subWF pv ⟨t,ht,no⟩
  apply ha.2
  apply R.allGoodArg
  refine ⟨ha.1,?_⟩
  intro i r hr
  apply Classical.byContradiction
  intro rn
  exact min r ⟨(eArgLegal (F:=F) ha.1 hr).1,rn⟩ (F.Esub _ _ _ ha.1 hr)

theorem wf (R : F.Rows) : NoBad B (Restrict F.legal F.before) :=
  NoBad.mono R.wAllWF (fun _ _ h=>⟨R.allLegal _ h.1,R.allLegal _ h.2.1,h.2.2⟩)

#print axioms allGoodArg
#print axioms wf
#print axioms rows
#print axioms coherent
#print axioms wAllWF
end Rows

theorem wellFounded : NoBad B (Restrict F.legal F.before) := by
  obtain ⟨G,hG⟩:=F.rows
  exact Rows.wf ⟨G,hG⟩
#print axioms wellFounded
end Frame
end
end FiniteOrderAnalysis.HenkinNuCollapse

