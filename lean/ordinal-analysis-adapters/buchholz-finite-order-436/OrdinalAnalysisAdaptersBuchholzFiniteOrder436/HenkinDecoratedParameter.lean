import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedWords
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open FiniteOrderAnalysis.HenkinDecoratedTrie
noncomputable section
variable {B : Base}

def RealVisible (B : Base) (F : Nat→Q B→Q B→Prop) :=
  ∀ {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {a b : Y→Q B},
    Rich e→Atom e .real H→Term e a→Term e b→Form B.table e (fun y=>F (H y) (a y) (b y))

namespace ParamLex
variable (F : Nat→Q B→Q B→Prop) (top : Bool)

def spec (H C : Nat) := ∀ a b,VGraph B C a b↔lexRule top (F H) C a b
def lt (H : Nat) (a b : Q B) := ∃ C,spec F top H C∧VGraph B C a b

variable (fv : RealVisible B F)
include fv in
theorem ruleSeen {Y : Type} {e : Y→Assign.Map} {H C : Y→Nat} {a b : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) (aat : Term e a) (bt : Term e b) :
    Form B.table e (fun y=>lexRule top (F (H y)) (C y) (a y) (b y)) := by
  let az:=same aat (Term.fixed h 0)
  let bz:=same bt (Term.fixed h 0)
  have l : Form B.table e (fun y=>if top then a y≠0∧b y=0 else a y=0∧b y≠0) := by
    cases top
    · exact Form.conj az bz.neg
    · exact Form.conj az.neg bz
  exact Form.disj l (Form.conj az.neg (Form.conj bz.neg (Form.disj (fv h base aat.head bt.head)
    (Form.conj (same aat.head bt.head) (graphSeen c aat.tail bt.tail)))))

include fv in
theorem specSeen {Y : Type} {e : Y→Assign.Map} {H C : Y→Nat}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) :
    Form B.table e (fun y=>spec F top (H y) (C y)) := by
  apply allQ;apply allQ
  let a:=(Term.here B e).old (s:=.nat)
  let b:=Term.here B (ext .nat e)
  let hr:=(h.next .nat).next .nat
  let p:=graphSeen c.old.old a b
  let q:=ruleSeen F top fv hr base.old.old c.old.old a b
  exact (Form.conj (Form.arr p q) (Form.arr q p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include fv in
theorem visible : RealVisible B (lt F top) := by
  intro Y e H a b h base aat bt
  apply Form.some (s:=.real) (F:=fun C y=>spec F top (H y) C∧VGraph B C (a y) (b y)) B.enough
  let c:=Atom.fresh .real e
  exact Form.conj (specSeen F top fv (h.next .real) base.old c)
    (graphSeen c aat.old bt.old)

include fv in
theorem existsSpec (H : Nat) : ∃ C,spec F top H C := by
  obtain ⟨C⟩:=lexExists top (r:=F H) (fun h a b=>fv h (h .real H) a b)
  exact ⟨C.G,C.spec⟩
def ofSpec {H C : Nat} (h : spec F top H C) : Lex top (F H) := ⟨C,h⟩
theorem exactCmp {H C : Nat} (h : spec F top H C) (a b : Q B) :
    lt F top H a b↔VGraph B C a b := by
  constructor
  · rintro ⟨D,hd,hv⟩
    exact (prefixAgreement (lexLocal top (F H)) (n:=S a) (m:=S a)
      (fun i _ x=>hd i x) (fun i _ x=>h i x) a (Numerics.le_refl _) (Numerics.le_refl _) b).mp hv
  · exact fun h' => ⟨C,h,h'⟩
include fv in
theorem linear {H : Nat} (lin : RelativeCompare.LinearBase (F H)) :
    RelativeCompare.LinearBase (lt F top H) := by
  obtain ⟨C,hc⟩:=existsSpec F top fv H
  let D:=ofSpec F top hc
  refine ⟨?_,?_,?_⟩
  · intro a b c h g
    exact (exactCmp F top hc a c).mpr (D.trans lin _ _ _ ((exactCmp F top hc a b).mp h) ((exactCmp F top hc b c).mp g))
  · intro a h
    exact D.irrefl lin a ((exactCmp F top hc a a).mp h)
  · intro a b
    rcases D.total lin a b with h|h|h
    · exact .inl ((exactCmp F top hc a b).mpr h)
    · exact .inr (.inl h)
    · exact .inr (.inr ((exactCmp F top hc b a).mpr h))

include fv in
theorem agrees (M : Membership B) {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a → P b →(F H a b↔F H' a b)) {a b : Q B}
    (ha : M.supports P a) (hb : M.supports P b) : lt F top H a b↔lt F top H' a b := by
  obtain ⟨C,hc⟩:=existsSpec F top fv H
  obtain ⟨D,hd⟩:=existsSpec F top fv H'
  exact (exactCmp F top hc a b).trans (((ofSpec F top hc).agrees M (ofSpec F top hd) pv eq a b ha hb).trans
    (exactCmp F top hd a b).symm)

end ParamLex

theorem baseSeen : RealVisible B BaseRel := fun _ h a b=>graphSeen h a b

def alphaBefore (H : Nat) (a b : Q B) := length a < length b∨
  (length a=length b∧ParamLex.lt BaseRel false H a b)
theorem alphaSeen : RealVisible B alphaBefore := fun h g a b=>
  Form.disj (seenLt (Term.one lengthCode a) (Term.one lengthCode b))
    (Form.conj (same (Term.one lengthCode a) (Term.one lengthCode b))
      (ParamLex.visible BaseRel false baseSeen h g a b))

theorem alphaLinear {H : Nat} (h : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    RelativeCompare.LinearBase (alphaBefore (B:=B) H) := by
  obtain ⟨C,hc⟩ := ParamLex.existsSpec BaseRel false baseSeen H
  let D:=ParamLex.ofSpec BaseRel false hc
  have eq (a b : Q B) : alphaBefore H a b↔Alphabet.before D a b := by
    unfold alphaBefore Alphabet.before
    rw [ParamLex.exactCmp BaseRel false hc]
    rfl
  have L:=Alphabet.linear D h
  exact ⟨fun a b c h g=>(eq a c).mpr (L.trans _ _ _ ((eq a b).mp h) ((eq b c).mp g)),
    fun a h=>L.irrefl _ ((eq a a).mp h),
    fun a b=>by simpa only [eq] using L.total a b⟩

theorem alphaWF (M : Membership B) {H : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (wf : NoBad B (Restrict P (BaseRel (B:=B) H))) :
    NoBad B (Restrict (M.supports P) (alphaBefore (B:=B) H)) := by
  obtain ⟨C,hc⟩ := ParamLex.existsSpec BaseRel false baseSeen H
  let D:=ParamLex.ofSpec BaseRel false hc
  have eq (a b : Q B) : alphaBefore H a b↔Alphabet.before D a b := by
    unfold alphaBefore Alphabet.before
    rw [ParamLex.exactCmp BaseRel false hc]
    rfl
  exact NoBad.mono (Alphabet.wellFounded M D pv wf) (fun a b h=>⟨h.1,h.2.1,(eq a b).mp h.2.2⟩)

theorem alphaCongr (M : Membership B) {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a → P b →(BaseRel (B:=B) H a b↔BaseRel H' a b))
    {a b : Q B} (ha : M.supports P a) (hb : M.supports P b) :
    alphaBefore H a b↔alphaBefore H' a b := by
  unfold alphaBefore
  rw [ParamLex.agrees BaseRel false baseSeen M pv eq ha hb]

def historyBefore (H : Nat) := ParamLex.lt (alphaBefore (B:=B)) true H
theorem historySeen : RealVisible B historyBefore := ParamLex.visible alphaBefore true alphaSeen
theorem historyLinear {H : Nat} (h : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    RelativeCompare.LinearBase (historyBefore (B:=B) H) := ParamLex.linear alphaBefore true alphaSeen (alphaLinear h)

def increasing (H : Nat) (w : Q B) :=
  ∀ p a b t,w=cat p (push a (push b t)) → BaseRel H a b

theorem increasingSeen {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {w : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (wt : Term e w) :
    Form B.table e (fun y=>increasing (H y) (w y)) := by
  apply allQ;apply allQ;apply allQ;apply allQ
  let p:=(Term.here B e).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
  let a:=(Term.here B (ext .nat e)).old (s:=.nat) |>.old (s:=.nat)
  let b:=(Term.here B (ext .nat (ext .nat e))).old (s:=.nat)
  let t:=Term.here B (ext .nat (ext .nat (ext .nat e)))
  let hr:=(((h.next .nat).next .nat).next .nat).next .nat
  exact Form.arr (same wt.old.old.old.old (Term.cat hr p (a.push (b.push t)))) (graphSeen base.old.old.old.old a b)

theorem increasingCongr (M : Membership B) {H H' : Nat} {P : Q B→Prop}
    (eq : ∀ a b,P a → P b →(BaseRel (B:=B) H a b↔BaseRel H' a b))
    {w : Q B} (h : M.supports P w) : increasing H w↔increasing H' w := by
  have mem (p a b t : Q B) (e : w=cat p (push a (push b t))) : P a∧P b := by
    exact ⟨h _ (e.symm ▸ (M.concat _ _ _).mpr (.inr ((M.cons _ _ _).mpr (.inl rfl)))),
      h _ (e.symm ▸ (M.concat _ _ _).mpr (.inr ((M.cons _ _ _).mpr (.inr ((M.cons _ _ _).mpr (.inl rfl))))))⟩
  exact ⟨fun g p a b t e=>(eq a b (mem p a b t e).1 (mem p a b t e).2).mp (g p a b t e),
    fun g p a b t e=>(eq a b (mem p a b t e).1 (mem p a b t e).2).mpr (g p a b t e)⟩

/-- The exact digit-side obligations. A later adapter supplies the
original literal clock-history acceptance and padded KB comparison. -/
structure DigitPolicy (B : Base) where
  accepted : Q B→Prop
  acceptedVisible : UnaryVisible B accepted
  before : Q B→Q B→Prop
  wf : NoBad B before
  childLower : ∀ d a t,accepted (cat d (push a t))→before (cat d (push a 0)) d

namespace History
variable (M : Membership B) (D : DigitMap B) (K : DigitPolicy B)

def support (p w : Q B) := ∃ a,M.has w a∧M.has a p
theorem supportSeen : BinaryVisible B (support M) := by
  intro Y e p w h pt wt
  apply someQ
  let a:=Term.here B e
  let hr:=h.next .nat
  exact Form.conj (M.visible hr wt.old a) (M.visible hr a pt.old)

theorem supportExact {P : Q B→Prop} (w : Q B) :
    Supports (support M) P w↔M.supports (M.supports P) w :=
  ⟨fun h a ha p hp=>h p ⟨a,ha,hp⟩,fun h p ⟨a,ha,hp⟩=>h a ha p hp⟩

def valid (H : Nat) (w : Q B) := (∀ a,M.has w a → increasing H a)∧∃ d,D.val w d∧K.accepted d
theorem validSeen {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {w : Y→Q B}
    (h : Rich e) (g : Atom e .real H) (wt : Term e w) :
    Form B.table e (fun y=>valid M D K (H y) (w y)) := by
  apply Form.conj
  · apply allQ
    let a:=Term.here B e
    let hr:=h.next .nat
    exact Form.arr (M.visible hr wt.old a) (increasingSeen hr g.old a)
  · apply someQ
    let d:=Term.here B e
    let hr:=h.next .nat
    exact Form.conj (D.visible hr wt.old d) (K.acceptedVisible hr d)

theorem validCongr {H H' : Nat} {P : Q B→Prop}
    (eq : ∀ a b,P a → P b →(BaseRel (B:=B) H a b↔BaseRel H' a b))
    (w : Q B) (h : Supports (support M) P w) :
    valid M D K H w↔valid M D K H' w := by
  have hs:=(supportExact M w).mp h
  exact ⟨fun v=>⟨fun a ha=>(increasingCongr M eq (hs a ha)).mp (v.1 a ha),v.2⟩,
    fun v=>⟨fun a ha=>(increasingCongr M eq (hs a ha)).mpr (v.1 a ha),v.2⟩⟩

theorem beforeCongr {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a → P b →(BaseRel (B:=B) H a b↔BaseRel H' a b))
    (a b : Q B) (ha : Supports (support M) P a) (hb : Supports (support M) P b) :
    historyBefore H a b↔historyBefore H' a b :=
  ParamLex.agrees alphaBefore true alphaSeen M (M.supportsSeen pv)
    (fun _ _ ha hb=>alphaCongr M pv eq ha hb) ((supportExact M a).mp ha) ((supportExact M b).mp hb)

theorem preserve {H : Nat} {P : Q B→Prop} (pv : UnaryVisible B P) (wf : NoBad B (Restrict P (BaseRel (B:=B) H))) :
    NoBad B (Restrict (fun t=>valid M D K H t∧Supports (support M) P t) (historyBefore (B:=B) H)) := by
  obtain ⟨L,hl⟩:=ParamLex.existsSpec alphaBefore true alphaSeen H
  let C:=ParamLex.ofSpec alphaBefore true hl
  have cmp (a b : Q B) : historyBefore H a b↔C.lt a b := ParamLex.exactCmp alphaBefore true hl a b
  let F : HenkinDecoratedTrie.Frame B := {
    valid:=fun t=>valid M D K H t∧Supports (support M) P t,
    validVisible:=fun h t=>Form.conj (validSeen M D K h (h .real H) t)
      (supportsVisible (supportSeen M) pv h t),
    wordBefore:=historyBefore H,
    wordVisible:=fun h a b=>historySeen h (h .real H) a b,
    emptyTop:=fun x h=>by have e := (C.zeroLeft x).mp ((cmp _ _).mp h);exact Bool.noConfusion e.1,
    alphabet:=M.supports P,
    alphabetBefore:=alphaBefore H,
    alphabetWF:=alphaWF M pv wf,
    digit:=D.val,digitVisible:=D.visible,digitTotal:=D.total,
    digitBefore:=K.before,digitWF:=K.wf,
    childBelow:=by
      intro p a t d e hd he hv
      obtain ⟨b,hb⟩:=D.total t
      have ht:=D.concat p (push a t) d (push (length a) b) hd ((D.pushIff _ _ _).mpr ⟨b,hb,rfl⟩)
      have he' := D.concat p (push a 0) d (push (length a) 0) hd ((D.pushIff _ _ _).mpr ⟨0,(D.zero _).mpr rfl,rfl⟩)
      have eq:=D.unique _ _ _ he he'
      obtain ⟨v,hv',hacc⟩:=hv.1.2
      have ve:=D.unique _ _ _ hv' ht
      rw [ve] at hacc
      exact eq.symm ▸ K.childLower _ _ _ hacc,
    headValid:=by
      intro p a t h
      have hs:=(supportExact M _).mp h.2
      exact hs _ ((M.concat _ _ _).mpr (.inr ((M.cons _ _ _).mpr (.inl rfl)))),
    consCompare:=fun a b y x h=>(C.cons _ _ _ _).mp ((cmp _ _).mp h) |>.elim Or.inl
      (fun ⟨e,h⟩=>Or.inr ⟨e,(cmp _ _).mpr h⟩) }
  exact F.wellFounded

def parameter : Parameter B where
  support:=support M
  supportVisible:=supportSeen M
  valid:=valid M D K
  before:=historyBefore
  validVisible:=validSeen M D K
  beforeVisible:=historySeen
  validCongr:=fun _ _ {_} _ eq t h=>validCongr M D K eq t h
  beforeCongr:=fun _ _ {_} pv eq a b ha hb=>beforeCongr M pv eq a b ha hb
  trans:=fun _ lin _ _ _ _ _ _=> (historyLinear lin).trans _ _ _
  irrefl:=fun _ lin _ _=> (historyLinear lin).irrefl _
  total:=fun _ lin _ _ _ _=> (historyLinear lin).total _ _
  preserve:=fun _ _ _ pv wf=>preserve M D K pv wf
#print axioms preserve
#print axioms parameter
end History
end
end FiniteOrderAnalysis.HenkinDecoratedWords

