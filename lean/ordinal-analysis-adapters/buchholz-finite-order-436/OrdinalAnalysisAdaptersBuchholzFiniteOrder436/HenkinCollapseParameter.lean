import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUParameter
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedU
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCollapseInsertion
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
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinCollapseInsertion
open FiniteOrderAnalysis.HenkinVisiblePadding ExtSupport
noncomputable section
variable {B : Base}

def BaseSpec (G H : Nat) (n : Q B) :=
  ∀ a b,BaseRel H a b↔padded (Old G n) (oldBefore G n) a b

theorem baseSpecSeen {Y : Type} {e : Y→Assign.Map} {G H : Y→Nat} {n : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (p : Atom e .real H) (nt : Term e n) :
    Form B.table e (fun y=>BaseSpec (G y) (H y) (n y)) := by
  apply allQ;apply allQ
  let a:=(Term.here B e).old (s:=.nat)
  let b:=Term.here B (ext .nat e)
  let hr:=(h.next .nat).next .nat
  let o:=oldSeen hr g.old.old nt.old.old a
  let oo:=oldSeen hr g.old.old nt.old.old b
  let cmp:=oldBeforeSeen hr g.old.old nt.old.old a b
  let l:=graphSeen p.old.old a b
  let rr:=Form.disj (Form.conj o (Form.conj oo cmp))
    (Form.conj o.neg (Form.disj oo (Form.conj oo.neg (seenLt a b))))
  exact (Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem baseExists (G : Nat) (n : Q B) : ∃ H,BaseSpec G H n := by
  have ov : UnaryVisible B (Old G n) := fun h a=>oldSeen h (h .real G) (Term.fixed h n) a
  have bv : BinaryVisible B (oldBefore G n) := fun h a b=>oldBeforeSeen h (h .real G) (Term.fixed h n) a b
  exact buildGraph (HenkinVisiblePadding.visible ov bv)

theorem baseSpecLocal {G H : Nat} {n : Q B}
    (h : ∀ i,i < n→∀ x,VGraph B G i x↔VGraph B H i x) (P : Nat) :
    BaseSpec G P n↔BaseSpec H P n := by
  have old (a : Q B) : Old G n a↔Old H n a := by
    by_cases nz:n=0
    · simp [Old,nz]
    · simp [Old,h (prev n) (prevLT n nz)]
  have bef (a b : Q B) : oldBefore G n a b↔oldBefore H n a b := by
    by_cases nz:n=0
    · simp [oldBefore,Old,nz]
    · simp [oldBefore,old,h (prev n) (prevLT n nz)]
  unfold BaseSpec
  simp [padded,old,bef]

/-- A finite-support argument language evaluated relative to a coded
binary relation. Its source formulas and support congruence are
uniform in the actual real name. -/
structure Parameter (B : Base) where
  support : Q B→Q B→Prop
  supportVisible : BinaryVisible B support
  valid : Nat→Q B→Prop
  before : Nat→Q B→Q B→Prop
  validVisible : ∀ {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {t : Y→Q B},
    Rich e→Atom e .real H→Term e t→Form B.table e (fun y=>valid (H y) (t y))
  beforeVisible : ∀ {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {t u : Y→Q B},
    Rich e→Atom e .real H→Term e t→Term e u→Form B.table e (fun y=>before (H y) (t y) (u y))
  validCongr : ∀ H H' {P : Q B→Prop},UnaryVisible B P→
    (∀ a b,P a→P b→(BaseRel H a b↔BaseRel H' a b))→
    ∀ t,Supports support P t→(valid H t↔valid H' t)
  beforeCongr : ∀ H H' {P : Q B→Prop},UnaryVisible B P→
    (∀ a b,P a→P b→(BaseRel H a b↔BaseRel H' a b))→
    ∀ a b,Supports support P a→Supports support P b→(before H a b↔before H' a b)
  trans : ∀ H,RelativeCompare.LinearBase (BaseRel (B:=B) H)→
    ∀ a b c,valid H a→valid H b→valid H c → before H a b → before H b c → before H a c
  irrefl : ∀ H,RelativeCompare.LinearBase (BaseRel (B:=B) H)→∀ a,valid H a→¬ before H a a
  total : ∀ H,RelativeCompare.LinearBase (BaseRel (B:=B) H)→∀ a b,valid H a→valid H b→
    before H a b∨a=b∨before H b a
  preserve : ∀ H,RelativeCompare.LinearBase (BaseRel (B:=B) H)→∀ P : Q B→Prop,UnaryVisible B P→
    NoBad B (Restrict P (BaseRel H))→NoBad B (Restrict (fun t=>valid H t∧Supports support P t) (before H))

namespace Parameter
variable (L : Parameter B)
theorem universalSupport (t : Q B) : Supports L.support (fun _=>True) t := fun _ _=>trivial

def evalValid (G : Nat) (n : Q B) := ∃ H,BaseSpec G H n∧L.valid H n
def evalArg (G : Nat) (n a b : Q B) := ∃ H,BaseSpec G H n∧L.before H a b

theorem evalValidSeen {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (nt : Term e n) :
    Form B.table e (fun y=>evalValid L (G y) (n y)) := by
  apply Form.some (s:=.real) (F:=fun H y=>BaseSpec (G y) H (n y)∧L.valid H (n y)) B.enough
  let p:=Atom.fresh .real e
  exact Form.conj (baseSpecSeen (h.next .real) g.old p nt.old)
    (L.validVisible (h.next .real) p nt.old)
theorem evalArgSeen : ArgVisible B (evalArg L) := by
  intro Y e G n a b h g nt aat bt
  apply Form.some (s:=.real) (F:=fun H y=>BaseSpec (G y) H (n y)∧L.before H (a y) (b y)) B.enough
  let p:=Atom.fresh .real e
  exact Form.conj (baseSpecSeen (h.next .real) g.old p nt.old)
    (L.beforeVisible (h.next .real) p aat.old bt.old)

def evaluator : Evaluator B where
  support := L.support
  supportVisible := L.supportVisible
  valid := evalValid L
  validVisible := evalValidSeen L
  validLocal := by
    intro G H n h
    unfold evalValid
    simp only [baseSpecLocal h]
  arg := evalArg L
  argVisible := evalArgSeen L
  argLocal := by
    intro G H n h a b
    unfold evalArg
    simp only [baseSpecLocal h]

theorem evalValidExact {G H : Nat} {n : Q B} (h : BaseSpec G H n) :
    evalValid L G n↔L.valid H n := by
  constructor
  · rintro ⟨H',h',hv⟩
    have eq (a b : Q B) : BaseRel H' a b↔BaseRel H a b := (h' a b).trans (h a b).symm
    exact (L.validCongr H' H (trueVisible B) (fun a b _ _=>eq a b) n (universalSupport L n)).mp hv
  · exact fun hv=>⟨H,h,hv⟩
theorem evalArgExact {G H : Nat} {n a b : Q B} (h : BaseSpec G H n) :
    evalArg L G n a b↔L.before H a b := by
  constructor
  · rintro ⟨H',h',hv⟩
    have eq (a b : Q B) : BaseRel H' a b↔BaseRel H a b := (h' a b).trans (h a b).symm
    exact (L.beforeCongr H' H (trueVisible B) (fun a b _ _=>eq a b) a b (universalSupport L a) (universalSupport L b)).mp hv
  · exact fun hv=>⟨H,h,hv⟩

namespace Bank
variable {L} (R : (evaluator L).Bank)

theorem supportOld {n t p : Q B} (ht : R.live n t) (hp : L.support p t) :
    Old R.G n p := by
  rcases (R.liveIff _ _).mp ht with ho|⟨ad,e⟩
  · exact ⟨ho.1,(R.supportBelow (prev n) t ho.2 p hp).1⟩
  · exact ad.2 p (e ▸ hp)
theorem oldSupport {n t : Q B} (h : R.live n t) : Supports L.support (Old R.G n) t :=
  fun _ hp=>(supportOld R) h hp

def globalSpec (H : Nat) := ∀ a b,BaseRel (B:=B) H a b↔padded R.carrier R.less a b
theorem globalExists : ∃ H,(globalSpec R) H := buildGraph (HenkinVisiblePadding.visible R.carrierVis R.lessVis)

theorem totalOnPadding (a b : Q B) : padded R.carrier R.less a b∨a=b∨padded R.carrier R.less b a := by
  by_cases ha:R.carrier a <;> by_cases hb:R.carrier b
  · simpa [padded,ha,hb] using R.lessTotal ha hb
  · exact .inr (.inr (.inr ⟨hb,.inl ha⟩))
  · exact .inl (.inr ⟨ha,.inl hb⟩)
  · simpa [padded,ha,hb] using Numerics.trichotomy a b

theorem globalLinear {H : Nat} (h : (globalSpec R) H) : RelativeCompare.LinearBase (BaseRel (B:=B) H) where
  trans a b c p q := (h _ _).mpr (HenkinVisiblePadding.trans (P:=R.carrier) (r:=R.less) (fun _ _ _=>R.lessTrans)
    _ _ _ ((h _ _).mp p) ((h _ _).mp q))
  irrefl a p := HenkinVisiblePadding.irrefl (P:=R.carrier) (r:=R.less) R.lessIrrefl a ((h _ _).mp p)
  total a b := by
    rcases totalOnPadding R a b with lt|e|lt
    · exact .inl ((h _ _).mpr lt)
    · exact .inr (.inl e)
    · exact .inr (.inr ((h _ _).mpr lt))

theorem baseAgreement {H H' : Nat} {n : Q B} (hg : (globalSpec R) H) (hp : BaseSpec R.G H' n)
    (a b : Q B) (ha : Old R.G n a) (hb : Old R.G n b) :
    BaseRel H' a b↔BaseRel H a b := by
  have ca : R.carrier a := ⟨prev n,ha.2⟩
  have cb : R.carrier b := ⟨prev n,hb.2⟩
  exact (hp a b).trans ((HenkinVisiblePadding.agrees ha hb).trans
    ((R.priorExact ha.1).trans ((R.stageExact ha.2 hb.2).symm.trans
      ((HenkinVisiblePadding.agrees ca cb).symm.trans (hg a b).symm))))

theorem argStage {H : Nat} (hg : (globalSpec R) H) (n a b : Q B) (ha : R.live n a) (hb : R.live n b) :
    (evaluator L).arg R.G n a b↔(R.carrier a ∧ R.carrier b ∧ L.before H a b) := by
  obtain ⟨H',hp⟩ := baseExists R.G n
  have pv : UnaryVisible B (Old R.G n) := fun h t=>oldSeen h (h .real R.G) (Term.fixed h n) t
  have h := (evalArgExact L hp).trans (L.beforeCongr H' H pv ((baseAgreement R) hg hp) _ _ ((oldSupport R) ha) ((oldSupport R) hb))
  exact h.trans ⟨fun t=>⟨⟨n,ha⟩,⟨n,hb⟩,t⟩,fun t=>t.2.2⟩

theorem validGlobal {H : Nat} (hg : (globalSpec R) H) {t : Q B} (ht : R.carrier t) : L.valid H t := by
  obtain ⟨H',hp⟩:=baseExists R.G t
  have pv : UnaryVisible B (Old R.G t) := fun h x=>oldSeen h (h .real R.G) (Term.fixed h t) x
  have ad:=R.bornAdmitted ht
  have sp : Supports L.support (Old R.G t) t := ad.2
  exact (L.validCongr H' H pv ((baseAgreement R) hg hp) t sp).mp ((evalValidExact L hp).mp ad.1)

def arg (H : Nat) (a b : Q B) := R.carrier a∧R.carrier b∧L.before H a b

theorem argLaws {H : Nat} (hg : (globalSpec R) H) : R.ArgLaws (arg R H) := {
  visible h a b := Form.conj (R.carrierVis h a) (Form.conj (R.carrierVis h b) (L.beforeVisible h (h .real H) a b))
  trans := fun a b c h g=>⟨h.1,g.2.1,L.trans H ((globalLinear R) hg) a b c
    ((validGlobal R) hg h.1) ((validGlobal R) hg h.2.1) ((validGlobal R) hg g.2.1) h.2.2 g.2.2⟩
  irrefl := fun a h=>L.irrefl H ((globalLinear R) hg) a ((validGlobal R) hg h.1) h.2.2
  total := by
    intro a b ha hb
    rcases L.total H ((globalLinear R) hg) a b ((validGlobal R) hg ha) ((validGlobal R) hg hb) with h|h|h
    · exact .inl ⟨ha,hb,h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hb,ha,h⟩)
  stage := (argStage R) hg }

theorem preserve {H : Nat} (hg : (globalSpec R) H) (P : Q B→Prop) (pv : UnaryVisible B P)
    (wf : NoBad B (Restrict P R.less)) :
    NoBad B (Restrict (fun t=>R.carrier t∧Supports (evaluator L).support P t) (arg R H)) := by
  let S (t : Q B) := P t∧R.carrier t
  have sv : UnaryVisible B S := fun h t=>Form.conj (pv h t) (R.carrierVis h t)
  have swf : NoBad B (Restrict S (BaseRel (B:=B) H)) := NoBad.mono wf (fun a b h=>
    ⟨h.1.1,h.2.1.1,(HenkinVisiblePadding.agrees h.1.2 h.2.1.2).mp ((hg a b).mp h.2.2)⟩)
  apply NoBad.mono (L.preserve H ((globalLinear R) hg) S sv swf)
  intro a b h
  have ok (t : Q B) (h : R.carrier t∧Supports (evaluator L).support P t) :
      L.valid H t∧Supports L.support S t := by
    refine ⟨(validGlobal R) hg h.1,?_⟩
    intro s hs
    exact ⟨h.2 _ hs,(R.fullSupportBelow h.1 hs).1⟩
  exact ⟨ok _ h.1,ok _ h.2.1,h.2.2.2.2⟩

theorem wellFounded : NoBad B (Restrict R.carrier R.less) := by
  obtain ⟨H,hg⟩ := (globalExists R)
  exact R.wellFounded ((argLaws R) hg) ((preserve R) hg)

#print axioms argLaws
#print axioms wellFounded
end Bank
end Parameter

def uParameter (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan) : Parameter B where
  support := Combined.USupport E
  supportVisible := Combined.uSupportSeen E
  valid := UValid T K
  before := UBefore
  validVisible := uValidSeen T K
  beforeVisible := uBeforeSeen
  validCongr := fun _ _ {_} pv eq t h=>uValidCongr T K E pv eq t ((Combined.uSupportExact E t).mp h)
  beforeCongr := fun _ _ {_} pv eq a b ha hb=>uBeforeCongr E pv eq
    ((Combined.uSupportExact E a).mp ha) ((Combined.uSupportExact E b).mp hb)
  trans := fun _ l a b c _ _ _=> (uBeforeLinear E l).trans a b c
  irrefl := fun _ l a _=> (uBeforeLinear E l).irrefl a
  total := fun _ l a b _ _=> (uBeforeLinear E l).total a b
  preserve := by
    intro H lin P pv wf
    apply NoBad.mono (uPreserveRestricted T K E lin pv wf)
    intro a b h
    exact ⟨⟨h.1.1,(Combined.uSupportExact E a).mp h.1.2⟩,
      ⟨h.2.1.1,(Combined.uSupportExact E b).mp h.2.1.2⟩,h.2.2⟩

theorem uBankWF (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan) :
    ∃ R : ((uParameter T K E).evaluator).Bank,NoBad B (Restrict R.carrier R.less) := by
  obtain ⟨R⟩:=((uParameter T K E).evaluator).existsBank
  exact ⟨R,Parameter.Bank.wellFounded R⟩
namespace PrefixSum
variable (A C : Parameter B)
def valid (H : Nat) (t : Q B) := (left t=0∧A.valid H (right t))∨
  (left t=S 0∧right t=0)∨(left t=S (S 0)∧C.valid H (right t))
def before (H : Nat) (a b : Q B) := left a < left b∨(left a=left b∧
  ((left a=0∧A.before H (right a) (right b))∨
   (left a=S (S 0)∧C.before H (right a) (right b))))
def support (p t : Q B) := (left t=0∧A.support p (right t))∨
  (left t=S (S 0)∧C.support p (right t))

theorem validSeen {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {t : Y→Q B}
    (h : Rich e) (g : Atom e .real H) (tt : Term e t) :
    Form B.table e (fun y=>valid A C (H y) (t y)) := by
  let i:=leftVisible h tt
  let w:=rightVisible h tt
  let z:=Term.fixed h (0 : Q B)
  let one:=Term.fixed h (S (0 : Q B))
  let two:=Term.fixed h (S (S (0 : Q B)))
  exact Form.disj (Form.conj (same i z) (A.validVisible h g w))
    (Form.disj (Form.conj (same i one) (same w z)) (Form.conj (same i two) (C.validVisible h g w)))
theorem beforeSeen {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {a b : Y→Q B}
    (h : Rich e) (g : Atom e .real H) (aat : Term e a) (bt : Term e b) :
    Form B.table e (fun y=>before A C (H y) (a y) (b y)) := by
  let i:=leftVisible h aat
  let j:=leftVisible h bt
  let x:=rightVisible h aat
  let y:=rightVisible h bt
  exact Form.disj (seenLt i j) (Form.conj (same i j)
    (Form.disj (Form.conj (same i (Term.fixed h 0)) (A.beforeVisible h g x y))
      (Form.conj (same i (Term.fixed h (S (S 0)))) (C.beforeVisible h g x y))))
theorem supportSeen : BinaryVisible B (support A C) := by
  intro Y e p t h pt tt
  let i:=leftVisible h tt
  let w:=rightVisible h tt
  exact Form.disj (Form.conj (same i (Term.fixed h 0)) (A.supportVisible h pt w))
    (Form.conj (same i (Term.fixed h (S (S 0)))) (C.supportVisible h pt w))

theorem s0 : (S (S 0) : Q B)≠0 := S_ne_zero _
theorem s1 : (S (S 0) : Q B)≠S 0 := fun h=>S_ne_zero _ (S_inj.mp h)
theorem z1 : (S 0 : Q B)≠0 := S_ne_zero _

theorem validLeft {H : Nat} {t : Q B} (h : valid A C H t) (e : left t=0) : A.valid H (right t) := by
  simpa [valid,e,Ne.symm (z1 (B:=B)),Ne.symm (s0 (B:=B))] using h
theorem validRight {H : Nat} {t : Q B} (h : valid A C H t) (e : left t=S (S 0)) : C.valid H (right t) := by
  simpa [valid,e,s0,s1] using h
theorem validMid {H : Nat} {t : Q B} (h : valid A C H t) (e : left t=S 0) : right t=0 := by
  simpa [valid,e,z1,Ne.symm (s1 (B:=B))] using h

theorem supportLeft {P : Q B→Prop} {t : Q B} (h : Supports (support A C) P t) (e : left t=0) :
    Supports A.support P (right t) := fun _ hp=>h _ (.inl ⟨e,hp⟩)
theorem supportRight {P : Q B→Prop} {t : Q B} (h : Supports (support A C) P t) (e : left t=S (S 0)) :
    Supports C.support P (right t) := fun _ hp=>h _ (.inr ⟨e,hp⟩)

theorem validCongr {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a→P b→(BaseRel H a b↔BaseRel H' a b)) (t : Q B) (hs : Supports (support A C) P t) :
    valid A C H t↔valid A C H' t := by
  constructor
  · rintro (⟨e,h⟩|h|⟨e,h⟩)
    · exact .inl ⟨e,(A.validCongr H H' pv eq _ (supportLeft A C hs e)).mp h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨e,(C.validCongr H H' pv eq _ (supportRight A C hs e)).mp h⟩)
  · rintro (⟨e,h⟩|h|⟨e,h⟩)
    · exact .inl ⟨e,(A.validCongr H H' pv eq _ (supportLeft A C hs e)).mpr h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨e,(C.validCongr H H' pv eq _ (supportRight A C hs e)).mpr h⟩)
theorem beforeCongr {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a→P b→(BaseRel H a b↔BaseRel H' a b))
    (a b : Q B) (ha : Supports (support A C) P a) (hb : Supports (support A C) P b) :
    before A C H a b↔before A C H' a b := by
  constructor
  · rintro (h|⟨e,⟨z,h⟩|⟨z,h⟩⟩)
    · exact .inl h
    · exact .inr ⟨e,.inl ⟨z,(A.beforeCongr H H' pv eq _ _ (supportLeft A C ha z) (supportLeft A C hb (e.symm.trans z))).mp h⟩⟩
    · exact .inr ⟨e,.inr ⟨z,(C.beforeCongr H H' pv eq _ _ (supportRight A C ha z) (supportRight A C hb (e.symm.trans z))).mp h⟩⟩
  · rintro (h|⟨e,⟨z,h⟩|⟨z,h⟩⟩)
    · exact .inl h
    · exact .inr ⟨e,.inl ⟨z,(A.beforeCongr H H' pv eq _ _ (supportLeft A C ha z) (supportLeft A C hb (e.symm.trans z))).mpr h⟩⟩
    · exact .inr ⟨e,.inr ⟨z,(C.beforeCongr H H' pv eq _ _ (supportRight A C ha z) (supportRight A C hb (e.symm.trans z))).mpr h⟩⟩

theorem trans {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    {a b c : Q B} (ha : valid A C H a) (hb : valid A C H b) (hc : valid A C H c)
    (h : before A C H a b) (g : before A C H b c) : before A C H a c := by
  rcases h with h|⟨e,h⟩ <;> rcases g with g|⟨f,g⟩
  · exact .inl (Numerics.lt_trans h g)
  · exact .inl (f ▸ h)
  · exact .inl (e.symm ▸ g)
  · rcases h with ⟨z,h⟩|⟨z,h⟩ <;> rcases g with ⟨w,g⟩|⟨w,g⟩
    · exact .inr ⟨e.trans f,.inl ⟨z,A.trans H lin _ _ _
        (validLeft A C ha z) (validLeft A C hb w) (validLeft A C hc (f.symm.trans w)) h g⟩⟩
    · exact (s0 (w.symm.trans (e.symm.trans z))).elim
    · exact (s0 (z.symm.trans (e.trans w))).elim
    · exact .inr ⟨e.trans f,.inr ⟨z,C.trans H lin _ _ _
        (validRight A C ha z) (validRight A C hb w) (validRight A C hc (f.symm.trans w)) h g⟩⟩
theorem irrefl {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) {a : Q B}
    (ha : valid A C H a) : ¬before A C H a a := by
  rintro (h|⟨_,⟨e,h⟩|⟨e,h⟩⟩)
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact A.irrefl H lin _ (validLeft A C ha e) h
  · exact C.irrefl H lin _ (validRight A C ha e) h
theorem total {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) {a b : Q B}
    (ha : valid A C H a) (hb : valid A C H b) : before A C H a b∨a=b∨before A C H b a := by
  rcases Numerics.trichotomy (left a) (left b) with h|e|h
  · exact .inl (.inl h)
  · rcases ha with ⟨z,h⟩|⟨z,h⟩|⟨z,h⟩
    · have w := e.symm.trans z
      rcases A.total H lin _ _ h (validLeft A C hb w) with h|h|h
      · exact .inl (.inr ⟨e,.inl ⟨z,h⟩⟩)
      · exact .inr (.inl (by rw [←joinEta a,←joinEta b,e,h]))
      · exact .inr (.inr (.inr ⟨e.symm,.inl ⟨w,h⟩⟩))
    · exact .inr (.inl (by rw [←joinEta a,←joinEta b,e,h,validMid A C hb (e.symm.trans z)]))
    · have w := e.symm.trans z
      rcases C.total H lin _ _ h (validRight A C hb w) with h|h|h
      · exact .inl (.inr ⟨e,.inr ⟨z,h⟩⟩)
      · exact .inr (.inl (by rw [←joinEta a,←joinEta b,e,h]))
      · exact .inr (.inr (.inr ⟨e.symm,.inr ⟨w,h⟩⟩))
  · exact .inr (.inr (.inl h))
theorem preserve {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) (P : Q B→Prop) (pv : UnaryVisible B P) (wf : NoBad B (Restrict P (BaseRel H))) :
    NoBad B (Restrict (fun t=>valid A C H t∧Supports (support A C) P t) (before A C H)) := by
  have uW := A.preserve H lin P pv wf
  have tW := C.preserve H lin P pv wf
  rintro ⟨N,⟨x,hx⟩,step⟩
  let I (i : Q B) := ∃ p,Mem B N p∧left p=i
  have iv : UnaryVisible B I := by
    intro Y e i h it
    apply someQ
    let p:=Term.here B e
    exact Form.conj (memVisible N (h.next .nat) p)
      (same (leftVisible (h.next .nat) p) it.old)
  obtain ⟨i,⟨x,hx,ix⟩,min⟩ := minimal (natNoBad B) iv ⟨left x,x,hx,rfl⟩
  let Img (p : Q B) := ∃ t,Mem B N t∧left t=i∧right t=p
  have mv : UnaryVisible B Img := by
    intro Y e p h pt
    apply someQ
    let t:=Term.here B e
    let hr:=h.next .nat
    exact Form.conj (memVisible N hr t) (Form.conj (same (leftVisible hr t) (Term.fixed hr i))
      (same (rightVisible hr t) pt.old))
  obtain ⟨D,hD⟩ := (unaryPredicate mv).comprehension B.enough
  have cv (p : Q B) : Mem B D p↔Img p := by simpa only [Mem,lit_raw] using hD (raw p)
  have sameIdx {a b : Q B} (ha : Mem B N a) (hb : left b=i) (h : before A C H a b) :
      left a=i ∧ ((i=0∧A.before H (right a) (right b))∨
       (i=S (S 0)∧C.before H (right a) (right b))) := by
    rcases h with h|⟨eq,e⟩
    · exact (min (left a) ⟨a,ha,rfl⟩ (hb ▸ h)).elim
    · have ie := eq.trans hb
      exact ⟨ie,ie ▸ e⟩
  obtain ⟨y,hy,yL,xL,lt⟩ := step x hx
  have idx := sameIdx hy ix lt
  have s0 : (S (S 0) : Q B)≠0 := S_ne_zero _
  have s1 : (S (S 0) : Q B)≠S 0 := fun h=>S_ne_zero _ (S_inj.mp h)
  have z1 : (S 0 : Q B)≠0 := S_ne_zero _
  rcases idx.2 with ⟨iz,_⟩|⟨it,_⟩
  · apply uW
    refine ⟨D,⟨right x,(cv _).mpr ⟨x,hx,ix,rfl⟩⟩,?_⟩
    intro w hw
    obtain ⟨p,hp,ip,rfl⟩ := (cv w).mp hw
    obtain ⟨q,hq,hqL,hpL,hqp⟩ := step p hp
    have eq:=sameIdx hq ip hqp
    have ul (t : Q B) (ti : left t=i) (h : valid A C H t∧Supports (support A C) P t) :
        A.valid H (right t)∧Supports A.support P (right t) := by
      have e:=ti.trans iz
      have a:=h.1
      unfold valid at a
      rw [e] at a
      simp [Ne.symm z1,Ne.symm s0] at a
      exact ⟨a,fun p hp=>h.2 p (.inl ⟨e,hp⟩)⟩
    have bp : A.before H (right q) (right p) := by
      rcases eq.2 with h|⟨h,_⟩
      · exact h.2
      · exact (s0 (h.symm.trans iz)).elim
    exact ⟨right q,(cv _).mpr ⟨q,hq,eq.1,rfl⟩,ul _ eq.1 hqL,ul _ ip hpL,bp⟩
  · apply tW
    refine ⟨D,⟨right x,(cv _).mpr ⟨x,hx,ix,rfl⟩⟩,?_⟩
    intro w hw
    obtain ⟨p,hp,ip,rfl⟩ := (cv w).mp hw
    obtain ⟨q,hq,hqL,hpL,hqp⟩ := step p hp
    have eq:=sameIdx hq ip hqp
    have tl (t : Q B) (ti : left t=i) (h : valid A C H t∧Supports (support A C) P t) :
        C.valid H (right t)∧Supports C.support P (right t) := by
      have e:=ti.trans it
      have a:=h.1
      unfold valid at a
      rw [e] at a
      simp [s0,s1] at a
      exact ⟨a,fun p hp=>h.2 p (.inr ⟨e,hp⟩)⟩
    have bp : C.before H (right q) (right p) := by
      rcases eq.2 with ⟨h,_⟩|h
      · exact (s0 (it.symm.trans h)).elim
      · exact h.2
    exact ⟨right q,(cv _).mpr ⟨q,hq,eq.1,rfl⟩,tl _ eq.1 hqL,tl _ ip hpL,bp⟩

def parameter : Parameter B where
  support:=support A C
  supportVisible:=supportSeen A C
  valid:=valid A C
  before:=before A C
  validVisible:=validSeen A C
  beforeVisible:=beforeSeen A C
  validCongr:=fun _ _ {_} pv eq t h=>validCongr A C pv eq t h
  beforeCongr:=fun _ _ {_} pv eq a b ha hb=>beforeCongr A C pv eq a b ha hb
  trans:=fun _ lin _ _ _ ha hb hc h g=>trans A C lin ha hb hc h g
  irrefl:=fun _ lin _ ha=>irrefl A C lin ha
  total:=fun _ lin _ _ ha hb=>total A C lin ha hb
  preserve:=fun _ lin P pv wf=>preserve A C lin P pv wf
end PrefixSum

theorem prefixedBankWF (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (C : Parameter B) :
    ∃ R : ((PrefixSum.parameter (uParameter T K E) C).evaluator).Bank,
      NoBad B (Restrict R.carrier R.less) := by
  obtain ⟨R⟩:=((PrefixSum.parameter (uParameter T K E) C).evaluator).existsBank
  exact ⟨R,Parameter.Bank.wellFounded R⟩

#print axioms prefixedBankWF
#print axioms uBankWF
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

