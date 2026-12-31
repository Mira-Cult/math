import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeWordOrder
import CollapsingOrdinals.Insertion
import FiniteOrderAnalysis.HenkinCollapseWellFounded
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCollapseInsertion
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare (strongInduction packedLT)
noncomputable section
variable {B : Base}

def ArgVisible (B : Base) (R : Nat→Q B→Q B→Q B→Prop) : Prop :=
  ∀ {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n a b : Y→Q B},
    Rich e→Atom e .real G→Term e n→Term e a→Term e b→Form B.table e (fun y=>R (G y) (n y) (a y) (b y))
def ArgLocal (B : Base) (R : Nat→Q B→Q B→Q B→Prop) : Prop :=
  ∀ G H n,(∀ i,i<n→∀ x,VGraph B G i x↔VGraph B H i x)→∀ a b,R G n a b↔R H n a b

structure Evaluator (B : Base) where
  support : Q B→Q B→Prop
  supportVisible : BinaryVisible B support
  valid : Nat→Q B→Prop
  validVisible : ∀ {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n : Y→Q B},
    Rich e→Atom e .real G→Term e n→Form B.table e (fun y=>valid (G y) (n y))
  validLocal : ∀ G H n,(∀ i,i<n→∀ x,VGraph B G i x↔VGraph B H i x)→(valid G n↔valid H n)
  arg : Nat→Q B→Q B→Q B→Prop
  argVisible : ArgVisible B arg
  argLocal : ArgLocal B arg

def prev (n : Q B) := Aperture.PRA.P n
theorem prevVis : VisibleMap B prev := fun _ t=>Term.one Aperture.Code.pred t
theorem prevSucc (n : Q B) : prev (S n)=n := by rw [←succExact];exact Aperture.PRA.predS _
theorem prevLT (n : Q B) (nz : n≠0) : prev n<n := by
  have e : Aperture.PRA.S (prev n)=n := Aperture.PRA.pos (fun h=>nz (h.trans (zeroExact B)))
  rw [succExact] at e
  have h : prev n < S (prev n) := Numerics.lt_s (Numerics.le_refl _)
  rw [e] at h
  exact h

def Old (G : Nat) (n a : Q B) := n≠0 ∧ VGraph B G (prev n) (join a a)
def oldBefore (G : Nat) (n a b : Q B) := Old G n a∧Old G n b∧a≠b∧VGraph B G (prev n) (join a b)

theorem oldSeen {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n a : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (nt : Term e n) (aat : Term e a) :
    Form B.table e (fun y=>Old (G y) (n y) (a y)) :=
  Form.conj (same nt (Term.fixed h 0)).neg (graphSeen g (prevVis h nt) (joinSeen aat aat))

theorem oldBeforeSeen {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n a b : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (nt : Term e n) (aat : Term e a) (bt : Term e b) :
    Form B.table e (fun y=>oldBefore (G y) (n y) (a y) (b y)) :=
  Form.conj (oldSeen h g nt aat) (Form.conj (oldSeen h g nt bt)
    (Form.conj (same aat bt).neg (graphSeen g (prevVis h nt) (joinSeen aat bt))))

namespace Evaluator
variable (E : Evaluator B)

def admit (G : Nat) (n : Q B) := E.valid G n∧∀ a,E.support a n→Old G n a
def Upper (G : Nat) (n a : Q B) := Old G n a∧E.arg G n n a∧
  ∀ p,E.support p n → oldBefore G n p a
def Cut (G : Nat) (n a : Q B) := ∃ b,E.Upper G n b∧(b=a∨oldBefore G n b a)

theorem admitSeen {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (nt : Term e n) :
    Form B.table e (fun y=>E.admit (G y) (n y)) := by
  apply Form.conj (E.validVisible h g nt)
  apply allQ
  let p:=Term.here B e
  let hr:=h.next .nat
  exact Form.arr (E.supportVisible hr p nt.old) (oldSeen hr g.old nt.old p)

theorem upperSeen {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n a : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (nt : Term e n) (aat : Term e a) :
    Form B.table e (fun y=>E.Upper (G y) (n y) (a y)) := by
  apply Form.conj (oldSeen h g nt aat)
  apply Form.conj (E.argVisible h g nt nt aat)
  apply allQ
  let p:=Term.here B e
  let hr:=h.next .nat
  exact Form.arr (E.supportVisible hr p nt.old) (oldBeforeSeen hr g.old nt.old p aat.old)

theorem cutSeen {Y : Type} {e : Y→Assign.Map} {G : Y→Nat} {n a : Y→Q B}
    (h : Rich e) (g : Atom e .real G) (nt : Term e n) (aat : Term e a) :
    Form B.table e (fun y=>E.Cut (G y) (n y) (a y)) := by
  apply someQ
  let b:=Term.here B e
  let hr:=h.next .nat
  exact Form.conj (E.upperSeen hr g.old nt.old b)
    (Form.disj (same b aat.old) (oldBeforeSeen hr g.old nt.old b aat.old))

def rule (G : Nat) (n key : Q B) := let a:=left key;let b:=right key
  (Old G n a∧Old G n b∧VGraph B G (prev n) key)∨
  (E.admit G n∧((a=n∧b=n)∨(a=n∧Old G n b∧E.Cut G n b)∨
    (Old G n a∧b=n∧¬ E.Cut G n a)))

theorem ruleVisible : RowVisible B E.rule := by
  intro Y e G n key h g nt kt
  let a:=leftVisible h kt
  let b:=rightVisible h kt
  exact Form.disj (Form.conj (oldSeen h g nt a) (Form.conj (oldSeen h g nt b)
    (graphSeen g (prevVis h nt) kt)))
    (Form.conj (E.admitSeen h g nt)
      (Form.disj (Form.conj (same a nt) (same b nt))
        (Form.disj (Form.conj (same a nt) (Form.conj (oldSeen h g nt b) (E.cutSeen h g nt b)))
          (Form.conj (oldSeen h g nt a) (Form.conj (same b nt) (E.cutSeen h g nt a).neg)))))

theorem ruleLocal : Local B E.rule := by
  intro G H n h key
  by_cases nz:n=0
  · subst n
    unfold rule admit Old
    have v := E.validLocal G H 0 h
    simp [v]
  · have hg := h (prev n) (prevLT n nz)
    have ho (a : Q B) : Old G n a↔Old H n a := by simp [Old,hg]
    have hb (a b : Q B) : oldBefore G n a b↔oldBefore H n a b := by simp [oldBefore,ho,hg]
    have ha : E.admit G n↔E.admit H n := by simp [admit,E.validLocal G H n h,ho]
    have hu (a : Q B) : E.Upper G n a↔E.Upper H n a := by simp [Upper,ho,hb,E.argLocal G H n h]
    have hc (a : Q B) : E.Cut G n a↔E.Cut H n a := by simp [Cut,hu,hb]
    simp [rule,ho,hg,ha,hc]

structure Bank where
  G : Nat
  spec : ∀ n key,VGraph B G n key↔E.rule G n key

theorem existsBank : Nonempty E.Bank := by
  obtain ⟨G,h⟩ := setRecursion E.ruleVisible E.ruleLocal
  exact ⟨⟨G,h⟩⟩

namespace Bank
variable {E} (R : E.Bank)
def live (n a : Q B) := VGraph B R.G n (join a a)
def before (n a b : Q B) := live R n a∧live R n b∧a≠b∧VGraph B R.G n (join a b)
theorem liveSeen {Y : Type} {e : Y→Assign.Map} {n a : Y→Q B}
    (h : Rich e) (nt : Term e n) (aat : Term e a) :
    Form B.table e (fun y=>R.live (n y) (a y)) :=
  graphSeen (h .real R.G) nt (joinSeen aat aat)
theorem beforeSeen {Y : Type} {e : Y→Assign.Map} {n a b : Y→Q B}
    (h : Rich e) (nt : Term e n) (aat : Term e a) (bt : Term e b) :
    Form B.table e (fun y=>R.before (n y) (a y) (b y)) :=
  Form.conj (R.liveSeen h nt aat) (Form.conj (R.liveSeen h nt bt)
    (Form.conj (same aat bt).neg (graphSeen (h .real R.G) nt (joinSeen aat bt))))

theorem liveIff (n a : Q B) : R.live n a↔Old R.G n a∨(E.admit R.G n∧a=n) := by
  rw [live,R.spec]
  unfold Evaluator.rule
  simp only [leftJoin,rightJoin]
  constructor
  · rintro (⟨h,_,_⟩|⟨h,(⟨e,_⟩|⟨e,_,_⟩|⟨_,e,_⟩)⟩)
    · exact .inl h
    · exact .inr ⟨h,e⟩
    · exact .inr ⟨h,e⟩
    · exact .inr ⟨h,e⟩
  · rintro (h|⟨h,e⟩)
    · exact .inl ⟨h,h,h.2⟩
    · exact .inr ⟨h,.inl ⟨e,e⟩⟩

theorem liveBound : ∀ n a,R.live n a→a ≤ n := by
  apply strongInduction (P:=fun n=>∀ a,R.live n a→a ≤ n)
  · apply allQ
    let nt:=(Term.here B base).old (s:=.nat)
    let aat:=Term.here B (ext .nat base)
    let h := (root.next .nat).next .nat
    exact Form.arr (R.liveSeen h nt aat) (seenLe aat nt)
  · intro n ih a h
    rcases (R.liveIff _ _).mp h with h|⟨_,e⟩
    · exact Numerics.le_trans (ih (prev n) (prevLT n h.1) a h.2) (lt_le (prevLT n h.1))
    · exact e ▸ Numerics.le_refl _

theorem oldFresh (n : Q B) : ¬Old R.G n n := fun h=>
  Numerics.not_lt (R.liveBound (prev n) n h.2) (prevLT n h.1)
theorem oldBound {n a : Q B} (h : Old R.G n a) : a < n :=
  le_lt_trans (R.liveBound (prev n) a h.2) (prevLT n h.1)

theorem oldAfter {n a b : Q B} (ha : Old R.G n a) (hb : Old R.G n b) :
    R.before n a b↔oldBefore R.G n a b := by
  have an : a≠n := fun e=>R.oldFresh n (e ▸ ha)
  have bn : b≠n := fun e=>R.oldFresh n (e ▸ hb)
  unfold before oldBefore
  rw [R.liveIff,R.liveIff,R.spec]
  simp [Evaluator.rule,leftJoin,rightJoin,ha,hb,an,bn]

theorem freshLeft {n b : Q B} (hb : Old R.G n b) :
    R.before n n b ↔ E.admit R.G n∧E.Cut R.G n b := by
  have bn : b≠n := fun e=>R.oldFresh n (e ▸ hb)
  unfold before
  rw [R.liveIff,R.liveIff,R.spec]
  simp [Evaluator.rule,leftJoin,rightJoin,hb,bn,R.oldFresh,Ne.symm bn]

theorem freshRight {n a : Q B} (ha : Old R.G n a) :
    R.before n a n ↔ E.admit R.G n∧¬E.Cut R.G n a := by
  have an : a≠n := fun e=>R.oldFresh n (e ▸ ha)
  unfold before
  rw [R.liveIff,R.liveIff,R.spec]
  simp [Evaluator.rule,leftJoin,rightJoin,ha,an,R.oldFresh]

theorem beforeIrrefl (n a : Q B) : ¬R.before n a a := fun h=>h.2.2.1 rfl

theorem priorExact {n a b : Q B} (hn : n≠0) :
    oldBefore R.G n a b↔R.before (prev n) a b := by
  simp [oldBefore,Old,hn,before,live]

def Linear (n : Q B) :=
  (∀ a b c,R.before n a b→R.before n b c→R.before n a c)∧
  (∀ a b,R.live n a→R.live n b→R.before n a b∨a=b∨R.before n b a)

theorem linearSeen : Predicate B R.Linear := by
  apply Form.conj
  · apply allQ;apply allQ;apply allQ
    let n:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    let a:=(Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat)
    let b:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
    let c:=Term.here B (ext .nat (ext .nat (ext .nat base)))
    let h := (((root.next .nat).next .nat).next .nat).next .nat
    exact Form.arr (R.beforeSeen h n a b) (Form.arr (R.beforeSeen h n b c) (R.beforeSeen h n a c))
  · apply allQ;apply allQ
    let n:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let a:=(Term.here B (ext .nat base)).old (s:=.nat)
    let b:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (R.liveSeen h n a) (Form.arr (R.liveSeen h n b)
      (Form.disj (R.beforeSeen h n a b) (Form.disj (same a b) (R.beforeSeen h n b a))))

theorem linearAll : ∀ n,R.Linear n := by
  apply strongInduction R.linearSeen
  intro n ih
  have oldTrans (a b c : Q B) (h : oldBefore R.G n a b) (g : oldBefore R.G n b c) :
      oldBefore R.G n a c := by
    have hn:=h.1.1
    exact (R.priorExact hn).mpr ((ih (prev n) (prevLT n hn)).1 _ _ _
      ((R.priorExact hn).mp h) ((R.priorExact hn).mp g))
  have oldTotal (a b : Q B) (ha : Old R.G n a) (hb : Old R.G n b) :
      oldBefore R.G n a b∨a=b∨oldBefore R.G n b a := by
    have hn:=ha.1
    have h:=(ih (prev n) (prevLT n hn)).2 a b ha.2 hb.2
    simpa only [←R.priorExact hn] using h
  have cutUp (a b : Q B) (h : E.Cut R.G n a) (lt : oldBefore R.G n a b) : E.Cut R.G n b := by
    obtain ⟨c,hc,e|e⟩:=h
    · exact ⟨c,hc,.inr (e.symm ▸ lt)⟩
    · exact ⟨c,hc,.inr (oldTrans _ _ _ e lt)⟩
  constructor
  · intro a b c h g
    have ha := (R.liveIff _ _).mp h.1
    have hb := (R.liveIff _ _).mp h.2.1
    have hc := (R.liveIff _ _).mp g.2.1
    rcases ha with ha|⟨ad,rfl⟩ <;> rcases hb with hb|⟨ad,rfl⟩ <;> rcases hc with hc|⟨ad,rfl⟩
    · exact (R.oldAfter ha hc).mpr (oldTrans _ _ _ ((R.oldAfter ha hb).mp h) ((R.oldAfter hb hc).mp g))
    · have k:=(R.freshRight hb).mp g
      exact (R.freshRight ha).mpr ⟨k.1,fun cut=>k.2 (cutUp _ _ cut ((R.oldAfter ha hb).mp h))⟩
    · have l:=(R.freshRight ha).mp h
      have k:=(R.freshLeft hc).mp g
      rcases oldTotal _ _ ha hc with lt|eq|lt
      · exact (R.oldAfter ha hc).mpr lt
      · exact (l.2 (eq.symm ▸ k.2)).elim
      · exact (l.2 (cutUp _ _ k.2 lt)).elim
    · exact (R.beforeIrrefl _ _ g).elim
    · have l:=(R.freshLeft hb).mp h
      exact (R.freshLeft hc).mpr ⟨l.1,cutUp _ _ l.2 ((R.oldAfter hb hc).mp g)⟩
    · exact (((R.freshRight hb).mp g).2 ((R.freshLeft hb).mp h).2).elim
    · exact (R.beforeIrrefl _ _ h).elim
    · exact (R.beforeIrrefl _ _ h).elim
  · intro a b ha hb
    rcases (R.liveIff _ _).mp ha with ha|⟨ad,rfl⟩ <;>
      rcases (R.liveIff _ _).mp hb with hb|⟨ad,rfl⟩
    · rcases oldTotal _ _ ha hb with h|e|h
      · exact .inl ((R.oldAfter ha hb).mpr h)
      · exact .inr (.inl e)
      · exact .inr (.inr ((R.oldAfter hb ha).mpr h))
    · by_cases h:E.Cut R.G b a
      · exact .inr (.inr ((R.freshLeft ha).mpr ⟨ad,h⟩))
      · exact .inl ((R.freshRight ha).mpr ⟨ad,h⟩)
    · by_cases h:E.Cut R.G a b
      · exact .inl ((R.freshLeft hb).mpr ⟨ad,h⟩)
      · exact .inr (.inr ((R.freshRight hb).mpr ⟨ad,h⟩))
    · exact .inr (.inl rfl)

theorem stableLive : ∀ n i a,i ≤ n→R.live i a→R.live n a := by
  apply strongInduction (P:=fun n=>∀ i a,i ≤ n→R.live i a→R.live n a)
  · apply allQ;apply allQ
    let n:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let a:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (seenLe i n) (Form.arr (R.liveSeen h i a) (R.liveSeen h n a))
  · intro n ih i a le h
    rcases Numerics.trichotomy i n with lt|e|gt
    · have nz : n≠0 := fun e=>no_lt_zero _ (e ▸ lt)
      have ep : S (prev n)=n := by
        rw [←succExact]
        exact Aperture.PRA.pos (fun h=>nz (h.trans (zeroExact B)))
      have ip : i ≤ prev n := le_of_lt_s (ep.symm ▸ lt)
      exact (R.liveIff _ _).mpr (.inl ⟨nz,ih (prev n) (prevLT n nz) i a ip h⟩)
    · exact e ▸ h
    · exact (Numerics.not_lt le gt).elim

theorem stableBefore : ∀ n i a b,i ≤ n→R.live i a→R.live i b→(R.before i a b↔R.before n a b) := by
  apply strongInduction (P:=fun n=>∀ i a b,i ≤ n→R.live i a→R.live i b→(R.before i a b↔R.before n a b))
  · apply allQ;apply allQ;apply allQ
    let n:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat)
    let a:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
    let b:=Term.here B (ext .nat (ext .nat (ext .nat base)))
    let h := (((root.next .nat).next .nat).next .nat).next .nat
    let l:=R.beforeSeen h i a b
    let rr:=R.beforeSeen h n a b
    exact Form.arr (seenLe i n) (Form.arr (R.liveSeen h i a) (Form.arr (R.liveSeen h i b)
      ((Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)))
  · intro n ih i a b le ha hb
    rcases Numerics.trichotomy i n with lt|e|gt
    · have nz : n≠0 := fun e=>no_lt_zero _ (e ▸ lt)
      have ep : S (prev n)=n := by rw [←succExact];exact Aperture.PRA.pos (fun h=>nz (h.trans (zeroExact B)))
      have ip : i ≤ prev n := le_of_lt_s (ep.symm ▸ lt)
      have oa : Old R.G n a := ⟨nz,R.stableLive (prev n) i a ip ha⟩
      have ob : Old R.G n b := ⟨nz,R.stableLive (prev n) i b ip hb⟩
      exact (ih (prev n) (prevLT n nz) i a b ip ha hb).trans ((R.priorExact nz).symm.trans (R.oldAfter oa ob).symm)
    · subst i;exact Iff.rfl
    · exact (Numerics.not_lt le gt).elim

theorem supportBelow : ∀ n t,R.live n t→∀ s,E.support s t→R.before n s t := by
  apply strongInduction (P:=fun n=>∀ t,R.live n t→∀ s,E.support s t→R.before n s t)
  · apply allQ
    let n:=(Term.here B base).old (s:=.nat)
    let t:=Term.here B (ext .nat base)
    let h := (root.next .nat).next .nat
    apply Form.arr (R.liveSeen h n t)
    apply allQ
    let s:=Term.here B (ext .nat (ext .nat base))
    exact Form.arr (E.supportVisible (h.next .nat) s t.old) (R.beforeSeen (h.next .nat) n.old s t.old)
  · intro n ih t ht s hs
    rcases (R.liveIff _ _).mp ht with ho|⟨ad,e⟩
    · have p := ih (prev n) (prevLT n ho.1) t ho.2 s hs
      exact (R.oldAfter ⟨ho.1,p.1⟩ ho).mpr ((R.priorExact ho.1).mpr p)
    · subst t
      have ho := ad.2 s hs
      apply (R.freshRight ho).mpr
      refine ⟨ad,?_⟩
      rintro ⟨c,hc,eq|lt⟩
      · have h:=hc.2.2 s hs
        exact h.2.2.1 eq.symm
      · have h:=hc.2.2 s hs
        have tr:=(R.linearAll (prev n)).1 _ _ _ ((R.priorExact ho.1).mp h) ((R.priorExact ho.1).mp lt)
        exact R.beforeIrrefl _ _ tr

def carrier (t : Q B) := ∃ n,R.live n t
def less (a b : Q B) := ∃ n,R.before n a b

theorem carrierVis : UnaryVisible B R.carrier := by
  intro Y e t h tt
  apply someQ
  exact R.liveSeen (h.next .nat) (Term.here B e) tt.old
theorem lessVis : BinaryVisible B R.less := by
  intro Y e a b h aat bt
  apply someQ
  exact R.beforeSeen (h.next .nat) (Term.here B e) aat.old bt.old

theorem commonStage (i j : Q B) : ∃ n,i ≤ n∧j ≤ n := by
  rcases Numerics.trichotomy i j with h|rfl|h
  · exact ⟨j,lt_le h,Numerics.le_refl _⟩
  · exact ⟨i,Numerics.le_refl _,Numerics.le_refl _⟩
  · exact ⟨i,Numerics.le_refl _,lt_le h⟩
theorem lessTrans {a b c : Q B} (h : R.less a b) (g : R.less b c) : R.less a c := by
  obtain ⟨i,hi⟩:=h
  obtain ⟨j,hj⟩:=g
  obtain ⟨n,ni,nj⟩:=commonStage i j
  exact ⟨n,(R.linearAll n).1 _ _ _
    ((R.stableBefore n i a b ni hi.1 hi.2.1).mp hi)
    ((R.stableBefore n j b c nj hj.1 hj.2.1).mp hj)⟩
theorem lessIrrefl (a : Q B) : ¬R.less a a := fun ⟨n,h⟩=>R.beforeIrrefl n a h
theorem lessTotal {a b : Q B} (ha : R.carrier a) (hb : R.carrier b) :
    R.less a b∨a=b∨R.less b a := by
  obtain ⟨i,hi⟩:=ha
  obtain ⟨j,hj⟩:=hb
  obtain ⟨n,ni,nj⟩:=commonStage i j
  rcases (R.linearAll n).2 _ _ (R.stableLive n i a ni hi) (R.stableLive n j b nj hj) with h|h|h
  · exact .inl ⟨n,h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨n,h⟩)

theorem fullSupportBelow {a b : Q B} (hb : R.carrier b) (hs : E.support a b) :
    R.carrier a∧R.less a b := by
  obtain ⟨n,h⟩:=hb
  have t:=R.supportBelow n b h a hs
  exact ⟨⟨n,t.1⟩,⟨n,t⟩⟩

theorem born : ∀ n a,R.live n a→R.live a a := by
  apply strongInduction (P:=fun n=>∀ a,R.live n a→R.live a a)
  · apply allQ
    let n:=(Term.here B base).old (s:=.nat)
    let a:=Term.here B (ext .nat base)
    let h := (root.next .nat).next .nat
    exact Form.arr (R.liveSeen h n a) (R.liveSeen h a a)
  · intro n ih a h
    rcases (R.liveIff _ _).mp h with h|⟨_,e⟩
    · exact ih (prev n) (prevLT n h.1) a h.2
    · exact e.symm ▸ h

theorem bornAdmitted {a : Q B} (h : R.carrier a) : E.admit R.G a := by
  obtain ⟨n,h⟩:=h
  rcases (R.liveIff _ _).mp (R.born n a h) with h|⟨h,_⟩
  · exact (R.oldFresh _ h).elim
  · exact h
theorem supportSmaller {a b : Q B} (h : R.carrier b) (hs : E.support a b) : a < b :=
  R.oldBound ((R.bornAdmitted h).2 _ hs)
theorem stageExact {n a b : Q B} (ha : R.live n a) (hb : R.live n b) : R.less a b↔R.before n a b := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,kn,ki⟩:=commonStage n i
    exact (R.stableBefore k n a b kn ha hb).mpr ((R.stableBefore k i a b ki hi.1 hi.2.1).mp hi)
  · exact fun h=>⟨n,h⟩

structure ArgLaws (arg : Q B→Q B→Prop) : Prop where
  visible : BinaryVisible B arg
  trans : ∀ a b c,arg a b → arg b c → arg a c
  irrefl : ∀ a,¬ arg a a
  total : ∀ a b,R.carrier a→R.carrier b → arg a b∨a=b∨arg b a
  stage : ∀ n a b,R.live n a→R.live n b→(E.arg R.G n a b↔arg a b)

def Law (arg : Q B→Q B→Prop) (n a b : Q B) :=
  (arg a b∧∀ s,E.support s a→R.before n s b)∨∃ s,E.support s b∧(a=s∨R.before n a s)

variable {arg : Q B→Q B→Prop} (A : R.ArgLaws arg)

include A in
theorem lawSeen {Y : Type} {e : Y→Assign.Map} {n a b : Y→Q B}
    (h : Rich e) (nt : Term e n) (aat : Term e a) (bt : Term e b) :
    Form B.table e (fun y=>R.Law arg (n y) (a y) (b y)) := by
  apply Form.disj
  · apply Form.conj (A.visible h aat bt)
    apply allQ
    let s:=Term.here B e
    let hr:=h.next .nat
    exact Form.arr (E.supportVisible hr s aat.old) (R.beforeSeen hr nt.old s bt.old)
  · apply someQ
    let s:=Term.here B e
    let hr:=h.next .nat
    exact Form.conj (E.supportVisible hr s bt.old)
      (Form.disj (same aat.old s) (R.beforeSeen hr nt.old aat.old s))

include A in
theorem lawAll : ∀ n a b,R.live n a→R.live n b→(R.before n a b↔R.Law arg n a b) := by
  apply strongInduction (P:=fun n=>∀ a b,R.live n a→R.live n b→(R.before n a b↔R.Law arg n a b))
  · apply allQ;apply allQ
    let n:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let a:=(Term.here B (ext .nat base)).old (s:=.nat)
    let b:=Term.here B (ext .nat (ext .nat base))
    let h := ((root.next .nat).next .nat).next .nat
    let l:=R.beforeSeen h n a b
    let rr:=R.lawSeen A h n a b
    exact Form.arr (R.liveSeen h n a) (Form.arr (R.liveSeen h n b)
      ((Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩))
  · intro n ih a b ha hb
    have oldLive (t : Q B) (h : Old R.G n t) : R.live n t := (R.liveIff _ _).mpr (.inl h)
    have suppOld (s t : Q B) (ht : Old R.G n t) (hs : E.support s t) : Old R.G n s :=
      ⟨ht.1,(R.supportBelow (prev n) t ht.2 s hs).1⟩
    have oldLaw (a b : Q B) (ha : Old R.G n a) (hb : Old R.G n b) :
      (oldBefore R.G n a b↔(arg a b∧∀ s,E.support s a → oldBefore R.G n s b)∨
        ∃ s,E.support s b∧(a=s∨oldBefore R.G n a s)) := by
      have h:=(ih (prev n) (prevLT n ha.1) a b ha.2 hb.2)
      rw [R.priorExact ha.1,h]
      simp only [Law,←R.priorExact ha.1]
    by_cases ad:E.admit R.G n
    · let F : CollapsingOrdinals.Insertion.Frame (Q B) := {
        old:=Old R.G n, fresh:=n, freshNew:=R.oldFresh n,
        before:=oldBefore R.G n, argBefore:=arg, support:=E.support,
        trans:=by
          intro a b c h g
          exact (R.priorExact h.1.1).mpr ((R.linearAll (prev n)).1 _ _ _ ((R.priorExact h.1.1).mp h) ((R.priorExact h.1.1).mp g)),
        irrefl:=fun a h=>h.2.2.1 rfl,
        total:=by
          intro a b ha hb
          have h:=(R.linearAll (prev n)).2 a b ha.2 hb.2
          simpa only [←R.priorExact ha.1] using h,
        argTrans:=A.trans,argIrrefl:=A.irrefl,
        argTotal:=by
          intro a b ha hb
          exact A.total _ _ ⟨n,(R.liveIff _ _).mpr (ha.elim Or.inl (fun e=>Or.inr ⟨ad,e⟩))⟩
            ⟨n,(R.liveIff _ _).mpr (hb.elim Or.inl (fun e=>Or.inr ⟨ad,e⟩))⟩,
        supportOld:=by
          intro s t ht hs
          rcases ht with h|e
          · exact suppOld _ _ h hs
          · exact ad.2 _ (e ▸ hs),
        supportBefore:=fun s t ht hs=>(R.priorExact ht.1).mpr (R.supportBelow _ _ ht.2 _ hs),
        oldLaw:=oldLaw }
      have upper (t : Q B) : F.Upper t↔E.Upper R.G n t := by
        unfold CollapsingOrdinals.Insertion.Frame.Upper Evaluator.Upper
        constructor
        · rintro ⟨h,arg,supp⟩
          exact ⟨h,(A.stage n n t ((R.liveIff _ _).mpr (.inr ⟨ad,rfl⟩)) (oldLive _ h)).mpr arg,supp⟩
        · rintro ⟨h,arg,supp⟩
          exact ⟨h,(A.stage n n t ((R.liveIff _ _).mpr (.inr ⟨ad,rfl⟩)) (oldLive _ h)).mp arg,supp⟩
      have cut (t : Q B) : F.Cut t↔E.Cut R.G n t := by
        unfold CollapsingOrdinals.Insertion.Frame.Cut Evaluator.Cut
        simp only [upper,F]
      have lv (t : Q B) : F.live t↔R.live n t := by
        unfold CollapsingOrdinals.Insertion.Frame.live
        rw [R.liveIff]
        simp [F,ad]
      have cmp (s t : Q B) : F.newBefore s t↔R.before n s t := by
        by_cases hs:R.live n s
        · by_cases ht:R.live n t
          · rcases (R.liveIff _ _).mp hs with hs|⟨_,e⟩ <;>
              rcases (R.liveIff _ _).mp ht with ht|⟨_,f⟩
            · exact (F.oldExact hs ht).trans (R.oldAfter hs ht).symm
            · subst t
              exact (F.freshRight hs).trans ((not_congr (cut s)).trans (by simp [R.freshRight hs,ad]))
            · subst s
              exact (F.freshLeft ht).trans ((cut t).trans (by simp [R.freshLeft ht,ad]))
            · subst s;subst t
              exact ⟨fun h=>(F.newIrrefl _ h).elim,fun h=>(R.beforeIrrefl _ _ h).elim⟩
          · exact ⟨fun h=>(ht ((lv t).mp (F.liveOf h).2)).elim,fun h=>(ht h.2.1).elim⟩
        · exact ⟨fun h=>(hs ((lv s).mp (F.liveOf h).1)).elim,fun h=>(hs h.1).elim⟩
      have h:=F.newLaw ((lv a).mpr ha) ((lv b).mpr hb)
      unfold CollapsingOrdinals.Insertion.Frame.Law at h
      simpa only [cmp,F,Law] using h
    · have ha' : Old R.G n a := ((R.liveIff _ _).mp ha).resolve_right (fun h=>ad h.1)
      have hb' : Old R.G n b := ((R.liveIff _ _).mp hb).resolve_right (fun h=>ad h.1)
      rw [R.oldAfter ha' hb',oldLaw _ _ ha' hb']
      constructor
      · rintro (⟨h,g⟩|⟨s,hs,e|lt⟩)
        · exact .inl ⟨h,fun s hs=>(R.oldAfter (suppOld _ _ ha' hs) hb').mpr (g s hs)⟩
        · exact .inr ⟨s,hs,.inl e⟩
        · exact .inr ⟨s,hs,.inr ((R.oldAfter ha' (suppOld _ _ hb' hs)).mpr lt)⟩
      · rintro (⟨h,g⟩|⟨s,hs,e|lt⟩)
        · exact .inl ⟨h,fun s hs=>(R.oldAfter (suppOld _ _ ha' hs) hb').mp (g s hs)⟩
        · exact .inr ⟨s,hs,.inl e⟩
        · exact .inr ⟨s,hs,.inr ((R.oldAfter ha' (suppOld _ _ hb' hs)).mp lt)⟩

include A in
theorem fullLaw {a b : Q B} (ha : R.carrier a) (hb : R.carrier b) :
    R.less a b↔(arg a b∧∀ s,E.support s a→R.less s b)∨
      ∃ s,E.support s b∧(a=s∨R.less a s) := by
  obtain ⟨i,hi⟩:=ha
  obtain ⟨j,hj⟩:=hb
  obtain ⟨n,ni,nj⟩:=commonStage i j
  have ha:=R.stableLive n i a ni hi
  have hb:=R.stableLive n j b nj hj
  rw [R.stageExact ha hb,R.lawAll A _ _ _ ha hb]
  constructor
  · rintro (⟨h,g⟩|⟨s,hs,e|lt⟩)
    · exact .inl ⟨h,fun s hs=>⟨n,g s hs⟩⟩
    · exact .inr ⟨s,hs,.inl e⟩
    · exact .inr ⟨s,hs,.inr ⟨n,lt⟩⟩
  · rintro (⟨h,g⟩|⟨s,hs,e|lt⟩)
    · exact .inl ⟨h,fun s hs=>(R.stageExact (R.supportBelow n a ha s hs).1 hb).mp (g s hs)⟩
    · exact .inr ⟨s,hs,.inl e⟩
    · exact .inr ⟨s,hs,.inr ((R.stageExact ha (R.supportBelow n b hb s hs).1).mp lt)⟩

include A in
theorem wellFounded
    (preserve : ∀ P : Q B→Prop,UnaryVisible B P→
      NoBad B (FiniteOrderAnalysis.HenkinCollapseWellFounded.Restrict P R.less)→
      NoBad B (FiniteOrderAnalysis.HenkinCollapseWellFounded.Restrict
        (fun t=>R.carrier t ∧ FiniteOrderAnalysis.HenkinCollapseWellFounded.Supports E.support P t) arg)) :
    NoBad B (FiniteOrderAnalysis.HenkinCollapseWellFounded.Restrict R.carrier R.less) := by
  let F : FiniteOrderAnalysis.HenkinCollapseWellFounded.OrdinaryFrame B := {
    legal:=R.carrier,legalVisible:=R.carrierVis,before:=R.less,beforeVisible:=R.lessVis,
    argBefore:=arg,argVisible:=A.visible,
    support:=fun s t=>R.carrier t∧E.support s t,
    supportVisible:=fun h s t=>Form.conj (R.carrierVis h t) (E.supportVisible h s t),
    subWF:=NoBad.mono (natNoBad B) (fun _ _ h=>R.supportSmaller h.1 h.2),
    trans:=fun _ _ _=>R.lessTrans,
    sublegal:=fun _ _ ht h=>(R.fullSupportBelow ht h.2).1,
    subbefore:=fun _ _ ht h=>(R.fullSupportBelow ht h.2).2,
    compareCases:=by
      intro s t hs ht lt
      rcases (R.fullLaw A hs ht).mp lt with ⟨arg,_⟩|⟨p,hp,h⟩
      · exact .inl arg
      · exact .inr ⟨p,⟨ht,hp⟩,h⟩,
    preserve:=by
      intro P pv wf
      apply NoBad.mono (preserve P pv wf)
      intro a b h
      exact ⟨⟨h.1.1,fun s hs=>h.1.2 s ⟨h.1.1,hs⟩⟩,
        ⟨h.2.1.1,fun s hs=>h.2.1.2 s ⟨h.2.1.1,hs⟩⟩,h.2.2⟩ }
  exact F.wellFounded

#print axioms wellFounded
#print axioms fullLaw
#print axioms stableBefore
#print axioms fullSupportBelow
#print axioms linearAll
#print axioms existsBank
#print axioms liveBound
#print axioms freshLeft
end Bank
end Evaluator
end
end FiniteOrderAnalysis.HenkinCollapseInsertion

