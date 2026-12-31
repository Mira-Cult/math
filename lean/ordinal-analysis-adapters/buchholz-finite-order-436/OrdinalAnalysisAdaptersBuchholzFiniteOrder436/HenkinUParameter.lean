import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeSupport
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinCollapseWellFounded
noncomputable section
variable {B : Base}

abbrev BaseRel (H : Nat) := VGraph B H

def CompareSpec (H C : Nat) := ∀ a b,VGraph B C a b↔rule (BaseRel H) C a b

theorem rawRuleSeen {Y : Type} {e : Y→Assign.Map} {H C : Y→Nat} {a b : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) (aat : Term e a) (bt : Term e b) :
    Form B.table e (fun y=>rule (BaseRel (H y)) (C y) (a y) (b y)) := by
  let z := Term.fixed h (0 : Q B)
  let i := tagVisible h aat
  let j := tagVisible h bt
  let u := argVisible h aat
  let w := argVisible h bt
  let p := tailVisible h aat
  let q := tailVisible h bt
  exact Form.conj (same bt z).neg (Form.disj (same aat z)
    (Form.conj (same aat z).neg (Form.disj (seenLt i j) (Form.conj (same i j)
      (Form.disj (Form.conj (same i z) (graphSeen base u w))
        (Form.disj (Form.conj (same i z).neg (Form.conj (same u w).neg (graphSeen c u w)))
          (Form.conj (same u w) (graphSeen c p q))))))))

theorem compareSpecSeen {Y : Type} {e : Y→Assign.Map} {H C : Y→Nat}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) :
    Form B.table e (fun y=>CompareSpec (B:=B) (H y) (C y)) := by
  apply allQ;apply allQ
  let a:=(Term.here B e).old (s:=.nat)
  let b:=Term.here B (ext .nat e)
  let hr:=(h.next .nat).next .nat
  let p:=graphSeen c.old.old a b
  let q:=rawRuleSeen hr base.old.old c.old.old a b
  exact (Form.conj (Form.arr p q) (Form.arr q p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem compareExists (H : Nat) : ∃ C,CompareSpec (B:=B) H C := by
  obtain ⟨C⟩:=existsCompare (r:=BaseRel (B:=B) H) (fun h a b=>graphSeen (h .real H) a b)
  exact ⟨C.G,C.spec⟩
def compareFrom {H C : Nat} (h : CompareSpec (B:=B) H C) : RelativeCompare B (BaseRel H) := ⟨C,h⟩
theorem compareUnique {H C D : Nat} (hc : CompareSpec (B:=B) H C) (hd : CompareSpec (B:=B) H D) :
    ∀ a b,VGraph B C a b↔VGraph B D a b := by
  intro a b
  exact prefixAgreement (ruleLocal (BaseRel H)) (n:=S a) (m:=S a)
    (fun i _ x=>hc i x) (fun i _ x=>hd i x) a (Numerics.le_refl _) (Numerics.le_refl _) b

def rawHead (H C : Nat) (i a t : Q B) := t=0∨
  (tag t < i∨(tag t=i∧((tag t=0∧VGraph B H (arg t) a)∨
    (tag t≠0∧arg t≠a∧VGraph B C (arg t) a))))∨(tag t=i∧arg t=a)

theorem rawHeadSeen {Y : Type} {e : Y→Assign.Map} {H C : Y→Nat} {i a t : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) (it : Term e i) (aat : Term e a) (tt : Term e t) :
    Form B.table e (fun y=>rawHead (H y) (C y) (i y) (a y) (t y)) := by
  let z:=Term.fixed h (0 : Q B)
  let j:=tagVisible h tt
  let b:=argVisible h tt
  exact Form.disj (same tt z) (Form.disj
    (Form.disj (seenLt j it) (Form.conj (same j it) (Form.disj
      (Form.conj (same j z) (graphSeen base b aat))
      (Form.conj (same j z).neg (Form.conj (same b aat).neg (graphSeen c b aat))))))
    (Form.conj (same j it) (same b aat)))

variable (T : ExposureTables B)
def rawLegalRule (H C L : Nat) (w _ : Q B) :=
  w=0∨(w≠0∧VGraph B L (tail w) 0∧rawHead H C (tag w) (arg w) (tail w)∧
    (tag w=0∨(tag w≠0∧VGraph B L (arg w) 0∧
      ∀ q,T.gen (tag w) (arg w) q→VGraph B C q (arg w))))

def LegalSpec (H C L : Nat) := ∀ w k,VGraph B L w k↔rawLegalRule T H C L w k

theorem rawLegalSeen {Y : Type} {e : Y→Assign.Map} {H C L : Y→Nat} {w k : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) (l : Atom e .real L) (wt : Term e w) (_ : Term e k) :
    Form B.table e (fun y=>rawLegalRule T (H y) (C y) (L y) (w y) (k y)) := by
  let z:=Term.fixed h (0 : Q B)
  let it:=tagVisible h wt
  let aat:=argVisible h wt
  let tt:=tailVisible h wt
  apply Form.disj (same wt z)
  apply Form.conj (same wt z).neg
  apply Form.conj (graphSeen l tt z)
  apply Form.conj (rawHeadSeen h base c it aat tt)
  apply Form.disj (same it z)
  apply Form.conj (same it z).neg
  apply Form.conj (graphSeen l aat z)
  apply allQ
  let q:=Term.here B e
  exact Form.arr (T.genSeen (h.next .nat) it.old aat.old q)
    (graphSeen c.old q aat.old)

theorem legalSpecSeen {Y : Type} {e : Y→Assign.Map} {H C L : Y→Nat}
    (h : Rich e) (base : Atom e .real H) (c : Atom e .real C) (l : Atom e .real L) :
    Form B.table e (fun y=>LegalSpec T (H y) (C y) (L y)) := by
  apply allQ;apply allQ
  let w:=(Term.here B e).old (s:=.nat)
  let k:=Term.here B (ext .nat e)
  let hr:=(h.next .nat).next .nat
  let p:=graphSeen l.old.old w k
  let q:=rawLegalSeen T hr base.old.old c.old.old l.old.old w k
  exact (Form.conj (Form.arr p q) (Form.arr q p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

def legalFrom {H C L : Nat} (hc : CompareSpec (B:=B) H C) (hl : LegalSpec T H C L) :
    LegalTable (compareFrom hc) T.genTable := ⟨L,hl⟩
theorem legalExists {H C : Nat} (hc : CompareSpec (B:=B) H C) : ∃ L,LegalSpec T H C L := by
  obtain ⟨L⟩:=existsLegal (compareFrom hc) (fun h a b=>graphSeen (h .real H) a b) T.genTable
  exact ⟨L.G,L.spec⟩

variable (K : (boundSpec B).Scan)
def rawValid (L : Nat) (t : Q B) := left t≠0∧(right t=0∨
    (right t≠0∧VGraph B L (previous (right t)) 0∧bounded K (left t) (previous (right t))))
def rawBefore (C : Nat) (t u : Q B) := left t < left u∨(left t=left u∧right t≠0∧
    (right u=0∨(right u≠0∧VGraph B C (previous (right t)) (previous (right u)))))

theorem rawValidSeen {Y : Type} {e : Y→Assign.Map} {L : Y→Nat} {t : Y→Q B}
    (h : Rich e) (l : Atom e .real L) (tt : Term e t) :
    Form B.table e (fun y=>rawValid K (L y) (t y)) := by
  let i:=leftVisible h tt
  let x:=rightVisible h tt
  let w:=previousVisible h x
  let z:=Term.fixed h (0 : Q B)
  exact Form.conj (same i z).neg (Form.disj (same x z) (Form.conj (same x z).neg
    (Form.conj (graphSeen l w z) (boundedSeen K h i w))))

theorem rawBeforeSeen {Y : Type} {e : Y→Assign.Map} {C : Y→Nat} {t u : Y→Q B}
    (h : Rich e) (c : Atom e .real C) (tt : Term e t) (ut : Term e u) :
    Form B.table e (fun y=>rawBefore (C y) (t y) (u y)) := by
  let i:=leftVisible h tt
  let j:=leftVisible h ut
  let x:=rightVisible h tt
  let y:=rightVisible h ut
  let z:=Term.fixed h (0 : Q B)
  exact Form.disj (seenLt i j) (Form.conj (same i j) (Form.conj (same x z).neg
    (Form.disj (same y z) (Form.conj (same y z).neg (graphSeen c (previousVisible h x) (previousVisible h y))))))

def UValid (H : Nat) (t : Q B) := ∃ C L,CompareSpec (B:=B) H C∧LegalSpec T H C L∧rawValid K L t
def UBefore (H : Nat) (t u : Q B) := ∃ C,CompareSpec (B:=B) H C∧rawBefore C t u

theorem uValidSeen {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {t : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (tt : Term e t) :
    Form B.table e (fun y=>UValid T K (H y) (t y)) := by
  apply Form.some (s:=.real) (F:=fun C y=>∃ L,CompareSpec (B:=B) (H y) C∧LegalSpec T (H y) C L∧rawValid K L (t y)) B.enough
  apply Form.some (s:=.real) (a:=ext .real e) (F:=fun L y=>CompareSpec (B:=B) (H y.2) y.1∧LegalSpec T (H y.2) y.1 L∧rawValid K L (t y.2)) B.enough
  let c := (Atom.fresh .real e).old (s:=.real)
  let l := Atom.fresh .real (ext .real e)
  let hr := (h.next .real).next .real
  exact Form.conj (compareSpecSeen hr base.old.old c)
    (Form.conj (legalSpecSeen T hr base.old.old c l) (rawValidSeen K hr l tt.old.old))

theorem uBeforeSeen {Y : Type} {e : Y→Assign.Map} {H : Y→Nat} {t u : Y→Q B}
    (h : Rich e) (base : Atom e .real H) (tt : Term e t) (ut : Term e u) :
    Form B.table e (fun y=>UBefore (H y) (t y) (u y)) := by
  apply Form.some (s:=.real) (F:=fun C y=>CompareSpec (B:=B) (H y) C∧rawBefore C (t y) (u y)) B.enough
  let c:=Atom.fresh .real e
  exact Form.conj (compareSpecSeen (h.next .real) base.old c)
    (rawBeforeSeen (h.next .real) c tt.old ut.old)

variable (E : (extSpec B).Scan)
open ExtSupport

theorem uValidCongr {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ x y,P x → P y →(BaseRel (B:=B) H x y↔BaseRel H' x y))
    (t : Q B) (h : labelSupported E P t) : UValid T K H t↔UValid T K H' t := by
  constructor
  · rintro ⟨C,L,hc,hl,ht⟩
    obtain ⟨D,hd⟩ := compareExists (B:=B) H'
    obtain ⟨M,hm⟩ := legalExists T hd
    exact ⟨D,M,hd,hm,(labelLegalAgree E pv (compareFrom hc) (compareFrom hd) eq T
      (legalFrom T hc hl) (legalFrom T hd hm) K t h).mp ht⟩
  · rintro ⟨C,L,hc,hl,ht⟩
    obtain ⟨D,hd⟩ := compareExists (B:=B) H
    obtain ⟨M,hm⟩ := legalExists T hd
    exact ⟨D,M,hd,hm,(labelLegalAgree E pv (compareFrom hd) (compareFrom hc) eq T
      (legalFrom T hd hm) (legalFrom T hc hl) K t h).mpr ht⟩

theorem uBeforeCongr {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ x y,P x → P y →(BaseRel (B:=B) H x y↔BaseRel H' x y))
    {t u : Q B} (ht : labelSupported E P t) (hu : labelSupported E P u) :
    UBefore H t u↔UBefore H' t u := by
  constructor
  · rintro ⟨C,hc,h⟩
    obtain ⟨D,hd⟩ := compareExists (B:=B) H'
    exact ⟨D,hd,(labelCmpAgree E pv (compareFrom hc) (compareFrom hd) eq t u ht hu).mp h⟩
  · rintro ⟨C,hc,h⟩
    obtain ⟨D,hd⟩ := compareExists (B:=B) H
    exact ⟨D,hd,(labelCmpAgree E pv (compareFrom hd) (compareFrom hc) eq t u ht hu).mpr h⟩

theorem universalSupport (t : Q B) : labelSupported E (fun _=>True) t :=
  .inr fun _ _=>trivial

include E in
theorem uValidExact {H C L : Nat} (hc : CompareSpec (B:=B) H C) (hl : LegalSpec T H C L) (t : Q B) :
    UValid T K H t↔rawValid K L t := by
  constructor
  · rintro ⟨D,M,hd,hm,hv⟩
    exact (labelLegalAgree E (trueVisible B) (compareFrom hd) (compareFrom hc) (fun _ _ _ _=>Iff.rfl)
      T (legalFrom T hd hm) (legalFrom T hc hl) K t (universalSupport E t)).mp hv
  · exact fun h=>⟨C,L,hc,hl,h⟩

include E in
theorem uBeforeExact {H C : Nat} (hc : CompareSpec (B:=B) H C) (t u : Q B) :
    UBefore H t u↔rawBefore C t u := by
  constructor
  · rintro ⟨D,hd,h⟩
    exact (labelCmpAgree E (trueVisible B) (compareFrom hd) (compareFrom hc) (fun _ _ _ _=>Iff.rfl)
      t u (universalSupport E t) (universalSupport E u)).mp h
  · exact fun h=>⟨C,hc,h⟩

theorem prevNonzeroInjective {a b : Q B} (ha : a≠0) (hb : b≠0) (h : previous a=previous b) : a=b := by
  have ea : Aperture.PRA.S (previous a)=a := Aperture.PRA.pos (fun h=>ha (h.trans (zeroExact B)))
  have eb : Aperture.PRA.S (previous b)=b := Aperture.PRA.pos (fun h=>hb (h.trans (zeroExact B)))
  exact ea.symm.trans ((congrArg Aperture.PRA.S h).trans eb)

theorem labelTrans {r : Q B→Q B→Prop} (C : RelativeCompare B r) (lin : RelativeCompare.LinearBase r) :
    ∀ a b c,labelBefore C a b → labelBefore C b c → labelBefore C a c := by
  intro a b c h g
  rcases h with h|⟨he,an,bz|⟨bn,h⟩⟩
  · rcases g with g|⟨e,_,_⟩
    · exact .inl (Numerics.lt_trans h g)
    · exact .inl (e ▸ h)
  · rcases g with g|⟨_,bn,_⟩
    · exact .inl (he.symm ▸ g)
    · exact (bn bz).elim
  · rcases g with g|⟨e,_,cz|⟨cn,g⟩⟩
    · exact .inl (he.symm ▸ g)
    · exact .inr ⟨he.trans e,an,.inl cz⟩
    · exact .inr ⟨he.trans e,an,.inr ⟨cn,C.trans lin _ _ _ h g⟩⟩

theorem labelIrrefl {r : Q B→Q B→Prop} (C : RelativeCompare B r) (lin : RelativeCompare.LinearBase r) (a : Q B) :
    ¬ labelBefore C a a := by
  rintro (h|⟨_,an,z|⟨_,lt⟩⟩)
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact an z
  · exact C.irrefl lin _ lt

theorem labelTotal {r : Q B→Q B→Prop} (C : RelativeCompare B r) (lin : RelativeCompare.LinearBase r) (a b : Q B) :
    labelBefore C a b∨a=b∨labelBefore C b a := by
  rcases Numerics.trichotomy (left a) (left b) with h|e|h
  · exact .inl (.inl h)
  · by_cases za:right a=0 <;> by_cases zb:right b=0
    · exact .inr (.inl (by rw [←joinEta a,←joinEta b,e,za,zb]))
    · exact .inr (.inr (.inr ⟨e.symm,zb,.inl za⟩))
    · exact .inl (.inr ⟨e,za,.inl zb⟩)
    · rcases C.total lin (previous (right a)) (previous (right b)) with h|h|h
      · exact .inl (.inr ⟨e,za,.inr ⟨zb,h⟩⟩)
      · have eq := prevNonzeroInjective za zb h
        exact .inr (.inl (by rw [←joinEta a,←joinEta b,e,eq]))
      · exact .inr (.inr (.inr ⟨e.symm,zb,.inr ⟨za,h⟩⟩))
  · exact .inr (.inr (.inl h))

include E in
theorem uBeforeLinear {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    RelativeCompare.LinearBase (UBefore (B:=B) H) := by
  obtain ⟨C,hc⟩:=compareExists (B:=B) H
  let D:=compareFrom hc
  refine ⟨?_,?_,?_⟩
  · intro a b c h g
    exact (uBeforeExact E hc a c).mpr (labelTrans D lin a b c
      ((uBeforeExact E hc a b).mp h) ((uBeforeExact E hc b c).mp g))
  · intro a h
    exact labelIrrefl D lin a ((uBeforeExact E hc a a).mp h)
  · intro a b
    rcases labelTotal D lin a b with h|h|h
    · exact .inl ((uBeforeExact E hc a b).mpr h)
    · exact .inr (.inl h)
    · exact .inr (.inr ((uBeforeExact E hc b a).mpr h))

theorem uPreserveRestricted {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    {P : Q B→Prop} (pv : UnaryVisible B P) (wf : NoBad B (Restrict P (BaseRel (B:=B) H))) :
    NoBad B (Restrict (fun t=>UValid T K H t∧labelSupported E P t) (UBefore H)) := by
  obtain ⟨C,hc⟩:=compareExists (B:=B) H
  obtain ⟨L,hl⟩:=legalExists T hc
  let U : UModel B (BaseRel H) := ⟨compareFrom hc,T,legalFrom T hc hl,K⟩
  exact NoBad.mono (U.preservesRestricted E pv (fun h a b=>graphSeen (h .real H) a b) lin wf)
    (fun a b h=>⟨⟨(uValidExact T K E hc hl a).mp h.1.1,h.1.2⟩,
      ⟨(uValidExact T K E hc hl b).mp h.2.1.1,h.2.1.2⟩,(uBeforeExact E hc a b).mp h.2.2⟩)

#print axioms uPreserveRestricted
#print axioms uBeforeLinear
#print axioms uValidSeen
#print axioms uBeforeSeen
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

