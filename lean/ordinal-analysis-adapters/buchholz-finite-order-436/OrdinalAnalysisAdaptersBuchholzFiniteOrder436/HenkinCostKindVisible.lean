import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostKinds
set_option autoImplicit false
set_option maxHeartbeats 150000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteTrace.LazyNumeric
open Aperture.Tier
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

theorem nameValidSeen (j : Nat) (bound : (kindSort j).level<B.level)
    {Y : Type} {a : Y→Assign.Map} {A : Y→Nat} (ta : Atom a (kindSort j) A) :
    Form B.table a (fun y=>NameValid B j (A y)) := by
  induction j generalizing Y with
  | zero=>
    exact (Form.eq B.table bound ta ta).iffOf (fun y=>⟨fun _=>trivial,fun _=>Same.refl bound (A y)⟩)
  | succ j ih=>
    have low : (kindSort j).level<B.level:=Nat.lt_of_succ_lt bound
    have nlow : SortTy.nat.level<B.level:=B.low
    apply Form.every (s:=kindSort j) low
    let t := Atom.fresh (kindSort j) a
    apply Form.arr (Form.mem B.table bound t ta.old)
    apply Form.some (s:=kindSort j) low
    let X := Atom.fresh (kindSort j) (ext (kindSort j) a)
    apply Form.conj (ih low X)
    apply Form.some (s:=.nat) nlow
    exact Form.tag B.table low X.old (.fresh .nat _) t.old.old

def AppRaw (B : Base) (j F X : Nat) (n : NumTm) : Prop :=
  ∃ t : Nat,Tag B.table (kindSort j) X n t∧Aperture.Names.Mixed.Member B.table (kindSort j) t F

theorem appRawSeen (j : Nat) (bound : (kindSort (j+1)).level<B.level)
    {Y : Type} {a : Y→Assign.Map} {F X : Y→Nat} {n : Y→NumTm}
    (tf : Atom a (kindSort (j+1)) F) (tx : Atom a (kindSort j) X) (tn : Atom a .nat n) :
    Form B.table a (fun y=>AppRaw B j (F y) (X y) (n y)) := by
  have low : (kindSort j).level<B.level:=Nat.lt_of_succ_lt bound
  apply Form.some (s:=kindSort j) low
  let t := Atom.fresh (kindSort j) a
  exact Form.conj (Form.tag B.table low tx.old tn.old t) (Form.mem B.table bound t tf.old)

theorem appNameSeen (j : Nat) (bound : (kindSort (j+1)).level<B.level)
    {Y : Type} {a : Y→Assign.Map} {F X : Y→Nat} {v : Y→Q B}
    (tf : Atom a (kindSort (j+1)) F) (tx : Atom a (kindSort j) X) (tv : Term a v) :
    Form B.table a (fun y=>AppName B j (F y) (X y) (v y)) := by
  have low : (kindSort j).level<B.level:=Nat.lt_of_succ_lt bound
  have nlow : SortTy.nat.level<B.level:=B.low
  have h : Form B.table a (fun y=>∃ n : NumTm,lit B n=v y∧AppRaw B j (F y) (X y) n) := by
    apply Form.some (s:=.nat) nlow
    exact Form.conj (same (Term.here B a) tv.old) (appRawSeen j bound tf.old tx.old (.fresh .nat a))
  apply h.iffOf
  intro y
  constructor
  · rintro ⟨n,hn,t,ht,hm⟩
    have ne : Equal B.table n (raw (v y)) := lit_eq.mp (hn.trans (lit_raw _).symm)
    exact ⟨t,Tag.change B.enough low ht (Same.refl low (X y)) ne,hm⟩
  · rintro ⟨t,ht,hm⟩
    exact ⟨raw (v y),lit_raw _,t,ht,hm⟩

theorem candidateOfVisible {Y : Type} {a : Y→Assign.Map} {P : Y→Q B→Prop}
    (hP : VisibleFamily B a P) (hr : Rich a) :
    Form B.table a (fun y=>Candidate (P y)) := by
  apply Form.conj
  · apply allQ
    let v:=Term.here B a
    exact Form.arr (hP (fun x=>x.old) (hr.next .nat) v) (same v (Term.fixed (hr.next .nat) Z)).neg
  · apply allQ
    let h:=Term.here B a
    apply Form.arr
    · apply allQ
      let n:=Term.here B (ext .nat a)
      apply someQ
      let r:=Term.here B (ext .nat (ext .nat a))
      apply someQ
      let v:=Term.here B (ext .nat (ext .nat (ext .nat a)))
      exact Form.conj (verifySeen r.old (node2Seen 5 h.old.old.old n.old.old) v)
        (hP (fun x=>x.old.old.old.old) ((((hr.next .nat).next .nat).next .nat).next .nat) v)
    · exact hP (fun x=>x.old) (hr.next .nat) (node1Seen 3 h)

def ObjGood (B : Base) : (j : Nat)→Obj (Rel B) j→Prop
  | 0,P=>Candidate P
  | j+1,f=>∀ X x,NameRep B j X x→ObjGood B j x→Candidate (f x)

def NameGood (B : Base) : Nat→Nat→Prop
  | 0,A=>Candidate (Mem B A)
  | j+1,F=>NameValid B (j+1) F ∧ ∀ X,NameGood B j X→Candidate (AppName B j F X)

theorem NameGood.valid {j A : Nat} (h : NameGood B j A) : NameValid B j A := by
  cases j with
  | zero=>trivial
  | succ j=>exact h.1

theorem nameGoodExact {j A : Nat} {x : Obj (Rel B) j}
    (bound : (kindSort j).level<B.level) (hr : NameRep B j A x) :
    NameGood B j A↔ObjGood B j x := by
  induction j generalizing A with
  | zero=>
    change Candidate (Mem B A)↔Candidate x
    exact (congrArg Candidate hr).symm.to_iff
  | succ j ih=>
    have low : (kindSort j).level<B.level:=Nat.lt_of_succ_lt bound
    constructor
    · intro h X y hy hg
      rw [hr.2 X y hy]
      exact h.2 X ((ih low hy).mpr hg)
    · intro h
      refine ⟨hr.1,?_⟩
      intro X hx
      obtain ⟨y,hy⟩:=RepExists j low X hx.valid
      rw [←hr.2 X y hy]
      exact h X y hy ((ih low hy).mp hx)

theorem nameGoodSeen (j : Nat) (bound : (kindSort j).level<B.level)
    {Y : Type} {a : Y→Assign.Map} {A : Y→Nat} (hr : Rich a) (ta : Atom a (kindSort j) A) :
    Form B.table a (fun y=>NameGood B j (A y)) := by
  induction j generalizing Y with
  | zero=>exact candidateSeen hr ta
  | succ j ih=>
    have low : (kindSort j).level<B.level:=Nat.lt_of_succ_lt bound
    apply Form.conj (nameValidSeen (j+1) bound ta)
    apply Form.every (s:=kindSort j) low
    let X := Atom.fresh (kindSort j) a
    apply Form.arr (ih low (hr.next (kindSort j)) X)
    apply candidateOfVisible _ (hr.next (kindSort j))
    intro W e m v hl hr' tv
    exact appNameSeen j bound (hl ta.old) (hl X) tv

#print axioms appNameSeen
#print axioms nameGoodExact
#print axioms nameGoodSeen
end
end FiniteOrderAnalysis.HenkinCostAccessibility
