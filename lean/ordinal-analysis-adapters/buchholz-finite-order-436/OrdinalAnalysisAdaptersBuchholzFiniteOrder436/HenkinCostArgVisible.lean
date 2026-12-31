import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostTypeFacts
set_option autoImplicit false
set_option maxHeartbeats 220000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open Aperture.Tier
noncomputable section
variable {B : Base}

theorem argAtSeen {g j : Nat} {t : Ty} (h : TypeFacts B g t) (hj : j≤g)
    (bound : (kindSort j).level<B.level)
    {Y : Type} {a : Y→Assign.Map}
    (α : Y→Dict (Rel B)) (ρ : Y→Names)
    (hα : ∀ y,EnvRep B g (α y) (ρ y))
    (hρ : ∀ k i,k≤g→Atom a (kindSort k) (fun y=>ρ y k i))
    (hr : Rich a) {w : Y→Nat} (tw : Atom a (kindSort j) w) :
    Form B.table a (fun y=>ArgAt B g j bound t (α y) (w y)) := by
  apply Form.some (s:=kindSort j) bound
  let X := Atom.fresh (kindSort j) a
  let V (y : Nat × Y) := NameValid B j y.1
  have hv : Form B.table (ext (kindSort j) a) V := nameValidSeen j bound X
  refine formGuardDep (Q:=fun y hX=>∃ n : NumTm,
    Tag B.table (kindSort j) y.1 n (w y.2) ∧
    HSem B g t (push (α y.2) j (chosenObj j bound y.1 hX)) (lit B n)) hv ?_
  let e : {y : Nat×Y // V y}→Assign.Map := fun y=>ext (kindSort j) a y.val
  apply Form.some (s:=.nat) B.low
  let α' (y : NumTm × {y : Nat×Y // V y}) :=
    push (α y.2.val.2) j (chosenObj j bound y.2.val.1 y.2.property)
  let ρ' (y : NumTm × {y : Nat×Y // V y}) :=
    pushNames (ρ y.2.val.2) j y.2.val.1
  have hα' : ∀ y,EnvRep B g (α' y) (ρ' y) := fun y=>
    pushRepLow hj (hα y.2.val.2) (chosenRep j bound y.2.val.1 y.2.property)
  let pull : {y // V y}→Nat×Y := Subtype.val
  let X' := (atomPullback pull X).old (s:=.nat)
  let w' := (atomPullback pull (tw.old (s:=kindSort j))).old (s:=.nat)
  have hρ' : ∀ k i,k≤g→Atom (ext .nat e) (kindSort k) (fun y=>ρ' y k i) :=
    pushNamesAtoms X' (fun k i hk=>(atomPullback pull ((hρ k i hk).old (s:=kindSort j))).old)
  have hr' := (richPullback pull (hr.next (kindSort j))).next .nat
  exact Form.conj (Form.tag B.table bound X' (.fresh .nat e) w')
    (h.visible α' ρ' hα' hρ' hr' (Term.here B e))

theorem argSpecSeen {g k : Nat} {t : Ty} (h : TypeFacts B g t) (hb : g+2≤B.level) (hk : k≤g)
    {Y : Type} {a : Y→Assign.Map}
    (α : Y→Dict (Rel B)) (ρ : Y→Names)
    (hα : ∀ y,EnvRep B g (α y) (ρ y))
    (hρ : ∀ j i,j≤g→Atom a (kindSort j) (fun y=>ρ y j i))
    (hr : Rich a) {A : Y→Nat} (ta : Atom a (kindSort k) A) :
    Form B.table a (fun y=>ArgSpec B g hb t (α y) k hk (A y)) := by
  cases k with
  | zero=>
    apply Form.every (s:=.nat) B.low
    exact Form.iff (Form.mem B.table B.enough (.fresh .nat a) ta.old)
      (h.visible (fun y=>α y.2) (fun y=>ρ y.2) (fun y=>hα y.2)
        (fun i j hj=>(hρ i j hj).old) (hr.next .nat) (Term.here B a))
  | succ j=>
    let hj := Nat.le_trans (Nat.le_succ j) hk
    let low := kindBound g j hb hj
    let high := kindBound g (j+1) hb hk
    apply Form.every (s:=kindSort j) low
    let w:=Atom.fresh (kindSort j) a
    exact Form.iff (Form.mem B.table high w ta.old)
      (argAtSeen h hj low (fun y=>α y.2) (fun y=>ρ y.2) (fun y=>hα y.2)
        (fun i j hj=>(hρ i j hj).old) (hr.next (kindSort j)) w)

theorem argSpecExists {g k : Nat} {t : Ty} (h : TypeFacts B g t) (hb : g+2≤B.level) (hk : k≤g)
    {α : Dict (Rel B)} {ρ : Names} (hα : EnvRep B g α ρ) :
    ∃ A,ArgSpec B g hb t α k hk A := by
  cases k with
  | zero=>
    have form : Test B.table .nat (fun n=>HSem B g t α (lit B n)) :=
      h.visible (fun _=>α) (fun _=>ρ) (fun _=>hα)
        (fun j i _=>(root.next .nat) (kindSort j) (ρ j i)) (root.next .nat) (Term.here B base)
    exact form.comprehension B.enough
  | succ j=>
    let hj := Nat.le_trans (Nat.le_succ j) hk
    let low := kindBound g j hb hj
    let high := kindBound g (j+1) hb hk
    have form : Test B.table (kindSort j) (ArgAt B g j low t α) :=
      argAtSeen (B:=B) h hj low (fun _=>α) (fun _=>ρ) (fun _=>hα)
        (fun k i _=>(root.next (kindSort j)) (kindSort k) (ρ k i))
        (root.next (kindSort j)) (.fresh (kindSort j) base)
    exact form.comprehension high

#print axioms argSpecSeen
#print axioms argSpecExists
end
end FiniteOrderAnalysis.HenkinCostAccessibility
