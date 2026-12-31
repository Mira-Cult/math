import GradedClocks.ArrowFloor.Rule

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Aperture.Tree

inductive ArrowBox : Box Nat Nat→Prop where
  | dot : ArrowBox .dot
  | endMark : ArrowBox .endMark
  | gate {f : Box Nat Nat} : ArrowBox f→ArrowBox (.gate f)
  | tag {f : Box Nat Nat} : ArrowBox f→ArrowBox (.tag 0 0 f)
  | clos {p : Nat} {l : List (Box Nat Nat)} : (∀ f∈l,ArrowBox f)→ArrowBox (.clos p l)
  | num (n : Nat) : ArrowBox (.num n true)
  | iter {n : Nat} {f : Box Nat Nat} : ArrowBox f→ArrowBox (.iter n f)
  | guard {h : Nat} {r : Bool} {f : Box Nat Nat} : ArrowBox f→ArrowBox (.guard h (.shift 0) r f)

inductive ArrowOp : Op Nat Nat→Prop where
  | launch : ArrowOp .launch
  | build {p : Nat} {l : List (Box Nat Nat)} : (∀ f∈l,ArrowBox f)→ArrowOp (.build p l)
  | second {p : Nat} {l : List (Box Nat Nat)} : (∀ f∈l,ArrowBox f)→ArrowOp (.second p l)
  | call {f : Box Nat Nat} : ArrowBox f→ArrowOp (.call f)
  | transport (h : Nat) (r : Bool) : ArrowOp (.transport h (.shift 0) r)
  | loop {n : Nat} {f : Box Nat Nat} : ArrowBox f→ArrowOp (.loop n f)
  | observe : ArrowOp .observe
  | ask {f : Box Nat Nat} : ArrowBox f→ArrowOp (.ask f)

inductive ArrowState : State Nat Nat→Prop where
  | blocked : ArrowState .blocked
  | run {x : Box Nat Nat} {k : List (Op Nat Nat)} :
    ArrowBox x→(∀ op∈k,ArrowOp op)→ArrowState (.run x k)

theorem wrapArrow {f : Box Nat Nat} (h : ArrowBox f) (d : Nat) : ArrowBox (wrap d f) := .guard h

theorem atomArrow {f : Box Nat Nat} (h : ArrowBox f) (c i : Nat) (u : Box Nat Nat)
    (e : atom f=some (c,i,u)) : c=0 ∧ i=0 ∧ ArrowBox u := by
  induction h generalizing c i u with
  | dot=>simp [atom] at e; rcases e with ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,.endMark⟩
  | tag h ih=>simp [atom] at e; rcases e with ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,h⟩
  | @guard h r f hf ih=>
    cases ef : atom f with
    | none=>simp [atom,ef] at e
    | some v=>
      obtain ⟨a,b,w⟩:=v
      obtain ⟨rfl,rfl,hw⟩:=ih a b w ef
      cases r <;> simp [atom,ef,Link.get] at e <;>
        rcases e with ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,hw⟩
  | _=>simp [atom] at e

theorem buildChoices (d p l a : Nat) :
    (∃ i,(arrowClock d).select p l a=.pick i) ∨
    (∃ q,(arrowClock d).select p l a=.bind q) ∨
    (∃ q t,(arrowClock d).select p l a=.feed q t) := by
  cases p with
  | zero=>exact .inl ⟨_,rfl⟩
  | succ p=>
    by_cases h : 3≤a%5
    · exact .inl ⟨l,by simp [arrowClock,h]⟩
    · have e : a%5=0 ∨ a%5=1 ∨ a%5=2 := by omega
      rcases e with e|e|e
      · exact .inl ⟨a/5%l,by simp [arrowClock,clock,e]⟩
      · exact .inr (.inl ⟨p,by simp [arrowClock,clock,e]⟩)
      · exact .inr (.inr ⟨p,p,by simp [arrowClock,clock,e]⟩)

theorem arrowsPick {l : List (Box Nat Nat)} (h : ∀ f∈l,ArrowBox f)
    {k : List (Op Nat Nat)} (hk : ∀ op∈k,ArrowOp op) (i : Nat) :
    ArrowState (pick l i k) := by
  unfold pick
  split
  · rename_i y e
    exact .run (h y (List.mem_of_getElem? e)) hk
  · exact .blocked

theorem opCons {k : List (Op Nat Nat)} {op : Op Nat Nat}
    (h : ArrowOp op) (hk : ∀ o∈k,ArrowOp o) : ∀ o∈op::k,ArrowOp o := by
  intro o e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  · exact hk _ e

theorem boxCons {k : List (Box Nat Nat)} {f : Box Nat Nat}
    (h : ArrowBox f) (hk : ∀ o∈k,ArrowBox o) : ∀ o∈f::k,ArrowBox o := by
  intro o e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  · exact hk _ e

theorem stepArrow (d : Nat) {x : Box Nat Nat} {k : List (Op Nat Nat)}
    {op : Op Nat Nat} (hx : ArrowBox x) (hk : ∀ o∈k,ArrowOp o) (ho : ArrowOp op)
    (a : Nat) : ArrowState (step (arrowClock d) x k a op) := by
  cases ho with
  | launch =>
    exact .run hx (opCons (.build (boxCons (wrapArrow .dot d) (by simp))) (opCons .observe hk))
  | @build p l hl =>
    simp only [step]
    rcases buildChoices d p l.length a with ⟨i,e⟩|⟨q,e⟩|⟨q,t,e⟩
    · rw [e]; exact arrowsPick hl hk _
    · rw [e]; exact .run (wrapArrow (.clos hl) d) hk
    · rw [e]; exact .run hx (opCons (.build hl) (opCons (.second hl) hk))
  | second hl =>
    exact .run hx (opCons (.build hl) (opCons (.call (wrapArrow hx d)) hk))
  | call hf =>
    cases hf with
    | dot=>exact .run (wrapArrow (.tag (.gate hx)) d) hk
    | clos hl=>exact .run hx (opCons (.build (boxCons hx hl)) hk)
    | num n=>exact .run (wrapArrow (.iter hx) d) hk
    | iter hg=>exact .run hx (opCons (.loop hg) hk)
    | @guard h r f hf =>
      cases h with
      | zero=>exact .blocked
      | succ h=>exact .run (.guard hx) (opCons (.call hf) (opCons (.transport h r) hk))
    | _=>exact .blocked
  | transport h r=>exact .run (.guard hx) hk
  | @loop n f hf=>
    cases n with
    | zero=>exact .run hx hk
    | succ n=>exact .run hx (opCons (.call (wrapArrow hf d)) (opCons (.loop hf) hk))
  | observe =>
    simp only [step]
    cases e : atom (wrap (arrowClock d).d x) with
    | none=>exact .blocked
    | some v=>
      obtain ⟨c,i,u⟩:=v
      obtain ⟨rfl,rfl,hu⟩:=atomArrow (wrapArrow hx d) c i u e
      cases hu with
      | endMark=>exact .run hx (by simp)
      | gate hf=>exact .run hx (opCons (.ask hf) hk)
      | _=>exact .blocked
  | ask hf=>exact .run (wrapArrow (.num a) d) (opCons (.call (wrapArrow hf d)) (opCons .observe hk))

inductive Reachable (d : Nat) : State Nat Nat→Prop where
  | start : Reachable d Graded.start
  | step {s t : State Nat Nat} : Reachable d s→Edge (arrowClock d) t s→Reachable d t

theorem reachableArrow {d : Nat} {s : State Nat Nat} (h : Reachable d s) :
    ArrowState s := by
  induction h with
  | start=>exact .run .dot (opCons .launch (by simp))
  | step h e ih=>
    cases e with
    | move x k op a=>
      cases ih with
      | run hx hk=>exact stepArrow d hx (fun o h=>hk o (List.mem_cons_of_mem _ h)) (hk _ (by simp)) a

#print axioms atomArrow
#print axioms stepArrow
#print axioms reachableArrow
end Aperture.Graded.ArrowFloor
