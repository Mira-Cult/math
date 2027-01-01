import GradedClocks.Internal.ClockEarlySafety
set_option autoImplicit false
namespace Aperture.Graded
namespace BottomStack
abbrev V := Box Nat Nat
abbrev I := Op Nat Nat

def Local : I → Prop
 | .observe | .ask _ | .launch => False
 | _ => True

inductive Shape : List I → Prop
 | nil : Shape []
 | launch : Shape [.launch]
 | observe : Shape [.observe]
 | ask (f : V) : Shape [.ask f]
 | pushLocal {o : I} {k : List I} (h : Local o) (hk : Shape k) : Shape (o::k)

theorem localTail {o : I} {k : List I} (h : Shape (o::k)) (hl : Local o) : Shape k := by
 cases h with
 | pushLocal _ hk => exact hk
 | launch => contradiction
 | observe => contradiction
 | ask => contradiction

theorem observeBottom {k : List I} (h : Shape (.observe::k)) : k=[] := by cases h with
 | observe => rfl
 | pushLocal h _ => contradiction

theorem askBottom {k : List I} {f : V} (h : Shape (.ask f::k)) : k=[] := by cases h with
 | ask => rfl
 | pushLocal h _ => contradiction

theorem launchBottom {k : List I} (h : Shape (.launch::k)) : k=[] := by cases h with
 | launch => rfl
 | pushLocal h _ => contradiction

def Good : State Nat Nat → Prop
 | .blocked => True
 | .run _ k => Shape k

theorem pickGood (l : List V) (a : Nat) (k : List I) (hk : Shape k) :
 Good (pick l a k) := by
 unfold pick
 split <;> simp [Good,hk]

theorem hitGood (d z c : Nat) (r : Bool) (x : V) (k : List I) (hk : Shape k) :
 Good (hit d z r c x k) := by
 unfold hit
 repeat' first | split | exact hk | trivial

theorem stepGood (R : Rules Nat Nat) (x : V) (k : List I) (a : Nat) (o : I)
 (h : Shape (o::k)) : Good (step R x k a o) := by
 cases o with
 | launch =>
   have e := launchBottom h
   subst k
   exact .pushLocal trivial .observe
 | observe =>
   have e := observeBottom h
   subst k
   simp only [step]
   split
   · exact .nil
   · exact .ask _
   · trivial
 | ask f =>
   have e := askBottom h
   subst k
   exact .pushLocal trivial .observe
 | build p l =>
   have hk := localTail h trivial
   simp only [step]
   split
   · exact pickGood _ _ _ hk
   · exact hk
   · exact .pushLocal trivial (.pushLocal trivial hk)
   · exact .pushLocal trivial (.pushLocal trivial (.pushLocal trivial hk))
   · exact .pushLocal trivial (.pushLocal trivial (.pushLocal trivial hk))
 | second p l =>
   have hk := localTail h trivial
   exact .pushLocal trivial (.pushLocal trivial hk)
 | transport i m r => exact localTail h trivial
 | call f =>
   have hk := localTail h trivial
   simp only [step]
   split
   · exact .pushLocal trivial (.pushLocal trivial hk)
   · exact .pushLocal trivial hk
   · exact .pushLocal trivial (.pushLocal trivial (.pushLocal trivial hk))
   · exact hk
   · exact hk
   · exact .pushLocal trivial hk
   · trivial
 | «unseal» => exact .pushLocal trivial (localTail h trivial)
 | opening =>
   have hk := localTail h trivial
   simp only [step]
   split
   · exact .pushLocal trivial (.pushLocal trivial hk)
   · exact .pushLocal trivial hk
   · exact .pushLocal trivial (.pushLocal trivial hk)
   · exact hk
   · trivial
 | wire w z r =>
   have hk := localTail h trivial
   simp only [step]
   split
   · exact hk
   · exact hitGood _ _ _ _ _ _ hk
   · exact hk
   · exact hk
 | loop n f =>
   have hk := localTail h trivial
   cases n with
   | zero => exact hk
   | succ n => exact .pushLocal trivial (.pushLocal trivial hk)

theorem earlyStepGood (R : Rules Nat Nat) (x : V) (k : List I) (a : Nat) (o : I)
 (h : Shape (o::k)) : Good (Early.step R x k a o) := by
 cases o with
 | call f =>
   cases f <;> try exact stepGood R x k a _ h
   simp only [Early.step]
   split
   · exact stepGood R x k a _ h
   · exact .observe
 | _ => exact stepGood R x k a _ h

inductive Reach (R : Rules Nat Nat) : State Nat Nat → Prop
 | start : Reach R start
 | more {x : V} {k : List I} {o : I} (hr : Reach R (.run x (o::k))) (a : Nat) :
   Reach R (Early.step R x k a o)

theorem Reach.good {R : Rules Nat Nat} {s : State Nat Nat} (h : Reach R s) : Good s := by
 induction h with
 | start => exact .launch
 | more _ a ih => exact earlyStepGood _ _ _ a _ ih

theorem Reach.observeBottom {R : Rules Nat Nat} {x : V} {k : List I}
 (h : Reach R (.run x (.observe::k))) : k=[] := BottomStack.observeBottom h.good

theorem Reach.askBottom {R : Rules Nat Nat} {x f : V} {k : List I}
 (h : Reach R (.run x (.ask f::k))) : k=[] := BottomStack.askBottom h.good
#print axioms Reach.observeBottom
#print axioms Reach.askBottom
end BottomStack
end Aperture.Graded
