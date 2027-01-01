import WellFoundedRanks.Tree
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
universe u v w x
/-- Leaf return or block, with each counted query/physical digit a node.
Illegal source digits may be represented as blocked children; this is
only done at a running instruction with a legal successor. -/
inductive ReturnTree (A : Type) where
 | leaf (value : Option A)
 | node (next : Nat→ReturnTree A)

namespace ReturnTree
variable {A B C D : Type}

def graft (p : ReturnTree A) (f : A→ReturnTree B) : ReturnTree B :=
 match p with
 | .leaf none => .leaf none
 | .leaf (some a) => f a
 | .node q => .node (fun i=>graft (q i) f)

def erase : ReturnTree A → Aperture.Tree Nat
 | .leaf _ => .leaf
 | .node f => .node (fun i=>erase (f i))

/-- Weak descendant; unlike rank domination, this explicitly follows
one finite actual branch. -/
inductive Desc : ReturnTree A→ReturnTree A→Prop
 | refl (t) : Desc t t
 | next {t : ReturnTree A} (f : Nat→ReturnTree A) (i : Nat) :
    Desc t (f i) → Desc t (.node f)

def ProperDesc (t p : ReturnTree A) : Prop :=
 ∃ f i, p=.node f ∧ Desc t (f i)

theorem Desc.trans {p q r : ReturnTree A} (h : Desc p q) (k : Desc q r) : Desc p r := by
 induction k with
 | refl => exact h
 | next f i _ ih => exact .next f i ih

theorem Desc.graft {p q : ReturnTree A} (h : Desc p q) (f : A→ReturnTree B) :
    Desc (p.graft f) (q.graft f) := by
 induction h with
 | refl => exact .refl _
 | next g i _ ih => exact .next (fun n=>(g n).graft f) i ih

theorem ProperDesc.graft {p q : ReturnTree A} (h : ProperDesc p q) (f : A→ReturnTree B) :
    ProperDesc (p.graft f) (q.graft f) := by
 obtain ⟨g,i,rfl,h⟩:=h
 exact ⟨fun n=>(g n).graft f,i,rfl,h.graft f⟩

theorem ProperDesc.desc {p q : ReturnTree A} (h : ProperDesc p q) : Desc p q := by
 obtain ⟨g,i,rfl,h⟩:=h
 exact .next g i h

theorem ProperDesc.transDesc {p q r : ReturnTree A} (h : ProperDesc p q) (k : Desc q r) : ProperDesc p r := by
 cases k with
 | refl => exact h
 | next f i k => exact ⟨f,i,rfl,h.desc.trans k⟩

open Aperture.Tree in
theorem Desc.eraseLe {p q : ReturnTree A} (h : Desc p q) : p.erase ≼ q.erase := by
 induction h with
 | refl => exact Aperture.Tree.refl _
 | next f i h ih => exact Aperture.Tree.trans ih (child (fun n=>(f n).erase) i)

/-- Every physical node consumes a nonempty target query path; return
leaves specify a target result witness while blocked leaves need none.
This inductive construction is stronger than matching independent
finite play lengths. -/
def Sim (R : A→B→Prop) : ReturnTree A→ReturnTree B→Prop
 | .leaf none,_ => True
 | .leaf (some a),q => ∃ b,R a b ∧ Desc (.leaf (some b)) q
 | .node f,q => ∀ i,∃ t,ProperDesc t q ∧ Sim R (f i) t

theorem Sim.liftTarget {R : A→B→Prop} {p : ReturnTree A} {q r : ReturnTree B}
    (h : Sim R p q) (k : Desc q r) : Sim R p r := by
 cases p with
 | leaf a =>
   cases a with
   | none => trivial
   | some a => obtain ⟨b,hab,hb⟩:=h; exact ⟨b,hab,hb.trans k⟩
 | node f =>
   intro i
   obtain ⟨t,ht,hs⟩:=h i
   exact ⟨t,ht.transDesc k,hs⟩

/-- Exact sequential composition of local-frame simulations. One
return may have arbitrary extra target queries before its witnessed
terminal. Grafting at that leaf does not lose any strict descent. -/
theorem Sim.graft {R : A→B→Prop} {S : C→D→Prop}
    {p : ReturnTree A} {q : ReturnTree B}
    (h : Sim R p q) (f : A→ReturnTree C) (g : B→ReturnTree D)
    (k : ∀ a b,R a b→Sim S (f a) (g b)) :
    Sim S (p.graft f) (q.graft g) := by
  induction p generalizing q with
  | leaf a =>
    cases a with
    | none => trivial
    | some a =>
      obtain ⟨b,hab,hb⟩:=h
      exact (k a b hab).liftTarget (hb.graft g)
  | node xs ih =>
    intro i
    obtain ⟨t,ht,hs⟩:=h i
    exact ⟨t.graft g,ht.graft g,ih i hs⟩

open Aperture.Tree in
theorem Sim.eraseLe {R : A→B→Prop} {p : ReturnTree A} {q : ReturnTree B}
    (h : Sim R p q) : p.erase ≼ q.erase := by
 induction p generalizing q with
 | leaf => trivial
 | node f ih =>
   cases q with
   | leaf =>
     obtain ⟨t,ht,_⟩:=h 0
     obtain ⟨_,_,e,_⟩:=ht
     contradiction
   | node g =>
     intro i
     obtain ⟨t,ht,hs⟩:=h i
     have hh:=ih i hs
     obtain ⟨g',j,e,hd⟩:=ht
     cases e
     exact ⟨j,Aperture.Tree.trans hh hd.eraseLe⟩

/-- One physical instruction, with the matched actual branch of the
target draw; no requirement to choose distinct branches for digits
with identical effects. -/
theorem Sim.pay {R : A→B→Prop} {p : Nat→ReturnTree A} {q : Nat→ReturnTree B}
    (choose : Nat→Nat) (h : ∀ i,Sim R (p i) (q (choose i))) :
    Sim R (.node p) (.node q) :=
 fun i=>⟨q (choose i),⟨q,choose i,rfl,.refl _⟩,h i⟩

#print axioms Sim.graft
#print axioms Sim.eraseLe
#print axioms Sim.pay
end ReturnTree
end Aperture.Graded.Port.DirectReader

namespace Aperture.Graded.Port.DirectReader.ReturnTree
variable {A B C : Type}

theorem Sim.descend {R : A→B→Prop} {p p' : ReturnTree A} {q : ReturnTree B}
    (h : Desc p' p) (hs : Sim R p q) : ∃ q',Desc q' q ∧ Sim R p' q' := by
 induction h generalizing q with
 | refl => exact ⟨q,.refl _,hs⟩
 | next f i _ ih =>
   obtain ⟨t,ht,hm⟩:=hs i
   obtain ⟨u,hu,hu'⟩:=ih hm
   exact ⟨u,hu.trans ht.desc,hu'⟩

theorem Sim.properDescend {R : A→B→Prop} {p p' : ReturnTree A} {q : ReturnTree B}
    (h : ProperDesc p' p) (hs : Sim R p q) : ∃ q',ProperDesc q' q ∧ Sim R p' q' := by
 obtain ⟨f,i,rfl,hd⟩:=h
 obtain ⟨t,ht,hm⟩:=hs i
 obtain ⟨u,hu,hu'⟩:=Sim.descend hd hm
 obtain ⟨g,j,rfl,ht'⟩:=ht
 exact ⟨u,⟨g,j,rfl,hu.trans ht'⟩,hu'⟩

theorem Sim.trans {R : A→B→Prop} {S : B→C→Prop}
    {p : ReturnTree A} {q : ReturnTree B} {r : ReturnTree C}
    (h : Sim R p q) (k : Sim S q r) :
    Sim (fun a c=>∃ b,R a b ∧ S b c) p r := by
 induction p generalizing q r with
 | leaf oa =>
   cases oa with
   | none => trivial
   | some a =>
     obtain ⟨b,hab,hb⟩:=h
     obtain ⟨t,ht,hm⟩:=Sim.descend hb k
     obtain ⟨c,hbc,hc⟩:=hm
     exact ⟨c,⟨b,hab,hbc⟩,hc.trans ht⟩
 | node f ih =>
   intro i
   obtain ⟨t,ht,hm⟩:=h i
   obtain ⟨u,hu,hu'⟩:=Sim.properDescend ht k
   exact ⟨u,hu,ih i hm hu'⟩

#print axioms Sim.trans
end Aperture.Graded.Port.DirectReader.ReturnTree
