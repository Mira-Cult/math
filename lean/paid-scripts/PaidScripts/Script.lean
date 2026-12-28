import PaidScripts.Mark

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture
open Aperture.Descent (Stream)
open Aperture.Bridge (test)

inductive Script (g : Nat) (E A : Type) : Mark g → Type where
  | stop {m : Mark g} (a : A) : Script g E A m
  | tick {m n : Mark g} (event : E) (h : n.Lower m)
      (next : Unit → Script g E A n) : Script g E A m
  | ask {m : Mark g} (site : Nat) (event : Nat → E) (target : Nat → Mark g)
      (h : ∀ i, (target i).Lower m) (next : ∀ i, Script g E A (target i)) : Script g E A m

structure Entry (g : Nat) (E : Type) where
  src : Mark g
  action : E
  reply : Option (Nat × Nat)
  dst : Mark g

namespace Script
variable {g : Nat} {E A : Type} {m : Mark g}

def result (o : Stream) : {j : Mark g} → Script g E A j → A
  | _, .stop a => a
  | _, .tick _ _ t => result o (t ())
  | _, .ask i _ _ _ t => result o (t (o i))

def terminal (o : Stream) : {j : Mark g} → Script g E A j → Mark g
  | j, .stop _ => j
  | _, .tick _ _ t => terminal o (t ())
  | _, .ask i _ _ _ t => terminal o (t (o i))

def history (o : Stream) : {j : Mark g} → Script g E A j → List (Entry g E)
  | _, .stop _ => []
  | j, @Script.tick _ _ _ _ n e _ t => ⟨j,e,none,n⟩ :: history o (t ())
  | j, .ask i e y _ t => ⟨j,e (o i),some (i,o i),y (o i)⟩ :: history o (t (o i))

def tree (keep : E → Bool) : {j : Mark g} → Script g E A j → Tree Nat
  | _, .stop _ => .leaf
  | _, .tick e _ t =>
    if keep e then .node (fun _ => tree keep (t ())) else tree keep (t ())
  | _, .ask _ _ _ _ t => .node (fun i => tree keep (t i))

abbrev reads (r : Script g E A m) := tree (fun _ => false) r
abbrev full (r : Script g E A m) := tree (fun _ => true) r

inductive Paid (o : Stream) : Mark g → List (Entry g E) → Mark g → Prop where
  | nil (a : Mark g) : Paid o a [] a
  | cons {a b c : Mark g} {w : List (Entry g E)} {e : E} {z : Option (Nat × Nat)} :
    Graph.Legal a.code → Graph.Legal b.code →
    test Graded.Wide.literal b.code a.code = 1 →
    (∀ i n, z = some (i,n) → n = o i) →
    Paid o b w c → Paid o a (⟨a,e,z,b⟩::w) c

theorem paid (o : Stream) (r : Script g E A m) :
    Paid o m (history o r) (terminal o r) := by
  induction r with
  | stop => exact .nil _
  | @tick a b e h _ ih =>
    exact .cons a.legal b.legal h (by intros; contradiction) (ih ())
  | @ask a i e y h _ ih =>
    exact .cons a.legal (y _).legal (h _) (by intros; cases ‹some _ = some _›; rfl) (ih _)

theorem between (r : Script g E A m) (keep : E → Bool) :
    r.reads ≼ tree keep r ∧ tree keep r ≼ r.full := by
  induction r with
  | stop => exact ⟨trivial,trivial⟩
  | tick e _ t ih =>
    obtain ⟨a,b⟩ := ih ()
    simp only [reads,full,tree,Bool.false_eq_true,ite_false,ite_true]
    cases keep e with
    | true => exact ⟨Tree.trans a (Tree.child (fun _ => tree keep (t ())) 0),
        fun _ => ⟨0,b⟩⟩
    | false => exact ⟨a,Tree.trans b (Tree.child (fun _ => (t ()).full) 0)⟩
  | ask _ _ _ _ _ ih =>
    exact ⟨fun i => ⟨i,(ih i).1⟩,fun i => ⟨i,(ih i).2⟩⟩

#print axioms paid
#print axioms between
end Script
end StockSponsor.Live.Gentzen
