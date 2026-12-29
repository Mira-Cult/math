import OperationalController.Physical.CarryCore
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
variable {l r : List (Move k)} {v : CutTree}

namespace Chain

theorem append (a : Chain k C t l u) (b : Chain k C u r v) :
    Chain k C t (l++r) v := by
  induction a with
  | nil => exact b
  | cons y g _ ih => exact .cons y g (ih b)

theorem under (z : Zipper) (a : Chain k (Zipper.goal z C) t l u) :
    Chain k C (Zipper.put z t) (l.map fun d => d.under z) (Zipper.put z u) := by
  induction a with
  | nil => exact .nil _
  | cons y g _ ih =>
    rw [←(y.placed z).1]
    refine .cons (y.under z) (y.within g) ?_
    rw [(y.placed z).2]
    exact ih

theorem empty (a : Chain k C t [] u) : t = u := by cases a; rfl

theorem parts {a : Move k} (h : Chain k C t (a::l) u) :
    t = a.src ∧ a.atGoal C ∧ Chain k C a.dst l u := by
  cases h
  exact ⟨rfl,by assumption,by assumption⟩

theorem sameCost (z : Zipper) (l : List (Move k)) :
    charge (l.map fun d => d.under z) = charge l := by
  rw [charge,List.map_map]
  rfl

theorem add (l r : List (Move k)) : charge (l++r) = charge l + charge r := by
  rw [charge,List.map_append,List.sum_append]
  rfl

end Chain
end StockSponsor.Live.Gentzen.Bare

section

/-!
**Search terms** · exact occurrence of the *unwrapped* ordinary board
in one continuous response proof | the previous page and the current
sequent are both literal subtrees | no new cut from reply introduction.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}

def page (i : Input k) (w : List Nat) := target (reserve i) w.length (ledger w)
def Saved (i : Input k) (w : List Nat) (u : CutTree) :=
  u.audit k (page i w) = true ∧ cuts u = 0

def wrap (i : Input k) (w : List Nat) (x : Nat) (u t : CutTree) :=
  Carry.extend (reserve i) w x (place i w.length x t) u

def active (i : Input k) (w : List Nat) (x : Nat) (u : CutTree) :=
  Carry.now (reserve i) w.length x (Carry.baseAt (reserve i) (x::w)) (Carry.baseAt (reserve i) w) u
    ++ hole i w.length x

def prior (i : Input k) (w : List Nat) (x : Nat) (t : CutTree) :=
  Carry.old (reserve i) w.length x (Carry.baseAt (reserve i) (x::w)) (Carry.baseAt (reserve i) w)
    (place i w.length x t)

theorem expose (i : Input k) (w : List Nat) (x : Nat) (u t : CutTree) :
    Zipper.put (active i w x u) t = wrap i w x u t ∧
    Zipper.put (prior i w x t) u = wrap i w x u t := by
  rw [active,Zipper.append,inside]
  exact ⟨Carry.use_now ..,Carry.use_old ..⟩

theorem seen (i : Input k) (w : List Nat) (x : Nat) (u t : CutTree) :
    Zipper.atPath (wrap i w x u t) (Zipper.path (active i w x u)) =
      some (active i w x u,t) ∧
    Zipper.atPath (wrap i w x u t) (Zipper.path (prior i w x t)) =
      some (prior i w x t,u) := by
  constructor
  · rw [←(expose i w x u t).1,Zipper.get]
  · rw [←(expose i w x u t).2,Zipper.get]

theorem atActive (i : Input k) (w : List Nat) (x : Nat) (u : CutTree) (C : Br) :
    Zipper.goal (active i w x u) C = i.goal := by
  unfold active hole Zipper.goal
  rw [List.foldl_append,List.foldl_append]
  rfl

theorem size (h : Saved i w u) (x : Nat) (t : CutTree) :
    cuts (wrap i w x u t) = cuts t := by
  rw [wrap,Carry.extend,Carry.count,h.2,Nat.add_zero,(untouched ..).2]

theorem cost (h : Saved i w u) (x : Nat) : Zipper.cost (active i w x u) = 0 := by
  have a := size h x .bot
  rw [←(expose ..).1,Zipper.count] at a
  exact Nat.add_right_cancel (a.trans (Nat.zero_add _).symm)

theorem safe (h : Saved i w u) (x : Nat) (e : t.audit k i.goal = true) :
    (wrap i w x u t).audit k (page i (x::w)) = true :=
  Carry.next (checked w.length x ((Bool.and_eq_true _ _ |>.mp e).2)) h.1

#print axioms seen
#print axioms atActive
#print axioms cost
#print axioms safe
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · completed progress proof for an arbitrary causal
sequence of guarded reductions | insert the current answer without
re-elaborating any earlier page | exact paid chain inside each page.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}

namespace Strategy
variable (f : Strategy i)

def archive (f : Strategy i) : List Nat → CutTree
  | [] => Carry.start (reserve i)
  | x::w => wrap i w x (f.archive w) (f.pick w x).run.finish

theorem saved (w : List Nat) : Saved i w (f.archive w) := by
  induction w with
  | nil => exact ⟨Carry.begin_ok _,rfl⟩
  | cons x w ih =>
    rw [archive]
    exact ⟨safe ih x (f.pick w x).valid,(size ih ..).trans (f.pick w x).run.clean⟩

def onset (w : List Nat) (x : Nat) :=
  wrap i w x (f.archive w) (f.pick w x).start

def round (w : List Nat) (x : Nat) :=
  (f.pick w x).run.moves.map fun a => a.under (Bare.active i w x (f.archive w))

theorem reduction (w : List Nat) (x : Nat) :
    Chain k (page i (x::w)) (f.onset w x) (f.round w x) (f.archive (x::w)) := by
  rw [onset,archive,←(expose ..).1,←(expose i w x _ (f.pick w x).run.finish).1]
  apply Chain.under
  rw [atActive]
  exact (f.pick w x).run.receipt.1

theorem launched (w : List Nat) (x : Nat) :
    (f.onset w x).audit k (page i (x::w)) = true ∧
    cuts (f.onset w x) = cuts (f.pick w x).start ∧
    Chain.charge (f.round w x) = (f.pick w x).fee :=
  ⟨safe (f.saved w) x (f.pick w x).accepted,size (f.saved w) x _,
   (Chain.sameCost ..).trans (f.pick w x).cost.symm⟩

#print axioms saved
#print axioms reduction
#print axioms launched
end Strategy
end StockSponsor.Live.Gentzen.Bare
end
