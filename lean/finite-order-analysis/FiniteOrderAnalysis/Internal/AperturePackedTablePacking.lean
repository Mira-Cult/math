import FiniteOrderAnalysis.Internal.ApertureDiagramStores

/-! One extra sort is enough. Recursively represent a tuple of sorts
1,…,n+1 by a single object of sort n+1. Its first row is the top
coordinate; its second row classifies all codes for the shorter tuple.
No distinguished representative or normalization of names is needed. -/
namespace Aperture.Names.Mixed.PackedTables
open Z3Source Z3Source.Diagram
variable {k n : Nat} {M : Henkin k} {Y : Type} {a : Y → Assign.Map}

abbrev Vector (n : Nat) := Vec (n+1)
abbrev sorts (n : Nat) (i : Fin (n+1)) := axis i.val
abbrev small (G : Vector (n+1)) : Vector n := fun i => G i.castSucc

def Packed (M : Henkin k) : ∀ n, Vector n → Nat → Prop
  | 0, G, c => Row M .nat c .zero (G 0)
  | n+1, G, c =>
    Row M (.set (axis n)) c .zero (G (Fin.last (n+1))) ∧
    ∀ b, Fiber M (.set (axis n)) c b (.succ .zero) ↔ Packed M n (small G) b

theorem admissible (v : n+1 < k) (i : Fin (n+1)) :
    (sorts n i).level+1 < k := by
  rw [sorts,axisLevel]
  omega

theorem shownPacked (g : n+1 < k) {G : Y → Vector n} {c : Y → Nat}
    (w : Fields a (sorts n) G) (u : Atom a (.set (axis n)) c) :
    Form M a (fun y => Packed M n (G y) (c y)) := by
  induction n generalizing Y with
  | zero => exact Form.row M (s := .nat) g u (.zero _) (w 0)
  | succ n ih =>
    have e : (axis n).level+1 < k := by rw [axisLevel]; omega
    have b : (SortTy.set (axis n)).level+1 < k := by
      rw [SortTy.level,axisLevel]; exact g
    refine Form.conj (Form.row M b u (.zero _) (w (Fin.last (n+1)))) ?_
    refine Form.every (s := .set (axis n)) (F := fun x y =>
      Fiber M (.set (axis n)) (c y) x (.succ .zero) ↔ Packed M n (small (G y)) x) e ?_
    exact Form.iff (Form.fiber M b u.old (.fresh _ _) (.next (.zero _)))
      (ih (Nat.lt_of_succ_lt g) (G := fun t => small (G t.2))
        (fun i => (w i.castSucc).old) (.fresh _ _))

theorem existsPacked (M : Henkin k) (g : n+1 < k) (G : Vector n) :
    ∃ c, Packed M n G c := by
  have a : 2 ≤ k := by omega
  cases n with
  | zero =>
    obtain ⟨c,l⟩ := constant M (s := .nat) a g (G 0)
    exact ⟨c,l _⟩
  | succ n =>
    have e : (SortTy.set (axis n)).level+1 < k := by
      rw [SortTy.level,axisLevel]; exact g
    have test : Test M (.set (axis n)) (Packed M n (small G)) :=
      shownPacked (Nat.lt_of_succ_lt g) (Fields.fixed (root.next _) _ (small G)) (.fresh _ _)
    obtain ⟨R,r⟩ := Test.comprehension e test
    obtain ⟨t,h⟩ := constant M a e R
    obtain ⟨c,l⟩ := push M a e t (G (Fin.last (n+1)))
    exact ⟨c,l.1,fun b => ((l.2 .zero R).mpr (h _) b).trans (r b)⟩

theorem decodePacked (g : n+1 < k) {G H : Vector n} {c : Nat}
    (u : Packed M n G c) (v : Packed M n H c) (i : Fin (n+1)) :
    Same M (.set (sorts n i)) (G i) (H i) := by
  induction n generalizing c with
  | zero =>
    have l : i = 0 := Fin.ext (by omega)
    subst i
    exact Row.unique g u v
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e : (SortTy.set (axis n)).level+1 < k := by
        rw [SortTy.level,axisLevel]; exact g
      exact Row.unique e u.1 v.1
    · obtain ⟨b,w⟩ := existsPacked M (Nat.lt_of_succ_lt g) (small G)
      exact ih (Nat.lt_of_succ_lt g) w ((v.2 b).mp ((u.2 b).mpr w)) j

end Aperture.Names.Mixed.PackedTables
