import Stair28.Zipper

namespace Stair28
open TMLib.Generic
open Geometry (LR)

/-- Left-facing syntax: `l` includes the scanned cell; `r` starts at h+1. -/
def LAt (q : State) (h : Int) (l r : List Ink) : Z :=
  ⟨q, h, l.tail, get l 0 :: r⟩

@[simp] theorem lat_cons (q h x l r) : LAt q h (x::l) r = ⟨q,h,l,x::r⟩ := rfl
@[simp] theorem lat_nil (q h r) : LAt q h [] r = ⟨q,h,[],G::r⟩ := rfl

namespace Path

theorem one_R {q q' : State} {h : Int} {l r : List Ink} {x w : Ink} {m : Bool}
    (arm : trans q x = a w .right q' m) :
    Path ⟨q,h,l,x::r⟩ [m] ⟨q',h+1,w::l,r⟩ :=
  .cons arm (Or.inl (List.cons_ne_nil _ _)) (.done _)

theorem one_L {q q' : State} {h : Int} {l r : List Ink} {x w : Ink} {m : Bool}
    (arm : trans q x = a w .left q' m) :
    Path (LAt q h (x::l) r) [m] (LAt q' (h-1) l (w::r)) :=
  .cons arm (Or.inl (List.cons_ne_nil _ _)) (.done _)

theorem then_R {q q' : State} {h : Int} {l r : List Ink}
    {x w : Ink} {m : Bool} {σ : List Bool} {out : Z}
    (arm : trans q x = a w .right q' m)
    (p : Path ⟨q',h+1,w::l,r⟩ σ out) :
    Path ⟨q,h,l,x::r⟩ (m::σ) out :=
  .cons arm (Or.inl (List.cons_ne_nil _ _)) p

theorem then_L {q q' : State} {h : Int} {l r : List Ink}
    {x w : Ink} {m : Bool} {σ : List Bool} {out : Z}
    (arm : trans q x = a w .left q' m)
    (p : Path (LAt q' (h-1) l (w::r)) σ out) :
    Path (LAt q h (x::l) r) (m::σ) out :=
  .cons arm (Or.inl (List.cons_ne_nil _ _)) p

/-- An exact rightward single-state sweep, with the real rewritten word behind
the head. No tape-extensionality or arithmetic semantics is a hypothesis. -/
theorem scanR (q : State) (f : Ink → Ink) (xs rs ls : List Ink) (h : Int)
    (ok : ∀ x ∈ xs, trans q x = a (f x) .right q false) :
    Path ⟨q,h,ls,xs++rs⟩ (List.replicate xs.length false)
      ⟨q,h+(xs.length : Int),(xs.map f).reverse++ls,rs⟩ := by
  induction xs generalizing h ls with
  | nil => simpa using Path.done ⟨q,h,ls,rs⟩
  | cons x xs ih =>
    have hh : h+1+(xs.length : Int)=h+((x::xs).length : Int) := by simp; omega
    have rest := ih (f x :: ls) (h+1) (fun y hy => ok y (List.mem_cons_of_mem x hy))
    have hx := ok x (by simp)
    have step := then_R hx rest
    simpa [hh, List.replicate_succ, List.reverse_cons, List.append_assoc] using step

/-- A leftward sweep with the same all-width native guarantee. -/
theorem scanL (q : State) (f : Ink → Ink) (xs ls rs : List Ink) (h : Int)
    (ok : ∀ x ∈ xs, trans q x = a (f x) .left q false) :
    Path (LAt q h (xs++ls) rs) (List.replicate xs.length false)
      (LAt q (h-(xs.length : Int)) ls ((xs.map f).reverse++rs)) := by
  induction xs generalizing h rs with
  | nil => simpa using Path.done (LAt q h ls rs)
  | cons x xs ih =>
    have hh : h-1-(xs.length : Int)=h-((x::xs).length : Int) := by simp; omega
    have rest := ih (f x :: rs) (h-1) (fun y hy => ok y (List.mem_cons_of_mem x hy))
    have hx := ok x (by simp)
    have step := then_L hx rest
    simpa [hh, List.replicate_succ, List.reverse_cons, List.append_assoc] using step

theorem constant (x y : Ink) (n : Nat) : (List.replicate n x).map (fun _ => y) =
    List.replicate n y := by simp

end Path

/-- Exact true blank founder. The sole marked pre-configuration is tick 1.
Settled at -2 with three real P and therefore two zero digits. -/
theorem cold_path :
    Path Z.blank [false,true,false,false,false,false,false,false]
      ⟨FETCH,-2,[],[G,P,P,P]⟩ :=
  .cons rfl (Or.inr (Or.inr ⟨rfl,rfl⟩))
    (.cons rfl (Or.inr (Or.inl rfl))
      (.cons rfl (Or.inl (List.cons_ne_nil _ _))
        (.cons rfl (Or.inl (List.cons_ne_nil _ _))
          (.cons rfl (Or.inl (List.cons_ne_nil _ _))
            (.cons rfl (Or.inl (List.cons_ne_nil _ _))
              (.cons rfl (Or.inl (List.cons_ne_nil _ _))
                (.cons rfl (Or.inl (List.cons_ne_nil _ _)) (.done _))))))))

theorem cold_advance :
    machine.run 8 = (Z.mk FETCH (-2) [] [G,P,P,P]).view := by
  have h := cold_path.advance
  rw [Z.blank_view] at h
  exact h

end Stair28
