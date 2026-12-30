import FiniteOrderAnalysis.Internal.ApertureDiagramShape

/-! Natural-parameter definitions in an arbitrary diagram. No formula
is introduced as an axiom: the outer constructor laws combine scoped
definitions; the next file recovers induction and comprehension. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram

variable {n k : Nat} {M : Henkin k}

def tail (z : Terms (n+1)) : Terms n := fun i => z i.succ

def env : {n : Nat} → Terms n → Assign.Map
  | 0, _ => Assign.embed Ren.idMap
  | _+1, xs => Assign.comp (Assign.pick 0 (.num (xs 0))) (Assign.up (env (tail xs)) .nat)

theorem envPush (x : NumTm) (xs : Terms n) :
    env (terms x xs) = Assign.comp (Assign.pick 0 (.num x)) (Assign.up (env xs) .nat) := by
  have h : tail (terms x xs) = xs := by funext i; rfl
  rw [env,h]; rfl

theorem envOpen (x : NumTm) (xs : Terms n) (a : Fm) :
    Assign.fm (env (terms x xs)) a =
      fill 0 x (Assign.fm (Assign.up (env xs) .nat) a) := by
  rw [envPush,Assign.fm_comp,Assign.fm_pick (show (Tm.num x).ty = .nat from rfl)]
  rfl

theorem envLater (x : NumTm) (xs : Terms n) (y : NumTm) :
    Assign.num (env (terms x xs)).nv (y.lift 0) = Assign.num (env xs).nv y := by
  rw [envPush,Assign.num_comp]
  change Assign.num _ (Assign.num (Assign.raised (env xs).nv) (y.lift 0)) = _
  rw [Assign.num_shift,Assign.num_pick,Assign.num_strip]

theorem unfoldTerms (xs : Terms (n+1)) : xs = terms (xs 0) (tail xs) := by
  funext i; cases i using Fin.cases <;> rfl

theorem envVar (xs : Terms n) (i : Fin n) : (env xs).nv i = xs i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n h =>
    rw [unfoldTerms xs,envPush]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Assign.num (Assign.pick 0 (.num (xs 0))).nv
        (((env (tail xs)).nv i).lift 0) = xs i.succ
      rw [Assign.num_pick,Assign.num_strip,h]
      rfl

theorem envOld (xs : Terms n) (x : NumTm) : Assign.num (env xs).nv (shift n x) = x := by
  induction n with
  | zero => rw [env,Assign.num_embed,Ren.id_num]; rfl
  | succ n ih => rw [unfoldTerms xs,shift,envLater,ih]

def Computed (n : Nat) (P : Terms n → NumTm) :=
  ∃ t : NumTm, ∀ xs : Terms n, Assign.num (env xs).nv t = P xs

theorem Computed.var (i : Fin n) : Computed n (fun xs => xs i) :=
  ⟨.var i,fun xs => envVar xs i⟩

theorem Computed.param (x : NumTm) : Computed n (fun _ => x) :=
  ⟨shift n x,fun xs => envOld xs x⟩

variable {f q : Terms n → NumTm}
theorem Computed.next (a : Computed n f) : Computed n (fun xs => (f xs).succ) := by
  obtain ⟨x,h⟩ := a
  exact ⟨x.succ,by intro xs; rw [Assign.num,h]⟩

theorem Computed.add (a : Computed n f) (b : Computed n q) :
    Computed n (fun xs => .add (f xs) (q xs)) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,l⟩ := b
  exact ⟨.add x y,by intro xs; rw [Assign.num,h,l]⟩

theorem Computed.mul (a : Computed n f) (b : Computed n q) :
    Computed n (fun xs => .mul (f xs) (q xs)) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,l⟩ := b
  exact ⟨.mul x y,by intro xs; rw [Assign.num,h,l]⟩

def Defined (M : Henkin k) (n : Nat) (P : Terms n → Prop) :=
  ∃ a : Fm, Shape k a ∧ ∀ xs : Terms n, M.truth (Assign.fm (env xs) a) ↔ P xs

abbrev Equal (M : Henkin k) (x y : NumTm) := M.truth (.eqN x y)

namespace Defined
variable {P Q : Terms n → Prop}

theorem eq (M : Henkin k) (g : 2 ≤ k) (a : Computed n f) (b : Computed n q) :
    Defined M n (fun xs => Equal M (f xs) (q xs)) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,l⟩ := b
  exact ⟨.eqN x y,⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) g,rfl,rfl⟩,
    by intro xs; simp only [Fm.eqN,Assign.fm,Assign.tm,h,l,Equal]⟩

theorem neg (a : Defined M n P) : Defined M n (fun xs => ¬P xs) := by
  obtain ⟨x,b,t⟩ := a
  exact ⟨.neg x,b,fun xs => Says.neg (x := Assign.fm (env xs) x)
    (fun _ => t xs) (Shape.ready (x := .neg _) (b.assign _))⟩

theorem both (a : Defined M n P) (b : Defined M n Q) :
    Defined M n (fun xs => P xs ∧ Q xs) := by
  obtain ⟨x,s,t⟩ := a
  obtain ⟨y,w,u⟩ := b
  refine ⟨.and x y,⟨s,w⟩,fun xs => ?_⟩
  exact Says.conj (x := Assign.fm (env xs) x) (y := Assign.fm (env xs) y)
    (fun _ => t xs) (fun _ => u xs) (Shape.ready ⟨s.assign _,w.assign _⟩)

theorem arrow (a : Defined M n P) (b : Defined M n Q) :
    Defined M n (fun xs => P xs → Q xs) := by
  obtain ⟨x,s,t⟩ := a
  obtain ⟨y,w,u⟩ := b
  refine ⟨.imp x y,⟨s,w⟩,fun xs => ?_⟩
  exact Says.arr (x := Assign.fm (env xs) x) (y := Assign.fm (env xs) y)
    (fun _ => t xs) (fun _ => u xs) (Shape.ready ⟨s.assign _,w.assign _⟩)

theorem every (g : 2 ≤ k) {F : NumTm → Terms n → Prop}
    (a : Defined M (n+1) (fun xs => F (xs 0) (tail xs))) :
    Defined M n (fun xs => ∀ z, F z xs) := by
  obtain ⟨x,s,t⟩ := a
  have d : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
  refine ⟨.all .nat x,⟨d,s⟩,fun xs => ?_⟩
  refine Says.everyN (x := Assign.fm (Assign.up (env xs) .nat) x) (F := fun z => F z xs)
    (fun z _ => ?_) (Shape.ready ⟨d,s.assign _⟩)
  rw [← show _ = Fm.subst .nat 0 (.num z) _ from envOpen z xs x]
  exact t (terms z xs)

theorem someN (g : 2 ≤ k) {F : NumTm → Terms n → Prop}
    (a : Defined M (n+1) (fun xs => F (xs 0) (tail xs))) :
    Defined M n (fun xs => ∃ z, F z xs) := by
  obtain ⟨x,s,t⟩ := a
  have d : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
  refine ⟨.ex .nat x,⟨d,s⟩,fun xs => ?_⟩
  refine Says.someN (x := Assign.fm (Assign.up (env xs) .nat) x) (F := fun z => F z xs)
    (fun z _ => ?_) (Shape.ready ⟨d,s.assign _⟩)
  rw [← show _ = Fm.subst .nat 0 (.num z) _ from envOpen z xs x]
  exact t (terms z xs)

end Defined
end Aperture.Names

