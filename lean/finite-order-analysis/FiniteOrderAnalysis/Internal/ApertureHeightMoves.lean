import FiniteOrderAnalysis.Internal.ApertureHeightSafePivot

/-! A transported positive tag requires
two matches: its family and the actual newest lower-grade input.
A pin preserves that lower-grade input without exposing dummy slots. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

abbrev key (c : Hue vmax) := c

def skip : Nat → N → N
  | 0, i => i
  | n+1, i => (skip n i).succ

def Move (M : Henkin (vmax+3)) (r : Bool) (c : Hue vmax) : Link → N → N → Prop
  | .shift n, i, j => if r then Equal M i (skip n j) else Equal M j (skip n i)
  | .lift p m, i, j =>
    ((p = none ∨ p = some c.val) ∧ Equal M i .zero ∧ Equal M j .zero) ∨
    ∃ a b, Equal M i a.succ ∧ Equal M j b.succ ∧ Move M r c m a b

def See (M : Henkin (vmax+3)) (G : Store vmax) (c : Hue vmax) (i : N) (B : Nat) :=
  Row M (signature (vmax+3) (key c)) (G (key c)) i B

theorem seeEq {B : Nat} (e : Equal M i j) :
    See M G c i B ↔ See M G c j B := by
  let s := signature (vmax+3) (key c)
  have p : Test M .nat (fun t => See M G c t B) :=
    Form.row M (fits (key c)) (.old (.fixed (.set s) (G (key c)))) (.fresh _ _)
      (.old (.fixed (.set s) B))
  exact ⟨Test.subst numerals p e,Test.subst numerals p (Equal.symm (by omega) e)⟩

def Match (M : Henkin (vmax+3)) (G D : Store vmax) (m : Link) (r : Bool) :=
  ∀ c i j, Move M r c m i j → ∀ B, See M G c i B ↔ See M D c j B

structure Compat (M : Henkin (vmax+3)) (G D : Store vmax) (m : Link) (r : Bool) : Prop where
  fw : Match M G D m r
  bw : Match M D G m (!r)

theorem Compat.flip (p : Compat M G D m r) : Compat M D G m (!r) :=
  ⟨p.bw,by rw [Bool.not_not]; exact p.fw⟩

theorem Match.lift {p : Option Nat} {K B : Store vmax} (a : Match M G D m r)
    (l : Cons M G A H) (w : Cons M D B K)
    (v : ∀ c, (p = none ∨ p = some c.val) → A (key c) = B (key c)) :
    Match M H K (.lift p m) r := by
  intro c i j ij X
  rw [Move] at ij
  rcases ij with ⟨u,s,t⟩|⟨x,y,s,t,e⟩
  · rw [seeEq s,seeEq t]
    have y := (l (key c)).1
    rw [v c u] at y
    constructor
    · intro f; exact Row.retarget (fits _) (w (key c)).1 (Row.unique (fits _) y f)
    · intro f; exact Row.retarget (fits _) y (Row.unique (fits _) (w (key c)).1 f)
  · rw [seeEq s,seeEq t]
    exact ((l (key c)).2 x X).trans ((a _ _ _ e X).trans ((w (key c)).2 y X).symm)

theorem Compat.lift {K : Store vmax} (a : Compat M G D m r)
    (l : Cons M G A H) (w : Cons M D A K) : Compat M H K (.lift none m) r :=
  ⟨a.fw.lift l w (fun _ _ => rfl),a.bw.lift w l (fun _ _ => rfl)⟩

theorem Compat.pin {K B : Store vmax} (a : Compat M G D m r)
    (l : Cons M G A H) (w : Cons M D B K) (j : Fin (vmax+1))
    (u : A j.castSucc = B j.castSucc) :
    Compat M H K (.lift (some j.val) m) r := by
  have e (c : Hue vmax) (q : some j.val = none ∨ some j.val = some c.val) :
      A (key c) = B (key c) := by
    have eq : j.castSucc = c := Fin.ext (Option.some.inj (q.resolve_left (by simp)))
    rw [←eq]
    exact u
  exact ⟨a.fw.lift l w e,a.bw.lift w l (fun c q => (e c q).symm)⟩

theorem shift (n : Nat) (v : ∀ c i B, See M G c i B ↔ See M D c (skip n i) B) :
    Compat M G D (.shift n) false := by
  constructor
  · intro c i j e B
    exact (v c i B).trans (seeEq e).symm
  · intro c i j e B
    exact (seeEq e).trans (v c j B).symm

theorem stepShift (l : Cons M G A H) : Compat M G H (.shift 1) false :=
  shift 1 fun c i B => ((l (key c)).2 i B).symm

theorem self (M : Henkin (vmax+3)) (G : Store vmax) : Compat M G G (.shift 0) false :=
  shift 0 fun _ _ _ => Iff.rfl

theorem Match.selected (v : Match M G D m r) (e : Move M r c m i j)
    (t : ∀ n : Fin (vmax+1), c = n.succ → Move M r n.castSucc m .zero .zero) :
    Selected M G c i u → Selected M D c j u := by
  cases c using Fin.cases with
  | zero =>
    obtain ⟨X,x⟩ := reading M G i
    exact fun h => (((v _ _ _ e _).mp (x (0 : Hue vmax))) u).mpr ((x (0 : Hue vmax) u).mp h)
  | succ n =>
    rintro ⟨X,x,B,b,h⟩
    exact ⟨X,(v _ _ _ (t n rfl) _).mp x,B,(v _ _ _ e _).mp b,h⟩

end Aperture.Names.Mixed.Height
