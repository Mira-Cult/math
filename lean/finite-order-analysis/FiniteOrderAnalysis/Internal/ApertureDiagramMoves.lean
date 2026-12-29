import FiniteOrderAnalysis.Internal.ApertureDiagramSafePivot

/-! Logical links on *model* indices. A transported class tag requires
two matches: its family and the actual newest real. A pin lets the
real through while dropping the dummy class. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram
variable {M : Henkin 3} {o : Ops} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store} {d h s t z : Nat} {i j u f l x : N} {r c : Bool} {m : Link}

def key (c : Bool) : Keys 3 := if c then 1 else 0

def skip : Nat → N → N
  | 0, i => i
  | n+1, i => (skip n i).succ

def Move (M : Henkin 3) (r c : Bool) : Link → N → N → Prop
  | .shift n, i, j => if r then Equal M i (skip n j) else Equal M j (skip n i)
  | .lift p m, i, j =>
    ((p && c) = false ∧ Equal M i .zero ∧ Equal M j .zero) ∨
    ∃ a b, Equal M i a.succ ∧ Equal M j b.succ ∧ Move M r c m a b
  | .wrongPin m, i, j =>
    (c = true ∧ Equal M i .zero ∧ Equal M j .zero) ∨
    ∃ a b, Equal M i a.succ ∧ Equal M j b.succ ∧ Move M r c m a b

def See (M : Henkin 3) (G : Store) (c : Bool) (i : N) (B : Nat) :=
  Row M (signature 3 (key c)) (G (key c)) i B

theorem seeEq {B : Nat} (e : Equal M i j) :
    See M G c i B ↔ See M G c j B := by
  let s := signature 3 (key c)
  have p : Test M .nat (fun t => See M G c t B) :=
    Form.row M (fits (key c)) (.old (.fixed (.set s) (G (key c)))) (.fresh _ _)
      (.old (.fixed (.set s) B))
  exact ⟨Test.subst (by decide) p e,Test.subst (by decide) p (Equal.symm (by decide) e)⟩

def Match (M : Henkin 3) (G D : Store) (m : Link) (r : Bool) :=
  ∀ c i j, Move M r c m i j → ∀ B, See M G c i B ↔ See M D c j B

structure Compat (M : Henkin 3) (G D : Store) (m : Link) (r : Bool) : Prop where
  fw : Match M G D m r
  bw : Match M D G m (!r)

theorem Compat.flip (p : Compat M G D m r) : Compat M D G m (!r) :=
  ⟨p.bw,by rw [Bool.not_not]; exact p.fw⟩

theorem Match.lift {p : Bool} {K B : Store} (a : Match M G D m r)
    (l : Cons M G A H) (w : Cons M D B K)
    (v : ∀ c, (p && c) = false → A (key c) = B (key c)) :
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

theorem Compat.lift {K : Store} (a : Compat M G D m r)
    (l : Cons M G A H) (w : Cons M D A K) : Compat M H K (.lift false m) r :=
  ⟨a.fw.lift l w (fun _ _ => rfl),a.bw.lift w l (fun _ _ => rfl)⟩

theorem Compat.pin {K B : Store} (a : Compat M G D m r)
    (l : Cons M G A H) (w : Cons M D B K) (u : A 0 = B 0) :
    Compat M H K (.lift true m) r := by
  have e (c : Bool) (q : (true && c) = false) : A (key c) = B (key c) := by
    cases c
    · exact u
    · contradiction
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

theorem self (M : Henkin 3) (G : Store) : Compat M G G (.shift 0) false :=
  shift 0 fun _ _ _ => Iff.rfl

theorem Match.selected (v : Match M G D m r) (e : Move M r c m i j)
    (t : c = true → Move M r false m .zero .zero) :
    Selected M G c i u → Selected M D c j u := by
  cases c
  · obtain ⟨X,x⟩ := reading M G i
    exact fun h => (((v _ _ _ e _).mp (x 0)) u).mpr ((x 0 u).mp h)
  · rintro ⟨X,x,B,b,h⟩
    exact ⟨X,(v _ _ _ (t rfl) _).mp x,B,(v _ _ _ e _).mp b,h⟩

end Aperture.Names.Mixed.Board
