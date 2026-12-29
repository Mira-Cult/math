import FiniteOrderAnalysis.Internal.ApertureTelescopeSafePivot
import FiniteOrderAnalysis.Internal.ApertureTelescopeLocal
namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {a : Data vmax}
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

def See (M : Henkin (vmax+4)) (G : Store vmax) (c : Hue vmax) (i : N) (B : Nat) :=
  Row M (sig vmax c) (G c) i B

theorem seeEq {B : Nat} (e : Equal M i j) :
    See M G c i B ↔ See M G c j B := by
  let s := sig vmax c
  have p : Test M .nat (fun t => See M G c t B) :=
    Form.row M (fitEnv c) (.old (.fixed (.set s) (G c))) (.fresh _ _)
      (.old (.fixed (.set s) B))
  exact ⟨Test.subst numerals p e,Test.subst numerals p (Equal.symm (by omega) e)⟩

def Match (M : Henkin (vmax+4)) (G D : Store vmax) (m : N) (r : Bool) :=
  ∀ c i j, Move M r c m i j → ∀ B, See M G c i B ↔ See M D c j B

structure Compat (M : Henkin (vmax+4)) (G D : Store vmax) (m : N) (r : Bool) : Prop where
  fw : Match M G D m r
  bw : Match M D G m (!r)

theorem Compat.flip (p : Compat M G D m r) : Compat M D G m (!r) :=
  ⟨p.bw,by rw [Bool.not_not]; exact p.fw⟩

theorem Match.lift {p : Option Nat} {K B : Store vmax} (a : Match M G D m r)
    (l : Cons M G A H) (w : Cons M D B K)
    (v : ∀ c, (p = none ∨ p = some c.val) → A c = B c) :
    Match M H K (liftNum M p m) r := by
  intro c i j ij X
  rcases moveLift ij with ⟨u,s,t⟩|⟨x,y,s,t,e⟩
  · rw [seeEq s,seeEq t]
    have y := (l c).1
    rw [v c u] at y
    constructor
    · intro f; exact Row.retarget (fitEnv _) (w c).1 (Row.unique (fitEnv _) y f)
    · intro f; exact Row.retarget (fitEnv _) y (Row.unique (fitEnv _) (w c).1 f)
  · rw [seeEq s,seeEq t]
    exact ((l c).2 x X).trans ((a _ _ _ e X).trans ((w c).2 y X).symm)

theorem Compat.lift {K : Store vmax} (a : Compat M G D m r)
    (l : Cons M G A H) (w : Cons M D A K) : Compat M H K (liftNum M none m) r :=
  ⟨a.fw.lift l w (fun _ _ => rfl),a.bw.lift w l (fun _ _ => rfl)⟩

theorem Compat.pin {K B : Store vmax} (a : Compat M G D m r)
    (l : Cons M G A H) (w : Cons M D B K) (j : Fin (vmax+1))
    (u : A j.castSucc = B j.castSucc) :
    Compat M H K (liftNum M (some j.val) m) r := by
  have e (c : Hue vmax) (q : some j.val = none ∨ some j.val = some c.val) :
      A c = B c := by
    have eq : j.castSucc = c := Fin.ext (Option.some.inj (q.resolve_left (by simp)))
    rw [←eq]
    exact u
  exact ⟨a.fw.lift l w e,a.bw.lift w l (fun c q => (e c q).symm)⟩

open Numerics.Colours (val val_eq model)
open Numerics (lit_add add_s add_zero)

theorem Compat.change {n : N} (e : val M m = val M n) (p : Compat M G D m r) :
    Compat M G D n r := by
  have q (b : Bool) (c : Hue vmax) (i j : N) (h : Move M b c n i j) :
      Move M b c m i j := by rw [Move,e]; exact h
  exact ⟨fun c i j h => p.fw _ _ _ (q _ c i j h),
    fun c i j h => p.bw _ _ _ (q _ c i j h)⟩

def Shifts (M : Henkin (vmax+4)) (G D : Store vmax) (n : N) :=
  ∀ c i B, See M G c i B ↔ See M D c (.add i n) B

theorem Shifts.compat (v : Shifts M G D z) :
    Compat M G D (shiftNum M z) false := by
  constructor
  · intro c i j e B
    exact (v c i B).trans (seeEq (moveShift e)).symm
  · intro c i j e B
    exact (seeEq (moveShift e)).trans (v c j B).symm

theorem Shifts.here (M : Henkin (vmax+4)) (G : Store vmax) : Shifts M G G .zero := by
  intro c i B
  apply seeEq
  apply val_eq.mp
  exact ((lit_add (model M) i .zero).trans (add_zero _)).symm

theorem Shifts.more (p : Shifts M T G z) (l : Cons M G A H) : Shifts M T H z.succ := by
  intro c i B
  refine ((p c i B).trans ((l c).2 (.add i z) B).symm).trans (seeEq ?_)
  apply val_eq.mp
  change Numerics.lit (model M) (.succ (.add i z)) = Numerics.lit (model M) (.add i z.succ)
  rw [Numerics.lit_next,lit_add,lit_add,Numerics.lit_next,add_s]

theorem stepShift (l : Cons M G A H) :
    Compat M G H (shiftNum M (.succ .zero)) false :=
  ((Shifts.here M G).more l).compat

theorem self (M : Henkin (vmax+4)) (G : Store vmax) :
    Compat M G G (shiftNum M .zero) false :=
  (Shifts.here M G).compat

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

end Aperture.Names.Mixed.Telescopic
