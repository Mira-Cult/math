import GradedClocks.Internal.ApertureOpenClose

/-! Numerical eigenvariables. A new numeral is prepended above all
old continuations; no copying or post hoc renaming of closures. -/
namespace Aperture.Bridge.OpenLK
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt andT Both J PRel)
open Z3Source

local infixr:67 " +: " => Frame.push
open Positive (All Ex exT)
variable {m n : Language} {a : Fm} {L K : List Fm} {w : m.World}
  {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env} {Δ : Frame m}

namespace Ports
variable {Γ : List Proper} {u t : Fm → Proper} {P Q : Fm → PRel}

def map (f : Fm → Fm) (h : ∀ a, t a = u (f a)) :
    {L : List Fm} → Ports Γ t L → Ports Γ u (L.map f)
  | _, .nil => .nil
  | _, .add (a := a) i e r => .add i (e.trans (congrArg some (h a))) (map f h r)

theorem mapped (f : Fm → Fm) (h : ∀ a, t a = u (f a)) (eq : ∀ a, P a = Q (f a))
    {x : Ports Γ t L} (ok : valid P ρ x) : valid Q ρ (x.map f h) := by
  induction x with
  | nil => trivial
  | @add a as i e r ih => exact ⟨eq a ▸ ok.1,ih ok.2⟩
end Ports

structure NumScope (m n : Language) where
  shape : n.home = N :: m.home
  enter : m.World → Nat → n.World
  ready : ∀ w g R ρ i, m.available w g R ρ →
    n.available (enter w i) g R (extend (.num i) ρ)
  type : ∀ a, m.ty a = n.ty (a.lift .nat 0)
  sem : ∀ w g R i a, m.sem w g R a = n.sem (enter w i) g R (a.lift .nat 0)
  allT : ∀ a, m.ty (.all .nat a) = fn N (n.ty a)
  allS : ∀ w g R a, m.sem w g R (.all .nat a) =
    All g (fun i => n.sem (enter w i) g R a)
  exT : ∀ a, m.ty (.ex .nat a) = Positive.exT (n.ty a)
  exS : ∀ w g R a, m.sem w g R (.ex .nat a) =
    Ex g R (fun i => n.sem (enter w i) g R a)

namespace NumScope
variable (e : NumScope m n)

def frame (Δ : Frame m) : Frame n where
  types := N :: Δ.types
  loc := fun | 0 => 0 | i+1 => Δ.loc i + 1
  valid := by
    intro i t h
    rw [e.shape] at h
    cases i with
    | zero => exact h
    | succ i => exact Δ.valid (i := i) h

theorem live (ok : Ready m w g R Δ ρ) (i : Nat) :
    Ready n (e.enter w i) g R (e.frame Δ) (extend (.num i) ρ) := by
  unfold Ready
  rw [show (fun j => extend (.num i) ρ ((e.frame Δ).loc j)) =
    extend (.num i) (fun j => ρ (Δ.loc j)) by funext j; cases j <;> rfl]
  exact e.ready _ _ _ _ _ ok

def above (l : Ls m Δ L) : Ls n (e.frame Δ) (L.map (Fm.lift .nat 0)) :=
  (l.map _ e.type).up N

def below (k : Rs m Δ K) : Rs n (e.frame Δ) (K.map (Fm.lift .nat 0)) :=
  (k.map (Fm.lift .nat 0) (fun a => congrArg (fun t => fn t N) (e.type a))).up N

theorem earlier {l : Ls m Δ L} (h : Ports.valid (m.sem w g R) ρ l) (i : Nat) :
    Ports.valid (n.sem (e.enter w i) g R) (extend (.num i) ρ) (e.above l) :=
  Ports.later (Ports.mapped _ _ (e.sem w g R i) h) _ _

theorem later {k : Rs m Δ K} (h : Ports.valid (m.neg w g R) ρ k) (i : Nat) :
    Ports.valid (n.neg (e.enter w i) g R) (extend (.num i) ρ) (e.below k) :=
  Ports.later (Ports.mapped _ _
    (fun a => congrArg (fun x => Arr g x R) (e.sem w g R i a)) h) _ _

def universality (s : Stable n a)
    (d : Proof n (L.map (Fm.lift .nat 0)) (a :: K.map (Fm.lift .nat 0))) :
    Proof m L (.all .nat a::K) where
  term := fun Δ l k => .bind
    (.lam (realize s d (e.frame Δ) (e.above l) (e.below k.tail))) (.call (k.top+1) 0)
  typed := by
    intro Δ l k
    have f := k.typed
    unfold Language.dual at f
    rw [e.allT] at f
    exact .bind (.lam (realizeTyped s d (e.frame Δ) (e.above l) (e.below k.tail)))
      (.call (a := fn N (n.ty a)) f rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := realize s d (e.frame Δ) (e.above l) (e.below k.tail)
    have hf : m.sem w g R (.all .nat a) (.clos body ρ) := by
      rw [e.allS]
      intro i
      obtain ⟨v,hv,good⟩ := realizeSound s d (e.frame Δ) (e.above l) (e.below k.tail)
        g R (e.enter w i) _ (e.live ok i) (e.earlier hl i) (e.later (Ports.rest hk) i)
      exact ⟨v,.beta hv,good⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

def unpack
    (d : Proof n (a :: L.map (Fm.lift .nat 0)) (K.map (Fm.lift .nat 0))) :
    Proof m (.ex .nat a::L) K where
  term := fun Δ l k => .bind
    (.lam (.lam (d.term (n.ty a +: e.frame Δ) (.add 0 rfl ((e.above l.tail).up _))
      ((e.below k).up _)))) (.call (l.top+1) 0)
  typed := by
    intro Δ l k
    have f := l.typed
    rw [e.exT] at f
    exact .bind
      (.lam (.lam (d.typed (n.ty a +: e.frame Δ) (.add 0 rfl ((e.above l.tail).up _))
        ((e.below k).up _)))) (.call (a := fn N (n.dual a)) f rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := d.term (n.ty a +: e.frame Δ) (.add 0 rfl ((e.above l.tail).up _))
      ((e.below k).up _)
    have hf : All g (fun i => n.neg (e.enter w i) g R a) (.clos (.lam body) ρ) := by
      intro i
      refine ⟨_,.beta .lam,?_⟩
      intro x hx
      obtain ⟨z,hz,valid⟩ := d.sound (n.ty a +: e.frame Δ)
        (.add 0 rfl ((e.above l.tail).up _)) ((e.below k).up _) g R (e.enter w i)
        (extend x (extend (.num i) ρ)) (pushReady (e.live ok i) _ _)
        ⟨hx,Ports.later (e.earlier (Ports.rest hl) i) _ _⟩ (Ports.later (e.later hk i) _ _)
      exact ⟨z,.beta hz,valid⟩
    have call := Ports.good hl
    rw [e.exS] at call
    obtain ⟨z,hz,valid⟩ := call _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

variable {M : Ctx → Language} {c : Ctx}

def allR (u : NumScope (M c) (M (c.push .nat))) (a : Fm) (side : Seq)
    (s : a.wf (c.push .nat) = true → Stable (M (c.push .nat)) a) :
    UniversalR M c .nat a side :=
  fun h d => u.universality (L := side.ant) (K := side.suc)
    (s ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2) d

def exL (u : NumScope (M c) (M (c.push .nat))) (a : Fm) (side : Seq) :
    ExistsL M c .nat a side :=
  fun _ d => u.unpack (a := a) (L := side.ant) (K := side.suc) d

end NumScope
end Aperture.Bridge.OpenLK
