import GradedClocks.Internal.ApertureTierAliases
import GradedClocks.Internal.ApertureTierTame

/-! A value of a positive universal is opened at its named argument,
then applied to the two actual methods in the current environment. -/
namespace Aperture.Tier.Source
open Z3Source
open Pure.Oracle (E Data IsValue Run)
open Aperture.Pure (extend)
open Tame (Check)
open Descent

theorem specialized (j i : Nat) (a : Ty) :
    inst j 0 (Alias.long j i) (methods j 0 a) =
      methods j i (inst j 0 (Alias.long j i) a) := by
  rw [Alias.resolved j,Alias.resolved j]
  simp only [methods,fn,rename,(natural j).st,(natural j).gd]
  simp [Alias.replace]

variable {Γ : List Ty} {ρ : Pure.Oracle.Env} {r j i f s d : Nat} {a : Ty}
  {g : Stream} {R : PRel} {v : Assignment} {u : Fm}

def openName {m : E} (i : Nat) (hj : j ≤ r) (w : IsValue m)
    (p : Check r Γ m (allT j a)) :
    Check r Γ m (methods j i (inst j 0 (Alias.long j i) a)) := by
  rw [← specialized]
  exact .named i hj w p

def use (f s d : Nat) : E :=
  .bind (.ret f) (.bind (.call 0 (s+1)) (.call 0 (d+2)))

def useTyped (hj : j ≤ r) (p : Γ[f]? = some (allT j a))
    (x : Γ[s]? = some (stT j i)) (y : Γ[d]? = some (gdT j i)) :
    Check r Γ (use f s d) (inst j 0 (Alias.long j i) a) :=
  .bind (openName i hj trivial (.ret p))
    (.bind (a := fn (gdT j i) _) (.call (a := stT j i) rfl x)
      (.call (a := gdT j i) rfl y))

theorem useSound {X : Family j} {P : Family j → PRel} (p : Every g R j P (ρ f))
    (x : St g R j X (ρ s)) (y : Gd g R j X (ρ d)) :
    Comp g (P X) (.run (use f s d) ρ) := by
  obtain ⟨b,hb,mb⟩ := p X _ x
  obtain ⟨a,ha,ma⟩ := mb _ y
  exact ⟨a,.bind .ret (.bind (.call hb) (.call ha)),ma⟩

def atSet (t : SortTy) (hj : t.level ≤ r)
    (p : Γ[f]? = some (ty (.all (.set t) u)))
    (x : Γ[s]? = some (stT t.level i)) (y : Γ[d]? = some (gdT t.level i)) :
    Check r Γ (use f s d) (ty (Fm.subst (.set t) 0 (.setVar t i) u)) := by
  rw [atName]
  exact useTyped hj p x y

theorem atSetSound (t : SortTy)
    (p : sem g R (.all (.set t) u) v (ρ f))
    (x : St g R t.level (v.sets t.level i) (ρ s))
    (y : Gd g R t.level (v.sets t.level i) (ρ d)) :
    Comp g (sem g R (Fm.subst (.set t) 0 (.setVar t i) u) v) (.run (use f s d) ρ) := by
  rw [atValue]
  exact useSound (P := fun X => sem g R u (v.set t.level X)) p x y


/-- A proof in the left premise consumes the actual specialized value. -/
def left (f s d : Nat) (body : E) := E.bind (use f s d) body

def leftTyped (t : SortTy) (hj : t.level ≤ r)
    (p : Γ[f]? = some (ty (.all (.set t) u)))
    (x : Γ[s]? = some (stT t.level i)) (y : Γ[d]? = some (gdT t.level i))
    {body : E} (h : Check r (ty (Fm.subst (.set t) 0 (.setVar t i) u)::Γ) body N) :
    Check r Γ (left f s d body) N := .bind (atSet t hj p x y) h

theorem leftSound (t : SortTy)
    (p : sem g R (.all (.set t) u) v (ρ f))
    (x : St g R t.level (v.sets t.level i) (ρ s))
    (y : Gd g R t.level (v.sets t.level i) (ρ d))
    {body : E} (h : ∀ z, sem g R (Fm.subst (.set t) 0 (.setVar t i) u) v z →
      Comp g R (.run body (extend z ρ))) : Comp g R (.run (left f s d body) ρ) := by
  obtain ⟨z,hz,mz⟩ := atSetSound t p x y
  obtain ⟨w,hw,mw⟩ := h z mz
  exact ⟨w,.bind hz hw,mw⟩

def package (b s d : Nat) := E.lam (.bind (use 0 (s+1) (d+1)) (.call 0 (b+2)))

def packageTyped (t : SortTy) (hj : t.level ≤ r)
    (p : Γ[f]? = some (ty (Fm.subst (.set t) 0 (.setVar t i) u)))
    (x : Γ[s]? = some (stT t.level i)) (y : Γ[d]? = some (gdT t.level i)) :
    Check r Γ (package f s d) (ty (.ex (.set t) u)) := by
  rw [atName] at p
  have h := useTyped (Γ := (allT t.level (fn (ty u) N))::Γ)
    (a := fn (ty u) N) (f := 0) (s := s+1) (d := d+1) (i := i) hj rfl x y
  rw [Scan.instArr] at h
  have n : inst t.level 0 (Alias.long t.level i) N = N := by rw [Alias.resolved]; rfl
  rw [n] at h
  exact .lam (.bind h (.call (a := inst t.level 0 (Alias.long t.level i) (ty u)) rfl p))

theorem packageSound (t : SortTy)
    (p : sem g R (Fm.subst (.set t) 0 (.setVar t i) u) v (ρ f))
    (x : St g R t.level (v.sets t.level i) (ρ s))
    (y : Gd g R t.level (v.sets t.level i) (ρ d)) :
    Comp g (sem g R (.ex (.set t) u) v) (.run (package f s d) ρ) := by
  rw [atValue] at p
  refine ⟨_,.lam,?_⟩
  intro k hk
  obtain ⟨z,hz,mz⟩ := useSound (ρ := extend k ρ) (f := 0) (s := s+1) (d := d+1)
    (P := fun X => Arr g (sem g R u (v.set t.level X)) R) hk x y
  obtain ⟨w,hw,mw⟩ := mz _ p
  exact ⟨w,.beta (.bind hz (.call hw)),mw⟩

/-- The right premise gets this actual continuation at the instantiated
formula, rather than a certificate whose existence is assumed. -/
def right (k s d : Nat) := E.lam (.bind (package 0 (s+1) (d+1)) (.call (k+2) 0))

def rightTyped (t : SortTy) (hj : t.level ≤ r)
    (p : Γ[f]? = some (fn (ty (.ex (.set t) u)) N))
    (x : Γ[s]? = some (stT t.level i)) (y : Γ[d]? = some (gdT t.level i)) :
    Check r Γ (right f s d) (fn (ty (Fm.subst (.set t) 0 (.setVar t i) u)) N) :=
  .lam (.bind (packageTyped (u := u) (f := 0) (s := s+1) (d := d+1) (i := i) t hj rfl x y)
    (.call (a := ty (.ex (.set t) u)) p rfl))

theorem rightSound (t : SortTy)
    (p : Arr g (sem g R (.ex (.set t) u) v) R (ρ f))
    (x : St g R t.level (v.sets t.level i) (ρ s))
    (y : Gd g R t.level (v.sets t.level i) (ρ d)) :
    Comp g (Arr g (sem g R (Fm.subst (.set t) 0 (.setVar t i) u) v) R)
      (.run (right f s d) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro z hz
  obtain ⟨t',ht,mt⟩ := packageSound (ρ := extend z ρ) (f := 0) (s := s+1) (d := d+1)
    (u := u) (i := i) t hz x y
  obtain ⟨w,hw,mw⟩ := p t' mt
  exact ⟨w,.beta (.bind ht (.call hw)),mw⟩

end Aperture.Tier.Source
