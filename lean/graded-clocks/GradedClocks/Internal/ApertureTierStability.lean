import GradedClocks.Internal.ApertureTierEnter

/-! Uniform double-negation elimination. A positive universal consumes
both of its actual method slots before stabilizing the specialized body.
The closure keeps its arbitrary older frame. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)

structure Numeric where
  mem : ∀ (c : Ctx) (t : NumTm) (i : Nat), t.wf c = true →
    i < c.depth .real → Stable c (.memN t i)
  all : ∀ c : Ctx, c.allows .nat = true → ∀ a,
    Stable (c.push .nat) a → Stable c (.all .nat a)

namespace Stabilize
variable {Γ : List Ty} {g : Stream} {R P Q : PRel} {ρ : Pure.Oracle.Env}
  {a b u : Ty} {r i j : Nat} {child get : E}

/-- The neutralizer is in physical slot i. Both the one-argument
and the two-method cases use exactly this continuation. -/
def applyAt (i : Nat) (child get : E) : E :=
  .bind child (.bind (.lam (.bind (.lam (.bind get (.call 2 0))) (.call (i+3) 0)))
    (.call 1 0))

def step (child : E) : E := .lam (.lam (applyAt 1 child (.call 0 3)))
def every (child : E) : E := .lam (.lam (.lam (applyAt 2 child (use 0 4 3))))

def applyTyped (hh : Γ[i]? = some (jt u)) (hc : Check r Γ child (sty b))
    (hg : Check r (u :: fn b N :: sty b :: Γ) get b) :
    Check r Γ (applyAt i child get) b :=
  .bind hc (.bind (a := jt b)
    (.lam (.bind (a := fn u N) (.lam (.bind hg (.call (a := b) rfl rfl)))
      (.call (a := fn u N) hh rfl))) (.call (a := jt b) rfl rfl))

def stepTyped (hc : Check r (a :: jt (fn a b) :: Γ) child (sty b)) :
    Check r Γ (step child) (sty (fn a b)) :=
  .lam (.lam (applyTyped (u := fn a b) rfl hc (.call (a := a) rfl rfl)))

def openFresh {m : E} (hj : j ≤ r) (w : IsValue m)
    (d : Check r Γ m (rename (bump j) (.all j u))) : Check r Γ m u := by
  rw [rename] at d
  have z := Check.named 0 hj w d
  rw [Alias.resolved j,(Alias.cancels j).mapped] at z
  exact z

def everyTyped (hj : j ≤ r)
    (hc : Check r (gdT j 0 :: stT j 0 :: rename (bump j) (jt (allT j b)) ::
      Γ.map (rename (bump j))) child (sty b)) :
    Check r Γ (every child) (sty (allT j b)) :=
  .lam (.gen trivial (.lam (.lam (applyTyped (u := rename (bump j) (allT j b)) rfl hc
    (.bind (a := methods j 0 b)
      (openFresh (u := methods j 0 b) hj trivial (.ret rfl))
      (.bind (a := fn (gdT j 0) b) (.call (a := stT j 0) rfl rfl)
        (.call (a := gdT j 0) rfl rfl)))))))


theorem applySound (hh : J g R P (ρ i))
    (hc : Comp g (Stab g R Q) (.run child ρ))
    (hget : ∀ t k f, P f → Comp g Q (.run get (extend f (extend k (extend t ρ))))) :
    Comp g Q (.run (applyAt i child get) ρ) := by
  obtain ⟨t,rt,ht⟩ := hc
  have converted : J g R Q (.clos
      (.bind (.lam (.bind get (.call 2 0))) (.call (i+3) 0)) (extend t ρ)) := by
    intro k hk
    have cont : Arr g P R (.clos (.bind get (.call 2 0)) (extend k (extend t ρ))) := by
      intro f hf
      obtain ⟨y,ry,hy⟩ := hget t k f hf
      obtain ⟨r,rr,ok⟩ := hk y hy
      exact ⟨r,.beta (.bind ry (.call rr)),ok⟩
    obtain ⟨r,rr,ok⟩ := hh _ cont
    exact ⟨r,.beta (.bind .lam (.call rr)),ok⟩
  obtain ⟨y,ry,hy⟩ := ht _ converted
  exact ⟨y,.bind rt (.bind .lam (.call ry)),hy⟩

theorem arrowSound
    (hc : ∀ h x, J g R (Arr g P Q) h → P x →
      Comp g (Stab g R Q) (.run child (extend x (extend h ρ)))) :
    Comp g (Stab g R (Arr g P Q)) (.run (step child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro x hx
  obtain ⟨y,ry,hy⟩ := applySound (i := 1) (ρ := extend x (extend h ρ)) (get := .call 0 3)
    hh (hc h x hh hx) (by
      intro _ _ f hf
      obtain ⟨z,rz,hz⟩ := hf x hx
      exact ⟨z,.call rz,hz⟩)
  exact ⟨y,.beta ry,hy⟩

theorem allSound {A : Nat → PRel}
    (hc : ∀ h n, J g R (All g A) h →
      Comp g (Stab g R (A n)) (.run child (extend (.num n) (extend h ρ)))) :
    Comp g (Stab g R (All g A)) (.run (step child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro n
  obtain ⟨y,ry,hy⟩ := applySound (i := 1) (ρ := extend (.num n) (extend h ρ)) (get := .call 0 3)
    hh (hc h n hh) (by
      intro _ _ f hf
      obtain ⟨z,rz,hz⟩ := hf n
      exact ⟨z,.call rz,hz⟩)
  exact ⟨y,.beta ry,hy⟩

theorem everySound {A : Family j → PRel}
    (hc : ∀ h X s d, J g R (Every g R j A) h →
      St g R j X s → Gd g R j X d →
      Comp g (Stab g R (A X)) (.run child (extend d (extend s (extend h ρ))))) :
    Comp g (Stab g R (Every g R j A)) (.run (every child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro X s hs
  refine ⟨_,.beta .lam,?_⟩
  intro d hd
  obtain ⟨y,ry,hy⟩ := applySound (i := 2) (ρ := extend d (extend s (extend h ρ)))
    (get := use 0 4 3) hh (hc h X s d hh hs hd) (by
      intro t k f hf
      exact useSound (P := A) (X := X) hf hs hd)
  exact ⟨y,.beta ry,hy⟩

def bottom : E := .lam (.bind (.lam (.ret 0)) (.call 1 0))
def bottomTyped (Γ) : Check r Γ bottom (sty N) :=
  .lam (.bind (a := fn N N) (.lam (.ret rfl)) (.call (a := fn N N) rfl rfl))

theorem bottomSound (g R ρ) : Comp g (Stab g R R) (.run bottom ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  have id : Arr g R R (.clos (.ret 0) (extend h ρ)) := fun x hx => ⟨x,.beta .ret,hx⟩
  obtain ⟨r,hr,ok⟩ := hh _ id
  exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩

def join : E := .lam (.lam (.bind (.lam (.call 0 1)) (.call 2 0)))
def joinTyped (Γ a) : Check r Γ join (sty (jt a)) :=
  .lam (.lam (.bind (a := fn (jt a) N) (.lam (.call (a := fn a N) rfl rfl))
    (.call (a := fn (jt a) N) rfl rfl)))

theorem joinSound (g R P ρ) : Comp g (Stab g R (J g R P)) (.run join ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  have eval : Arr g (J g R P) R (.clos (.call 0 1) (extend k (extend h ρ))) := by
    intro p hp
    obtain ⟨r,hr,ok⟩ := hp _ hk
    exact ⟨r,.beta (.call hr),ok⟩
  obtain ⟨r,hr,ok⟩ := hh _ eval
  exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩

-- Atom, Both and Ex all reuse these negative shapes.
theorem atomSound (g R i j ρ) : Comp g (Stab g R (Atom g R i j)) (.run join ρ) :=
  joinSound g R _ ρ

theorem negativeSound (g R P ρ) :
    Comp g (Stab g R (Arr g P R)) (.run (step bottom) ρ) :=
  arrowSound fun _ _ _ _ => bottomSound _ _ _

end Stabilize

end Aperture.Tier.Source
