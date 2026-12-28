import GradedClocks.Internal.ApertureTierExchange
import GradedClocks.Internal.ApertureTierOpening

/-! Construct the equality method for comprehension at every nonzero
    grade. The two arguments share the old context, but each presents
    its own stabilization and equality methods. -/

namespace Aperture.Tier.Source.Exchange
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {e a b u w : Fm} {i j : Nat} {g : Stream} {R : PRel}
  {v : Assignment} {ρ : Pure.Oracle.Env} {Δ : Frame c}

theorem fromX (g R a) (v : Assignment) (k : Nat) (X Y : Family k) :
    sem g R (act (Alias.gap k 0) a) ((v.set k X).set k Y) =
      sem g R a (v.set k X) := by
  rw [meaning,Alias.gapZero,unchanged]

theorem fromY (g R a) (v : Assignment) (k : Nat) (X Y : Family k) :
    sem g R (act (Alias.gap k 1) a) ((v.set k X).set k Y) =
      sem g R a (v.set k Y) := by
  have step : lift (bump k) k = Alias.gap k 1 := by
    rw [← Alias.gapZero,Alias.gapLift,raised,ite_eq_left rfl]
  rw [meaning,← step,pullSet,unchanged]

abbrev handlers (a b : Fm) := fn (fn (ty a) (ty b)) (fn (fn (ty b) (ty a)) N)

def pair (p : Change c e a b) (Δ : Frame c) (f : Nat) : E :=
  .lam (.bind (.lam (p.1.term (ty a +: handlers a b +: Δ) (f+2) 0))
    (.bind (.lam (p.2.term (ty b +: fn (ty a) (ty b) +: handlers a b +: Δ) (f+3) 0))
      (.bind (.call 2 1) (.call 0 1))))

def pairTyped (p : Change c e a b) {f} (hf : Δ.types[f]? = some (ty e)) :
    Check (grade c) Δ.types (pair p Δ f) (biT (ty a) (ty b)) :=
  .lam (.bind (a := fn (ty a) (ty b))
    (.lam (p.1.typed (ty a +: handlers a b +: Δ) (f+2) 0 hf rfl))
    (.bind (a := fn (ty b) (ty a)) (.lam (p.2.typed (ty b +: fn (ty a) (ty b) +: handlers a b +: Δ) (f+3) 0 hf rfl))
      (.bind (a := fn (fn (ty b) (ty a)) N) (.call (a := fn (ty a) (ty b)) rfl rfl)
        (.call (a := fn (ty b) (ty a)) rfl rfl))))

theorem pairSound (p : Change c e a b) {f} (ok : Ready v g R Δ ρ)
    (hf : sem g R e v (ρ f)) :
    Comp g (Bi g R (sem g R a v) (sem g R b v)) (.run (pair p Δ f) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro k hk
  let δ := handlers a b +: Δ
  have ok' := pushReady ok (handlers a b) k
  let m := Data.clos (p.1.term (ty a +: δ) (f+2) 0) (extend k ρ)
  have hm : Arr g (sem g R a v) (sem g R b v) m := by
    intro x hx
    obtain ⟨z,hz,cz⟩ := p.1.sound _ (f+2) 0 _ _ v _ (pushReady ok' (ty a) x) hf hx
    exact ⟨z,.beta hz,cz⟩
  let n := Data.clos (p.2.term (ty b +: fn (ty a) (ty b) +: δ) (f+3) 0)
    (extend m (extend k ρ))
  have hn : Arr g (sem g R b v) (sem g R a v) n := by
    intro y hy
    obtain ⟨z,hz,cz⟩ := p.2.sound _ (f+3) 0 _ _ v _
      (pushReady (pushReady ok' (fn (ty a) (ty b)) m) (ty b) y) hf hy
    exact ⟨z,.beta hz,cz⟩
  obtain ⟨t,ht,ct⟩ := hk _ hm
  obtain ⟨u,hu,cu⟩ := ct _ hn
  exact ⟨u,.beta (.bind .lam (.bind .lam (.bind (.call ht) (.call hu)))),cu⟩

def guard (c : Ctx) (t : SortTy) (a : Fm) (h : c.allows (.set t) = true)
    (ha : a.wf (c.push (.set t)) = true) : Comprehension.Guard c t a :=
  let p := change (two c t h) a ha
  { term := fun Δ => .lam (.lam (.lam (.lam (.lam
      (pair p (eqT t.level 1 0 +: (Δ.enter t h).enter t (again t h)) 0)))))
    typed := by
      intro Δ
      rw [Comprehension.atSetGuard]
      have result := pairTyped
        (Δ := eqT t.level 1 0 +: (Δ.enter t h).enter t (again t h)) (f := 0) p
        (by rw [equationTy]; rfl)
      rw [gradePush,gradePush] at result
      exact .gen trivial (.lam (.lam (.gen trivial (.lam (.lam (.lam result))))))
    sound := by
      intro Δ g R v ρ ok
      refine ⟨_,.lam,?_⟩
      intro X sx hx
      refine ⟨_,.beta .lam,?_⟩
      intro dx hd
      refine ⟨_,.beta .lam,?_⟩
      intro Y sy hy
      refine ⟨_,.beta .lam,?_⟩
      intro dy hw
      refine ⟨_,.beta .lam,?_⟩
      intro f hf
      have okX := enterReady h ok hx hd
      have okY := enterReady (again t h) okX hy hw
      have he : sem g R (equation t 1 0) ((v.set t.level X).set t.level Y) f := by
        rw [equationSem]
        simp only [Assignment.set,dite_true]
        exact hf
      have out := pairSound (v := (v.set t.level X).set t.level Y) (f := 0) p
        (pushReady okY (eqT t.level 1 0) f) he
      rw [fromX,fromY] at out
      obtain ⟨z,hz,cz⟩ := out
      exact ⟨z,.beta hz,cz⟩ }

end Aperture.Tier.Source.Exchange
