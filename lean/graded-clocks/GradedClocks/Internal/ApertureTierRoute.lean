import GradedClocks.Internal.ApertureTierEnter
import GradedClocks.Internal.ApertureTierNeeds

/-! Two-way transport under one supplied equality. All grade changes
    use the ambient legal specialization ceiling. Captured values
    stay live under new pairs of argument methods. -/

namespace Aperture.Tier.Source.Exchange
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {e a b u w : Fm} {i j : Nat} {g : Stream} {R : PRel}
  {v : Assignment} {ρ : Pure.Oracle.Env} {Δ : Frame c}

structure Route (c : Ctx) (e : Fm) (A B : Ty)
    (P Q : Stream → PRel → Assignment → PRel) where
  term : Frame c → Nat → Nat → E
  typed : ∀ Δ f x, Δ.types[f]? = some (ty e) → Δ.types[x]? = some A →
    Check (grade c) Δ.types (term Δ f x) B
  sound : ∀ Δ f x g R (v : Assignment) ρ, Ready v g R Δ ρ →
    sem g R e v (ρ f) → P g R v (ρ x) → Comp g (Q g R v) (.run (term Δ f x) ρ)

abbrev To (c : Ctx) (e a b : Fm) :=
  Route c e (ty a) (ty b) (fun g R => sem g R a) (fun g R => sem g R b)

abbrev Change (c : Ctx) (e a b : Fm) := To c e a b × To c e b a

def keep (c : Ctx) (e a : Fm) : Change c e a a :=
  let t : To c e a a :=
    ⟨fun _ _ x => .ret x, fun _ _ _ _ h => .ret h, fun _ _ _ _ _ _ _ _ _ h => ⟨_,.ret,h⟩⟩
  (t,t)

def proof (t : To c e a b) : Proof c [e,a] [b] where
  term := fun Δ l k => .bind (t.term Δ l.top l.tail.top) (.call (k.top+1) 0)
  typed := by
    intro Δ l k
    have he := l.typed
    have hx := l.tail.typed
    have hk := k.typed
    unfold dual at hk
    exact .bind (t.typed Δ _ _ he hx) (.call (a := ty b) hk rfl)
  sound := by
    intro Δ l k g R v ρ ok hl hk
    have he := Ports.good hl
    have hx := Ports.good (Ports.rest hl)
    have hc := Ports.good hk
    unfold Source.neg at hc
    obtain ⟨r,hr,cr⟩ := t.sound Δ l.top l.tail.top g R v ρ ok he hx
    obtain ⟨z,hz,cz⟩ := hc _ cr
    exact ⟨z,.bind hr (.call hz),cz⟩

def arrow (p : To c e b a) (q : To c e u w) :
    To c e (.imp a u) (.imp b w) where
  term := fun Δ f x => .lam (.bind (p.term (ty b +: Δ) (f+1) 0)
    (.bind (.call (x+2) 0) (q.term (ty u +: ty a +: ty b +: Δ) (f+3) 0)))
  typed := fun Δ f x he hx => .lam (.bind (p.typed (ty b +: Δ) (f+1) 0 he rfl)
    (.bind (.call (a := ty a) hx rfl)
      (q.typed (ty u +: ty a +: ty b +: Δ) (f+3) 0 he rfl)))
  sound := by
    intro Δ f x g R v ρ ok he hx
    refine ⟨_,.lam,?_⟩
    intro r hr
    have ok' := pushReady ok (ty b) r
    obtain ⟨y,hy,cy⟩ := p.sound _ (f+1) 0 _ _ v _ ok' he hr
    obtain ⟨z,hz,cz⟩ := hx _ cy
    obtain ⟨t,ht,ct⟩ := q.sound _ (f+3) 0 _ _ v _
      (pushReady (pushReady ok' (ty a) y) (ty u) z) he cz
    exact ⟨t,.beta (.bind hy (.bind (.call hz) ht)),ct⟩

def imp (p : Change c e a b) (q : Change c e u w) :
    Change c e (.imp a u) (.imp b w) := (arrow p.2 q.1, arrow p.1 q.2)

def neg (p : Change c e a b) : Change c e (.neg a) (.neg b) :=
  imp p (keep c e .bot)

def «and» (p : Change c e a b) (q : Change c e u w) :
    Change c e (.and a u) (.and b w) := neg (imp p (neg q))

def «or» (p : Change c e a b) (q : Change c e u w) :
    Change c e (.or a u) (.or b w) := imp (neg p) (neg (neg q))

def iff (p : Change c e a b) (q : Change c e u w) :
    Change c e (a.iff u) (b.iff w) := «and» (imp p q) (imp q p)

def sets (t : SortTy) (h : c.allows (.set t) = true)
    (p : To (c.push (.set t)) (e.lift (.set t) 0) a b) :
    To c e (.all (.set t) a) (.all (.set t) b) where
  term := fun Δ f x => .lam (.lam (.bind
    (use (x+2) 1 0)
    (p.term (ty a +: Δ.enter t h) (f+3) 0)))
  typed := by
    intro Δ f x he hx
    have ee := shifted t.level he
    rw [← liftTy] at ee
    have xx := shifted t.level hx
    change _ = some (rename (bump t.level) (allT t.level (ty a))) at xx
    rw [(natural t.level).each] at xx
    have first := useTyped (Γ := (Δ.enter t h).types) (f := x+2) (i := 0) (s := 1) (d := 0)
      (authorized h) xx rfl rfl
    rw [Alias.resolved t.level, (Alias.cancels t.level).mapped] at first
    have rest := p.typed (ty a +: Δ.enter t h) (f+3) 0 ee rfl
    rw [gradePush] at rest
    exact .gen trivial (.lam (.lam (.bind first rest)))
  sound := by
    intro Δ f x g R v ρ ok he hx
    refine ⟨_,.lam,?_⟩
    intro X s hs
    refine ⟨_,.beta .lam,?_⟩
    intro d hd
    obtain ⟨y,hy,cy⟩ := hx X _ hs
    obtain ⟨z,hz,cz⟩ := cy _ hd
    have hh : sem g R (e.lift (.set t) 0) (v.set t.level X) (ρ f) := by
      rw [liftSem]; exact he
    obtain ⟨u,hu,cu⟩ := p.sound _ (f+3) 0 _ _ (v.set t.level X) _
      (pushReady (enterReady h ok hs hd) (ty a) z) hh cz
    exact ⟨u,.beta (.bind (.bind .ret (.bind (.call hy) (.call hz))) hu),cu⟩

end Aperture.Tier.Source.Exchange
