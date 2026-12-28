import GradedClocks.Internal.ApertureTierLK

/-! Binary products and sums use the current answer predicate. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push

namespace AndIntro
variable {g : Stream} {R P Q : PRel} {ρ : Pure.Oracle.Env}
  {Γ : List Ty} {a b : Ty} {i : Nat} {u : E} {j : Nat}

def pairBody (i j : Nat) : E := .bind (.call 0 (i+1)) (.call 0 (j+2))
def pairTyped {Γ : List Ty} {a b i k}
    (hx : Γ[i]? = some a) (hy : Γ[k]? = some b) :
    Check j Γ (.lam (pairBody i k)) (andT a b) :=
  .lam (.bind (a := fn b N) (.call (a := a) rfl hx) (.call (a := b) rfl hy))

theorem pairProof {P Q : PRel} {i j}
    (hx : P (ρ i)) (hy : Q (ρ j)) :
    Both g R P Q (.clos (pairBody i j) ρ) := by
  intro k hk
  obtain ⟨f,hf,good⟩ := hk _ hx
  obtain ⟨y,hy,ok⟩ := good _ hy
  exact ⟨y,.beta (.bind (.call hf) (.call hy)),ok⟩

def join (a b : E) : E := .bind a (.bind b (.lam (pairBody 1 0)))
def joinTyped {Γ A B a b} (ha : Check j Γ a A) (hb : Check j (A::Γ) b B) :
    Check j Γ (join a b) (andT A B) :=
  .bind ha (.bind hb (pairTyped rfl rfl))

theorem joinSound {P Q : PRel} {a b} (ha : Comp g P (.run a ρ))
    (hb : ∀ x, P x → Comp g Q (.run b (extend x ρ))) :
    Comp g (Both g R P Q) (.run (join a b) ρ) := by
  obtain ⟨x,hx,px⟩ := ha
  obtain ⟨y,hy,qy⟩ := hb x px
  exact ⟨_,.bind hx (.bind hy .lam),pairProof px qy⟩

def openBoth (i : Nat) (cont : E) : E :=
  .bind (.lam (.lam cont)) (.call (i+1) 0)
def openTyped (h : Γ[i]? = some (andT a b)) (tu : Check j (b::a::Γ) u N) :
    Check j Γ (openBoth i u) N :=
  .bind (.lam (.lam tu)) (.call (a := fn a (fn b N)) h rfl)
theorem openSound (h : Both g R P Q (ρ i))
    (next : ∀ x y, P x → Q y → Comp g R (.run u (extend y (extend x ρ)))) :
    Comp g R (.run (openBoth i u) ρ) := by
  have pair : Arr g P (Arr g Q R) (.clos (.lam u) ρ) := by
    intro x hx
    refine ⟨_,.beta .lam,?_⟩
    intro y hy
    obtain ⟨z,hz,ok⟩ := next x y hx hy
    exact ⟨z,.beta hz,ok⟩
  obtain ⟨y,hy,ok⟩ := h _ pair
  exact ⟨y,.bind .lam (.call hy),ok⟩

end AndIntro

variable {c : Ctx} {L K : List Fm} {a b : Fm}

def andL1 (b : Fm) (d : Proof c (a::L) K) : Proof c (.and a b::L) K where
  term := fun Δ l k => AndIntro.openBoth l.top
    (d.term (ty b +: ty a +: Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  typed := fun Δ l k => AndIntro.openTyped (a := ty a) (b := ty b) l.typed
    (d.typed (ty b +: ty a +: Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    refine AndIntro.openSound (P := pos g R w a) (Q := pos g R w b) (Ports.good hl) ?_
    intro x y hx hy
    exact d.sound (ty b +: ty a +: Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _)
      g R w (extend y (extend x ρ)) (pushReady (pushReady ok _ _) _ _)
      ⟨hx,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)

def andL2 (a : Fm) (d : Proof c (b::L) K) : Proof c (.and a b::L) K where
  term := fun Δ l k => AndIntro.openBoth l.top
    (d.term (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  typed := fun Δ l k => AndIntro.openTyped (a := ty a) (b := ty b) l.typed
    (d.typed (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    refine AndIntro.openSound (P := pos g R w a) (Q := pos g R w b) (Ports.good hl) ?_
    intro x y hx hy
    exact d.sound (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)
      g R w (extend y (extend x ρ)) (pushReady (pushReady ok _ _) _ _)
      ⟨hy,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)

def andR (d : Proof c L (a::K)) (e : Proof c L (b::K)) : Proof c L (.and a b::K) where
  term := fun Δ l k => .bind
    (.lam (.bind (.lam (.bind (.lam (AndIntro.pairBody 1 0)) (.call (k.top+3) 0)))
      (e.term (dual b +: ty a +: Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))))
    (d.term (dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (.lam (.bind (AndIntro.pairTyped (a := ty a) (b := ty b) rfl rfl)
      (.call (a := ty (.and a b)) k.typed rfl)))
      (e.typed (dual b +: ty a +: Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))))
    (d.typed (dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let next := E.bind (.lam (AndIntro.pairBody 1 0)) (.call (k.top+3) 0)
    let body := E.bind (.lam next)
      (e.term (dual b +: ty a +: Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))
    have left : neg g R w a (.clos body ρ) := by
      intro x hx
      have right : neg g R w b (.clos next (extend x ρ)) := by
        intro y hy
        have pair : pos g R w (.and a b) (.clos (AndIntro.pairBody 1 0) (extend y (extend x ρ))) :=
          AndIntro.pairProof (P := pos g R w a) (Q := pos g R w b)
            (ρ := extend y (extend x ρ)) (i := 1) (j := 0) hx hy
        obtain ⟨z,hz,valid⟩ := Ports.good hk _ pair
        exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
      obtain ⟨z,hz,valid⟩ := e.sound (dual b +: ty a +: Δ) ((l.up _).up _)
        (.add 0 rfl ((k.tail.up _).up _)) g R w (extend (.clos next (extend x ρ)) (extend x ρ))
        (pushReady (pushReady ok _ _) _ _) (Ports.later (Ports.later hl _ _) _ _)
        ⟨right,Ports.later (Ports.later (Ports.rest hk) _ _) _ _⟩
      exact ⟨z,.beta (.bind .lam hz),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨left,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

def orL (d : Proof c (a::L) K) (e : Proof c (b::L) K) : Proof c (.or a b::L) K where
  term := fun Δ l k => .bind
    (.lam (d.term (ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)))
    (.bind (.lam (e.term (ty b +: dual a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
      (.bind (.call (l.top+2) 1) (.call 0 1)))
  typed := fun Δ l k => .bind
    (.lam (d.typed (ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)))
    (.bind (.lam (e.typed (ty b +: dual a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
      (.bind (.call (a := dual a) (b := fn (dual b) N) l.typed rfl)
        (.call (a := dual b) rfl rfl)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let u := d.term (ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)
    let v := e.term (ty b +: dual a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)
    let h := Data.clos u ρ
    have left : neg g R w a h := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := d.sound (ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)
        g R w (extend x ρ) (pushReady ok _ _) ⟨hx,Ports.later (Ports.rest hl) _ _⟩
        (Ports.later hk _ _)
      exact ⟨z,.beta hz,valid⟩
    have right : neg g R w b (.clos v (extend h ρ)) := by
      intro y hy
      obtain ⟨z,hz,valid⟩ := e.sound (ty b +: dual a +: Δ)
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _) g R w (extend y (extend h ρ))
        (pushReady (pushReady ok _ _) _ _)
        ⟨hy,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨f,hf,good⟩ := Ports.good hl _ left
    obtain ⟨z,hz,valid⟩ := good _ right
    exact ⟨z,.bind .lam (.bind .lam (.bind (.call hf) (.call hz))),valid⟩

def orR1 (b : Fm) (d : Proof c L (a::K)) : Proof c L (.or a b::K) where
  term := fun Δ l k => .bind
    (.lam (.bind (.lam (.lam (.call 1 2))) (.call (k.top+2) 0)))
    (d.term (dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (a := disT (ty a) (ty b)) (.lam (.lam (.call (a := ty a) rfl rfl)))
      (.call (a := ty (.or a b)) k.typed rfl)))
    (d.typed (dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := E.bind (.lam (.lam (.call 1 2))) (.call (k.top+2) 0)
    have next : neg g R w a (.clos body ρ) := by
      intro x hx
      have inj : pos g R w (.or a b) (.clos (.lam (.call 1 2)) (extend x ρ)) := by
        intro f hf
        refine ⟨_,.beta .lam,?_⟩
        intro t ht
        obtain ⟨z,hz,valid⟩ := hf _ hx
        exact ⟨z,.beta (.call hz),valid⟩
      obtain ⟨z,hz,valid⟩ := Ports.good hk _ inj
      exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨next,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

def orR2 (a : Fm) (d : Proof c L (b::K)) : Proof c L (.or a b::K) where
  term := fun Δ l k => .bind
    (.lam (.bind (.lam (.lam (.call 0 2))) (.call (k.top+2) 0)))
    (d.term (dual b +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (a := disT (ty a) (ty b)) (.lam (.lam (.call (a := ty b) rfl rfl)))
      (.call (a := ty (.or a b)) k.typed rfl)))
    (d.typed (dual b +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := E.bind (.lam (.lam (.call 0 2))) (.call (k.top+2) 0)
    have next : neg g R w b (.clos body ρ) := by
      intro x hx
      have inj : pos g R w (.or a b) (.clos (.lam (.call 0 2)) (extend x ρ)) := by
        intro f hf
        refine ⟨_,.beta .lam,?_⟩
        intro t ht
        obtain ⟨z,hz,valid⟩ := ht _ hx
        exact ⟨z,.beta (.call hz),valid⟩
      obtain ⟨z,hz,valid⟩ := Ports.good hk _ inj
      exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (dual b +: Δ) (l.up _) (.add 0 rfl (k.tail.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨next,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

end Aperture.Tier.Source
