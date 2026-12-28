import GradedClocks.Internal.ApertureOpenLK

/-! Recover a premise by addressing the selected occurrence,
not by searching for a syntactically equal formula. -/
namespace Aperture.Bridge.OpenLK
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt andT Both J PRel)
open Z3Source
local infixr:67 " +: " => Frame.push

namespace Ports
variable {Γ : List Proper} {t : Fm → Proper}

def select : (k : Nat) → (a : Fm) → (xs : List Fm) → {ys : List Fm} →
    insertAt? k a xs = some ys →
    { f : Ports Γ t ys → Ports Γ t (a::xs) //
      ∀ s ρ v, valid s ρ v → valid s ρ (f v) }
  | 0, _, _, _, h => by cases h; exact ⟨id,fun _ _ _ ok => ok⟩
  | _+1, _, [], _, h => by contradiction
  | k+1, a, b::xs, ys, h => by
    cases e : insertAt? k a xs with
    | none => simp [insertAt?,e] at h
    | some zs =>
      have eq : b::zs = ys := by simpa only [insertAt?,e,Option.map,Option.some.injEq] using h
      subst ys
      let r := select k a xs e
      refine ⟨fun v => .add (r.val v.tail).top (r.val v.tail).typed
        (.add v.top v.typed (r.val v.tail).tail),?_⟩
      intro s ρ v ok
      have hv := r.property s ρ v.tail (rest ok)
      exact ⟨good hv,good ok,rest hv⟩
end Ports

variable {m : Language} {L K M : List Fm} {a b : Fm}

def unfocusL (i : Nat) (e : insertAt? i a L = some M)
    (d : Proof m (a::L) K) : Proof m M K where
  term := fun Δ l k => d.term Δ ((Ports.select i a L e).val l) k
  typed := fun Δ l k => d.typed Δ ((Ports.select i a L e).val l) k
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ _ k g R w ρ ok ((Ports.select i a L e).property _ _ l hl) hk

def unfocusR (i : Nat) (e : insertAt? i a K = some M)
    (d : Proof m L (a::K)) : Proof m L M where
  term := fun Δ l k => d.term Δ l ((Ports.select i a K e).val k)
  typed := fun Δ l k => d.typed Δ l ((Ports.select i a K e).val k)
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ l _ g R w ρ ok hl ((Ports.select i a K e).property _ _ k hk)

-- A right port in the left premise is the closure of the right premise.
def cut (d : Proof m L (a::K)) (e : Proof m (a::L) K) : Proof m L K where
  term := fun Δ l k => .bind
    (.lam (e.term (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)))
    (d.term (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _)))
  typed := fun Δ l k => .bind
    (.lam (e.typed (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)))
    (d.typed (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let t := e.term (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)
    have next : m.neg w g R a (.clos t ρ) := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := e.sound (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)
        g R w (extend x ρ) (pushReady ok _ _) ⟨hx,Ports.later hl _ _⟩ (Ports.later hk _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))
      g R w (extend (.clos t ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨next,Ports.later hk _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

def negL (d : Proof m L (a::K)) : Proof m (.neg a::L) K where
  term := fun Δ l k => d.term Δ l.tail (.add l.top l.typed k)
  typed := fun Δ l k => d.typed Δ l.tail (.add l.top l.typed k)
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ l.tail (.add l.top l.typed k) g R w ρ ok (Ports.rest hl) ⟨Ports.good hl,hk⟩

def negR (d : Proof m (a::L) K) : Proof m L (.neg a::K) where
  term := fun Δ l k => .bind
    (.lam (d.term (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (k.top+1) 0)
  typed := fun Δ l k => .bind
    (.lam (d.typed (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (a := m.dual a) k.typed rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := d.term (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)
    have hf : m.sem w g R (.neg a) (.clos body ρ) := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := d.sound (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)
        g R w (extend x ρ) (pushReady ok _ _) ⟨hx,Ports.later hl _ _⟩
        (Ports.later (Ports.rest hk) _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

def impL (d : Proof m L (a::K)) (e : Proof m (b::L) K) : Proof m (.imp a b::L) K where
  term := fun Δ l k => .bind
    (.lam (.bind (.call (l.top+1) 0)
      (e.term (m.ty b +: m.ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))))
    (d.term (m.dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (.call (a := m.ty a) (b := m.ty b) l.typed rfl)
      (e.typed (m.ty b +: m.ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))))
    (d.typed (m.dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := E.bind (.call (l.top+1) 0)
      (e.term (m.ty b +: m.ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))
    have hf : m.neg w g R a (.clos body ρ) := by
      intro x hx
      obtain ⟨y,hy,good⟩ := Ports.good hl _ hx
      obtain ⟨z,hz,valid⟩ := e.sound (m.ty b +: m.ty a +: Δ)
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _) g R w (extend y (extend x ρ))
        (pushReady (pushReady ok _ _) _ _)
        ⟨good,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)
      exact ⟨z,.beta (.bind (.call hy) hz),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (m.dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later (Ports.rest hl) _ _)
      ⟨hf,Ports.later hk _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

-- Close a principal right port with an actual stabilizer. All other
-- right ports continue to point to their own caller's callbacks.
def realize (s : Stable m a) (d : Proof m L (a::K)) (Δ)
    (l : Ls m Δ L) (k : Rs m Δ K) :=
  E.bind (.lam (d.term (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))))
    (.bind (s.term (jt (m.ty a) +: Δ)) (.call 0 1))

def realizeTyped (s : Stable m a) (d : Proof m L (a::K)) (Δ)
    (l : Ls m Δ L) (k : Rs m Δ K) :
    Check Δ.types (realize s d Δ l k) (m.ty a) :=
  .bind (.lam (d.typed (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))))
    (.bind (s.typed (jt (m.ty a) +: Δ)) (.call (a := jt (m.ty a)) rfl rfl))

theorem realizeSound (s : Stable m a) (d : Proof m L (a::K)) (Δ)
    (l : Ls m Δ L) (k : Rs m Δ K) (g R w ρ) (ok : Ready m w g R Δ ρ)
    (hl : Ports.valid (m.sem w g R) ρ l) (hk : Ports.valid (m.neg w g R) ρ k) :
    Comp g (m.sem w g R a) (.run (realize s d Δ l k) ρ) := by
  let b := d.term (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))
  have hh : J g R (m.sem w g R a) (.clos b ρ) := by
    intro x hx
    obtain ⟨z,hz,valid⟩ := d.sound (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))
      g R w (extend x ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨hx,Ports.later hk _ _⟩
    exact ⟨z,.beta hz,valid⟩
  obtain ⟨t,ht,good⟩ := s.sound (jt (m.ty a) +: Δ) g R w (extend (.clos b ρ) ρ) (pushReady ok _ _)
  obtain ⟨z,hz,valid⟩ := good _ hh
  exact ⟨z,.bind .lam (.bind ht (.call hz)),valid⟩

def impR (s : Stable m b) (d : Proof m (a::L) (b::K)) : Proof m L (.imp a b::K) where
  term := fun Δ l k => .bind
    (.lam (realize s d (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (k.top+1) 0)
  typed := fun Δ l k => .bind
    (.lam (realizeTyped s d (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (a := fn (m.ty a) (m.ty b)) k.typed rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := realize s d (m.ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)
    have hf : m.sem w g R (.imp a b) (.clos body ρ) := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := realizeSound s d (m.ty a +: Δ) (.add 0 rfl (l.up _))
        (k.tail.up _) g R w (extend x ρ) (pushReady ok _ _)
        ⟨hx,Ports.later hl _ _⟩ (Ports.later (Ports.rest hk) _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

end Aperture.Bridge.OpenLK
