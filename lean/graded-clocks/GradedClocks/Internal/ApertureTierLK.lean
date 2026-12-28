import GradedClocks.Internal.ApertureTierNeeds

/-! Open structural and implicational rules, addressed by occurrence. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push

section
variable {c : Ctx} {L K : List Fm} {a : Fm}

def ident (c : Ctx) (a : Fm) : Proof c [a] [a] where
  term := fun _ l k => .call k.top l.top
  typed := fun _ l k => .call k.typed l.typed
  sound := by
    intro Δ l k g R w ρ _ hl hk
    obtain ⟨y,hy,ok⟩ := Ports.good hk _ (Ports.good hl)
    exact ⟨y,.call hy,ok⟩

def bottom (c : Ctx) : Proof c [.bot] [] where
  term := fun _ l _ => .ret l.top
  typed := fun _ l _ => .ret l.typed
  sound := fun _ _ _ _ _ _ _ _ hl _ => ⟨_,.ret,Ports.good hl⟩

def wkL (a : Fm) (d : Proof c L K) : Proof c (a::L) K where
  term := fun Δ l k => d.term Δ l.tail k
  typed := fun Δ l k => d.typed Δ l.tail k
  sound := fun Δ l k g R w ρ ok hl hk => d.sound Δ l.tail k g R w ρ ok (Ports.rest hl) hk

def wkR (a : Fm) (d : Proof c L K) : Proof c L (a::K) where
  term := fun Δ l k => d.term Δ l k.tail
  typed := fun Δ l k => d.typed Δ l k.tail
  sound := fun Δ l k g R w ρ ok hl hk => d.sound Δ l k.tail g R w ρ ok hl (Ports.rest hk)

def ctrL (d : Proof c (a::a::L) K) : Proof c (a::L) K where
  term := fun Δ l k => d.term Δ (.add l.top l.typed l) k
  typed := fun Δ l k => d.typed Δ (.add l.top l.typed l) k
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ (.add l.top l.typed l) k g R w ρ ok ⟨Ports.good hl,hl⟩ hk

def ctrR (d : Proof c L (a::a::K)) : Proof c L (a::K) where
  term := fun Δ l k => d.term Δ l (.add k.top k.typed k)
  typed := fun Δ l k => d.typed Δ l (.add k.top k.typed k)
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ l (.add k.top k.typed k) g R w ρ ok hl ⟨Ports.good hk,hk⟩

end

namespace Ports
variable {Γ : List Ty} {t : Fm → Ty}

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

variable {c : Ctx} {L K M : List Fm} {a b : Fm}

def unfocusL (i : Nat) (e : insertAt? i a L = some M)
    (d : Proof c (a::L) K) : Proof c M K where
  term := fun Δ l k => d.term Δ ((Ports.select i a L e).val l) k
  typed := fun Δ l k => d.typed Δ ((Ports.select i a L e).val l) k
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ _ k g R w ρ ok ((Ports.select i a L e).property _ _ l hl) hk

def unfocusR (i : Nat) (e : insertAt? i a K = some M)
    (d : Proof c L (a::K)) : Proof c L M where
  term := fun Δ l k => d.term Δ l ((Ports.select i a K e).val k)
  typed := fun Δ l k => d.typed Δ l ((Ports.select i a K e).val k)
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ l _ g R w ρ ok hl ((Ports.select i a K e).property _ _ k hk)

-- A right port in the left premise is the closure of the right premise.
def cut (d : Proof c L (a::K)) (e : Proof c (a::L) K) : Proof c L K where
  term := fun Δ l k => .bind
    (.lam (e.term (ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)))
    (d.term (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _)))
  typed := fun Δ l k => .bind
    (.lam (e.typed (ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)))
    (d.typed (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let t := e.term (ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)
    have next : neg g R w a (.clos t ρ) := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := e.sound (ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _)
        g R w (extend x ρ) (pushReady ok _ _) ⟨hx,Ports.later hl _ _⟩ (Ports.later hk _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))
      g R w (extend (.clos t ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨next,Ports.later hk _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

def negL (d : Proof c L (a::K)) : Proof c (.neg a::L) K where
  term := fun Δ l k => d.term Δ l.tail (.add l.top l.typed k)
  typed := fun Δ l k => d.typed Δ l.tail (.add l.top l.typed k)
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ l.tail (.add l.top l.typed k) g R w ρ ok (Ports.rest hl) ⟨Ports.good hl,hk⟩

def negR (d : Proof c (a::L) K) : Proof c L (.neg a::K) where
  term := fun Δ l k => .bind
    (.lam (d.term (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (k.top+1) 0)
  typed := fun Δ l k => .bind
    (.lam (d.typed (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (a := dual a) k.typed rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := d.term (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)
    have hf : pos g R w (.neg a) (.clos body ρ) := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := d.sound (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)
        g R w (extend x ρ) (pushReady ok _ _) ⟨hx,Ports.later hl _ _⟩
        (Ports.later (Ports.rest hk) _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

def impL (d : Proof c L (a::K)) (e : Proof c (b::L) K) : Proof c (.imp a b::L) K where
  term := fun Δ l k => .bind
    (.lam (.bind (.call (l.top+1) 0)
      (e.term (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))))
    (d.term (dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (.call (a := ty a) (b := ty b) l.typed rfl)
      (e.typed (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))))
    (d.typed (dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := E.bind (.call (l.top+1) 0)
      (e.term (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))
    have hf : neg g R w a (.clos body ρ) := by
      intro x hx
      obtain ⟨y,hy,good⟩ := Ports.good hl _ hx
      obtain ⟨z,hz,valid⟩ := e.sound (ty b +: ty a +: Δ)
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _) g R w (extend y (extend x ρ))
        (pushReady (pushReady ok _ _) _ _)
        ⟨good,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)
      exact ⟨z,.beta (.bind (.call hy) hz),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later (Ports.rest hl) _ _)
      ⟨hf,Ports.later hk _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

-- Close a principal right port with an actual stabilizer. All other
-- right ports continue to point to their own caller's callbacks.
def realize (s : Stable c a) (d : Proof c L (a::K)) (Δ)
    (l : Ls Δ L) (k : Rs Δ K) :=
  E.bind (.lam (d.term (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))))
    (.bind (s.term (jt (ty a) +: Δ)) (.call 0 1))

def realizeTyped (s : Stable c a) (d : Proof c L (a::K)) (Δ)
    (l : Ls Δ L) (k : Rs Δ K) :
    Check (grade c) Δ.types (realize s d Δ l k) (ty a) :=
  .bind (.lam (d.typed (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))))
    (.bind (s.typed (jt (ty a) +: Δ)) (.call (a := jt (ty a)) rfl rfl))

theorem realizeSound (s : Stable c a) (d : Proof c L (a::K)) (Δ)
    (l : Ls Δ L) (k : Rs Δ K) (g R w ρ) (ok : Ready w g R Δ ρ)
    (hl : Ports.valid (pos g R w) ρ l) (hk : Ports.valid (neg g R w) ρ k) :
    Comp g (pos g R w a) (.run (realize s d Δ l k) ρ) := by
  let b := d.term (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))
  have hh : J g R (pos g R w a) (.clos b ρ) := by
    intro x hx
    obtain ⟨z,hz,valid⟩ := d.sound (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _))
      g R w (extend x ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨hx,Ports.later hk _ _⟩
    exact ⟨z,.beta hz,valid⟩
  obtain ⟨t,ht,good⟩ := s.sound (jt (ty a) +: Δ) g R w (extend (.clos b ρ) ρ) (pushReady ok _ _)
  obtain ⟨z,hz,valid⟩ := good _ hh
  exact ⟨z,.bind .lam (.bind ht (.call hz)),valid⟩

def impR (s : Stable c b) (d : Proof c (a::L) (b::K)) : Proof c L (.imp a b::K) where
  term := fun Δ l k => .bind
    (.lam (realize s d (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (k.top+1) 0)
  typed := fun Δ l k => .bind
    (.lam (realizeTyped s d (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
    (.call (a := fn (ty a) (ty b)) k.typed rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := realize s d (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _)
    have hf : pos g R w (.imp a b) (.clos body ρ) := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := realizeSound s d (ty a +: Δ) (.add 0 rfl (l.up _))
        (k.tail.up _) g R w (extend x ρ) (pushReady ok _ _)
        ⟨hx,Ports.later hl _ _⟩ (Ports.later (Ports.rest hk) _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

end Aperture.Tier.Source
