import GradedClocks.Internal.ApertureTierPresent

/-! Impredicative comprehension. Each set consumer gets a single
specialization, at the type representing the defining formula. Stability
is produced by structural recursion on that formula. Coherence over
natural numbers follows from stability; over sets it is a separate
transport acting on the lower-sort equality. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push
namespace Comprehension

variable {c : Ctx} {t : SortTy} {a : Fm} {g : Stream} {R : PRel} {v : Assignment}
  {ρ : Pure.Oracle.Env} {Δ : Frame c}

def intro : (t : SortTy) → c.allows t = true → Stable (c.push t) a → Frame c → E
  | .nat, h, s, Δ => .lam (s.term (Δ.pushNum h))
  | .set u, h, s, Δ => .lam (.lam (s.term (Δ.enter u h)))

def introTyped (h : c.allows t = true) (s : Stable (c.push t) a) (Δ : Frame c) :
    Check (grade c) Δ.types (intro t h s Δ) (stableAt t a) := by
  cases t with
  | nat =>
    have p := s.typed (Δ.pushNum h)
    rw [gradePush] at p
    exact .lam p
  | set u =>
    have p := s.typed (Δ.enter u h)
    rw [gradePush] at p
    exact .gen trivial (.lam (.lam p))

theorem introSound (h : c.allows t = true) (s : Stable (c.push t) a)
    (ok : Ready v g R Δ ρ) :
    Comp g (St g R t.level (family g R v a t)) (.run (intro t h s Δ) ρ) := by
  cases t with
  | nat =>
    refine ⟨_,.lam,?_⟩
    intro i
    obtain ⟨x,hx,hv⟩ := s.sound _ _ _ _ _ (pushNumReady h ok i)
    exact ⟨x,.beta hx,hv⟩
  | set u =>
    refine ⟨_,.lam,?_⟩
    intro X sX hs
    refine ⟨_,.beta .lam,?_⟩
    intro dX hd
    obtain ⟨x,hx,hv⟩ := s.sound _ _ _ _ _ (enterReady h ok hs hd)
    exact ⟨x,.beta hx,hv⟩

structure Method (c : Ctx) (t : SortTy) (a : Fm) where
  term : Frame c → E
  typed : ∀ Δ, Check (grade c) (stableAt t a :: Δ.types) (term Δ) (guardAt t a)
  sound : ∀ Δ g R v ρ x, Ready v g R Δ ρ → St g R t.level (family g R v a t) x →
    Comp g (Gd g R t.level (family g R v a t)) (.run (term Δ) (extend x ρ))

def fromStability (c : Ctx) (a : Fm) : Method c .nat a where
  term _ := Zero.make
  typed _ := Zero.typed _ _
  sound _ _ _ _ _ _ _ h := Zero.sound h _

def fromGuard (d : Guard c t a) : Method c (.set t) a where
  term Δ := d.term (stableAt (.set t) a +: Δ)
  typed Δ := d.typed (stableAt (.set t) a +: Δ)
  sound _ _ _ _ _ x ok _ := d.sound _ _ _ _ _ (pushReady ok _ x)

-- The existential consumer receives both of the actual methods before
-- the pointwise equivalence. No decision about membership is made.
def deliver (s d b : E) := E.bind s (.bind d (.bind b (.bind (.ret 3)
  (.bind (.call 0 3) (.bind (.call 0 3) (.call 0 3))))))

theorem plainBody (t : SortTy) (a : Fm) : Plain (body t a) :=
  .arr ((simple t.level).st 0)
    (.arr ((simple t.level).gd 0) (.arr (plain (specFormula t a)) .ground))

def deliverTyped {s d b : E} {Γ : List Ty} {r j} (x : Ty) (hj : j ≤ r)
    {a st gd cert : Ty} (eq : inst j 0 x a = handler st gd cert) (clean : Plain a)
    (hs : Check r ((Ty.all j a)::Γ) s st)
    (hd : Check r (st::(Ty.all j a)::Γ) d gd)
    (hb : Check r (gd::st::(Ty.all j a)::Γ) b cert) :
    Check r ((Ty.all j a)::Γ) (deliver s d b) N := by
  have k := Check.spec (Γ := cert::gd::st::(Ty.all j a)::Γ) (m := .ret 3)
    (a := a) x hj trivial (.ret rfl) (Alias.directAt (clean.direct j 0) x)
  rw [eq] at k
  exact .bind hs (.bind hd (.bind hb (.bind k
    (.bind (a := fn gd (fn cert N)) (.call (a := st) rfl rfl)
      (.bind (a := fn cert N) (.call (a := gd) rfl rfl) (.call (a := cert) rfl rfl))))))

theorem deliverSound {s d b : E} {g : Stream} {R S D B : PRel} {k : Data} {ρ : Pure.Oracle.Env}
    (h : Arr g S (Arr g D (Arr g B R)) k)
    (hs : Comp g S (.run s (extend k ρ)))
    (hd : ∀ x, S x → Comp g D (.run d (extend x (extend k ρ))))
    (hb : ∀ y x, Comp g B (.run b (extend y (extend x (extend k ρ))))) :
    Comp g R (.run (deliver s d b) (extend k ρ)) := by
  obtain ⟨x,xv,hx⟩ := hs
  obtain ⟨y,yv,hy⟩ := hd x hx
  obtain ⟨z,zv,hz⟩ := hb y x
  obtain ⟨p,pv,hp⟩ := h x hx
  obtain ⟨q,qv,hq⟩ := hp y hy
  obtain ⟨u,uv,hu⟩ := hq z hz
  exact ⟨u,.bind xv (.bind yv (.bind zv (.bind .ret
    (.bind (.call pv) (.bind (.call qv) (.call uv)))))),hu⟩


def consumer (t : SortTy) (a : Fm) := Ty.all t.level (body t a)

def give (h : c.allows (.set t) = true) (s : Stable (c.push t) a)
    (d : Method c t a) (Δ : Frame c) :=
  deliver (intro t (inner h) s (consumer t a +: Δ))
    (d.term (consumer t a +: Δ)) (attests t)

def issue (h : c.allows (.set t) = true) (s : Stable (c.push t) a)
    (d : Method c t a) : Proof c [] [compFormula t a] where
  term := fun Δ _ k => .bind (.lam (give h s d Δ)) (.call (k.top+1) 0)
  typed := by
    intro Δ _ k
    exact .bind (a := fn (consumer t a) N)
      (.lam (deliverTyped (ty a) (authorized h) (opening t a) (plainBody t a)
        (introTyped (inner h) s (consumer t a +: Δ))
        (d.typed (consumer t a +: Δ)) (attestsTyped a t _)))
      (.call (a := fn (consumer t a) N) k.typed rfl)
  sound := by
    intro Δ _ k g R v ρ ok _ hk
    have pkg : sem g R (compFormula t a) v (.clos (give h s d Δ) ρ) := by
      intro f hf
      obtain ⟨u,hu,done⟩ := deliverSound
        (hf (family g R v a t)) (introSound (inner h) s (pushReady ok (consumer t a) f))
        (fun x hx => d.sound _ _ _ _ _ x (pushReady ok (consumer t a) f) hx)
        (fun _ _ => attestsSound a t g R v _)
      exact ⟨u,.beta hu,done⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ pkg
    exact ⟨z,.bind .lam (.call hz),valid⟩

def create (c : Ctx) (guard : ∀ t a, c.allows (.set t) = true →
    a.wf (c.push (.set t)) = true → Guard c t a) (s : SortTy) (a : Fm) :
    Needs c (.comp s a) := by
  intro h
  obtain ⟨yes,fits⟩ := Bool.and_eq_true_iff.mp h
  apply issue yes (stable numeric _ a fits)
  match s with
  | .nat => exact fromStability c a
  | .set t => exact fromGuard (guard t a (inner yes) fits)

end Comprehension
end Aperture.Tier.Source
