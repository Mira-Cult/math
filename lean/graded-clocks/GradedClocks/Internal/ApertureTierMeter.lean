import GradedClocks.Internal.ApertureTierCBV

/-! Compute both the exact guard scan and greatest specialization
from the CBV derivation, without forming the CPS proof. This generalizes
the continuation-length calculation to graded hereditary requests. -/
namespace Aperture.Tier.Native.Meter
open Aperture.Pure (S T ValueForm imageOf compileValue ren renUp renVar renComp liftRen
  subCall plugCall subApply plugApply renArg plugArg subId subRen extend plug)
variable {Γ Δ Θ : List Ty} {a b : Ty} {k t : T} {m : S} {g : Nat} {r s : Nat → Nat}

theorem moveHeight (d : Deriv Γ t a) (h : Ren Γ Δ r) :
    Scan.height (move d h) = Scan.height d := by
  induction d generalizing r Δ <;> simp_all [move,Scan.height]
  case gen u ih => rw [ih (h.map _)]

variable (colour : Bool)
def localCost (a : Ty) := if colour then 0 else Scan.ht a
def score (d : Paid g Γ t a) := if colour then Factor.used d.proof else Scan.height d.proof

@[simp] theorem varCost {i : Nat} (e : Γ[i]? = some a) :
    score colour (Paid.var (g := g) e) = localCost colour a := by cases colour <;> rfl

@[simp] theorem lamCost (d : Paid g (a::Γ) t b) :
    score colour (Paid.lam d) = max (localCost colour (.arr a b)) (score colour d) := by
  cases colour <;> simp [score,localCost,Paid.lam,Factor.used,Scan.height]

@[simp] theorem appCost {u} (f : Paid g Γ t (.arr a b)) (x : Paid g Γ u a) :
    score colour (Paid.app f x) =
      max (localCost colour b) (max (score colour f) (score colour x)) := by
  cases colour <;> simp [score,localCost,Paid.app,Factor.used,Scan.height]

@[simp] theorem genCost {j} (d : Paid g (Γ.map (rename (bump j))) t a) :
    score colour (Paid.gen d) = max (localCost colour (.all j a)) (score colour d) := by
  cases colour <;> simp [score,localCost,Paid.gen,Factor.used,Scan.height]

@[simp] theorem askCost (d : Paid g Γ t (.arr N .ground)) :
    score colour (Paid.q d) = score colour d := by cases colour <;> rfl

theorem renamed (d : Paid g Γ t a) (h : Ren Γ Δ r) :
    score colour (d.rename h) = score colour d := by
  unfold score Paid.rename
  simp only [moved,moveHeight]

theorem erase {t u a b} (h : Paid g Γ t a = Paid g Γ u b) (d : Paid g Γ u b)
    (eq : t = u) (ty : a = b) : score colour (Eq.mpr h d) = score colour d := by
  cases eq; cases ty; rfl

theorem forward {t u a b} (h : Paid g Γ t a = Paid g Γ u b) (d : Paid g Γ t a)
    (eq : t = u) (ty : a = b) : score colour (Eq.mp h d) = score colour d := by
  cases eq; cases ty; rfl

def Cost (d : Accept g Γ a k) (f : Nat → Nat) : Prop :=
  ∀ {Δ r} (hr : Ren Γ Δ r) {x} (v : Paid g Δ x a), score colour (d hr v) = f (score colour v)

theorem call (d : Paid g Γ t (.arr a .ground)) :
    Cost colour (acceptCall d) (fun x => max (localCost colour .ground) (max (score colour d) x)) := by
  intro Δ r hr x v
  unfold acceptCall
  repeat rw [erase]
  all_goals first | rfl | rw [appCost,renamed] | rw [renUp] | rw [subCall] | rw [plugCall] | rw [renVar]

variable {colour} {d : Accept g Γ a k} {f : Nat → Nat}

theorem Cost.rename (h : Cost colour d f) (hr : Ren Γ Δ r) : Cost colour (d.rename hr) f := by
  intro Θ s hs x v
  have e : liftRen s ∘ liftRen r = liftRen (s ∘ r) := by funext i; cases i <;> rfl
  unfold Accept.rename
  repeat rw [erase]
  all_goals first | rfl | exact h (r := s ∘ r) (fun p => hs (hr p)) v | rw [renComp] | rw [e]

theorem Cost.run (h : Cost colour d f) (v : Paid g Γ t a) :
    score colour (d.run v) = f (score colour v) := by
  have e : T.var ∘ liftRen id = T.var := by funext i; cases i <;> rfl
  unfold Accept.run
  repeat rw [forward]
  all_goals first | rfl | apply h | rw [renVar] | rw [e] | rw [subId]

theorem Cost.body (h : Cost colour d f) : score colour d.body = f (localCost colour a) := by
  have e : extend (T.var 0) T.var ∘ liftRen Nat.succ = T.var := by funext i; cases i <;> rfl
  unfold Accept.body
  repeat rw [forward]
  all_goals first | rfl | rw [subRen] | rw [e] | rw [subId] | skip
  let v : Paid g (a::Γ) (.var 0) a := .var rfl
  exact (h (r := Nat.succ) (fun p => p) v).trans (congrArg f (varCost colour _))

def appScore (mode : Bool) (a : Ty) (x y : Nat) (f : Nat → Nat) :=
  max (localCost mode .ground)
    (max (max (localCost mode (C a)) (max x y))
      (max (localCost mode (.arr a .ground)) (f (localCost mode a))))

theorem applyCost (p : Paid g Γ t (.arr b (C a))) (h : Cost colour d f) :
    Cost colour (acceptApply p d) (fun y => appScore colour a (score colour p) y f) := by
  intro Δ r hr x v
  unfold acceptApply
  repeat rw [erase]
  all_goals first | rfl | rw [renUp] | rw [subApply] | rw [plugApply] | rw [renVar] | skip
  all_goals first | rfl | rw [renUp] | rw [renVar] | skip
  simp only [appCost,lamCost]
  erw [appCost colour (p.rename hr) v,renamed colour p hr,Cost.body (d := d.rename hr) (h.rename hr)]
  rfl

variable (colour)

def instScore (j : Nat) (a x : Ty) (y : Nat) :=
  max (if colour then j else Scan.scan j 0 (V x) (V a)) y

theorem instanceCost {j} (x : Ty) (jg : j ≤ g) (v : Paid g Γ t (V (.all j a))) :
    score colour (atInstance x jg v) = instScore colour j a x (score colour v) := by
  unfold atInstance
  erw [erase]
  · cases colour <;> rfl
  · rfl
  · exact encodeInst _ _ _ _ _

theorem numScore (Γ) : score colour (typedNum (g := g) Γ) =
    score colour (typedNum (g := g) []) := by cases colour <;> rfl

/-- Only the score of a value, and how the remainder uses that score,
is needed. A continuation can discard the value entirely. -/
def scan {g Γ m a} (d : CBV g Γ m a) (f : Nat → Nat) : Nat :=
  match d with
  | .var _ => f (localCost colour (V a))
  | @CBV.lam _ _ _ _ u t => f (max (localCost colour (V a))
      (max (localCost colour (C (V u))) (scan t (fun y => max (localCost colour .ground)
        (max (localCost colour (.arr (V u) .ground)) y)))))
  | .app h t => scan h (fun x => scan t (fun y => appScore colour (V a) x y f))
  | .draw => max (localCost colour (.arr N .ground)) (f (score colour (typedNum (g := g) [])))
  | .gen _ u => f (max (localCost colour (V a)) (scan u id))
  | @CBV.spec _ _ _ j b x _ u => scan u (fun y => f (instScore colour j b x y))

structure Metered (d : Typed g Γ m a) (J : (Nat → Nat) → Nat) : Prop where
  code : ∀ {Δ ρ k} (map : Maps Γ Δ ρ) (cont : Accept g Δ (V a) k) (f : Nat → Nat),
    Cost colour cont f → score colour (d.code map cont) = J f
  value : ∀ {Δ ρ} (map : Maps Γ Δ ρ) (v : ValueForm m),
    score colour (d.value map v) = J id

theorem payValue (v : ValueForm m)
    (d : ∀ {Δ ρ}, Maps Γ Δ ρ → Paid g Δ (imageOf ρ m) (V a))
    (n : Nat) (h : ∀ {Δ ρ} (map : Maps Γ Δ ρ), score colour (d map) = n) :
    Metered colour (fromValue v d) (fun f => f n) := by
  constructor
  · intro Δ ρ k map cont f e
    simp only [fromValue]
    rw [erase,Cost.run e,h]
    · exact compileValue v ρ k
    · rfl
  · intro Δ ρ map _
    exact h map

theorem valueScan (d : CBV g Γ m a) (v : ValueForm m) (f : Nat → Nat) :
    scan colour d f = f (scan colour d id) := by
  induction d generalizing f with
  | var | lam | gen => rfl
  | app | draw => contradiction
  | spec x jg u ih =>
    simp only [scan]
    rw [ih v, ih v (fun y => id (instScore colour _ _ x y))]; rfl

theorem pay (d : CBV g Γ m a) : Metered colour d.typed (scan colour d) := by
  induction d with
  | var e =>
    rw [CBV.typed]
    change Metered _ _ (fun f => f _)
    apply payValue
    intro Δ ρ map
    repeat rw [erase]
    all_goals first | rfl | exact (map e).term | apply varCost
  | @lam Γ b a u t ih =>
    rw [CBV.typed]
    change Metered _ _ (fun f => f _)
    apply payValue
    intro Δ ρ map
    erw [lamCost,lamCost]
    let u0 : Paid g (.arr (V u) .ground :: V a :: Δ) (.var 0) (.arr (V u) .ground) :=
      .var rfl
    erw [ih.code (Maps.body map) (acceptCall u0)
      (fun y => max (localCost colour .ground) (max (score colour u0) y))
      (fun hr => call colour u0 hr)]
    rw [show score colour u0 = localCost colour (.arr (V u) .ground) from varCost colour _]
    rfl
  | app h t ih it =>
    rw [CBV.typed]
    constructor
    · intro Δ ρ k map cont f e
      simp only [scan]
      apply ih.code
      intro Θ r hr x v
      repeat rw [erase]
      all_goals first | rfl | apply it.code _ _ _ (applyCost _ (Cost.rename e hr)) | rw [renArg] | rw [plugArg]
    · intro _ _ _ v; contradiction
  | draw =>
    rw [CBV.typed]
    constructor
    · intro Δ ρ k map cont f e
      have hr : Ren Δ (N :: Δ) Nat.succ := fun h => h
      let v := Accept.run (cont.rename hr) (typedNum Δ)
      have p := (Cost.run (Cost.rename e hr) (typedNum Δ)).trans
        (congrArg f (numScore colour Δ))
      exact ((askCost colour (.lam v)).trans (lamCost colour v)).trans
        (congrArg (max (localCost colour (.arr N .ground))) p)
    · intro _ _ _ v; contradiction
  | gen v u ih =>
    rw [CBV.typed]
    change Metered _ _ (fun f => f _)
    apply payValue
    intro Δ ρ map
    erw [genCost]
    erw [ih.value _ v]
    rfl
  | spec x jg u ih =>
    rw [CBV.typed]
    constructor
    · intro Δ ρ k map cont f e
      simp only [scan]
      apply ih.code
      intro Θ r hr t v
      rw [e,instanceCost]
    · intro Δ ρ map v
      simp only [scan]
      rw [instanceCost,ih.value _ v]
      exact (valueScan colour u v _).symm

def finalScore (d : CBV g [] m a) := scan colour d (fun _ => 0)

theorem scoreEq (d : CBV g [] m a) :
    score colour (typedSeed d) = finalScore colour d := by
  unfold typedSeed
  exact (pay colour d).code (Δ := []) (ρ := T.var) (fun {i b} h => by simp at h)
    (k := .z) (by intro Δ r h v hv; exact .z) (fun _ => 0)
    (by intro Δ r hr x v; cases colour <;> rfl)

def width (d : CBV g [] m a) := 3 * finalScore false d + 6

theorem widthEq (d : CBV g [] m a) : guardFor (typedSeed d).proof = width d :=
  congrArg (fun n => 3 * n + 6) (scoreEq false d)

theorem colourEq (d : CBV g [] m a) :
    Factor.used (typedSeed d).proof = finalScore true d := scoreEq true d

end Aperture.Tier.Native.Meter
