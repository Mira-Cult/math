import GradedClocks.Internal.ApertureOracleDescent
import GradedClocks.Internal.ApertureWitnessBounce

/-! Exact scan of the pre-CPS typing tree. No construction of the
substituted CPS term or its list of contexts is needed to compute H.
The result is the stock prescribed aperture, not a minimum aperture. -/

namespace Aperture.Pure.Scan
open Aperture.Syntax
variable {Γ Δ Θ : List Proper} {r s : Nat → Nat} {a b : Proper} {k t : T}

-- Separate the maximum of the starting context. A fresh variable's
-- type is covered by the surrounding lambda, and bump preserves size.
def core {Γ t a} (d : Deriv Γ t a) : Nat :=
  match d with
  | .var _ | .z => size a
  | .lam b => max (size a) (core b)
  | .app f x => max (size a) (max (core f) (core x))
  | .q k => max (size a) (core k)
  | .gen b => max (size a) (core b)
  | @Deriv.spec _ _ u x h =>
    max (size a) (max (size u) (max (size x.body) (core h)))

theorem rename (d : Deriv Γ t a) (h : Ren Γ Δ r) :
    core (d.rename h) = core d := by
  induction d generalizing Δ r with
  | gen d ih =>
    simp only [core,Deriv.rename]
    rw [ih (Ren.map h _)]
  | _ => simp_all [core,Deriv.rename]

theorem ge5 (l : List Judgment) : 5 ≤ H l := by
  induction l with
  | nil => decide
  | cons j l ih => rw [H]; omega

theorem append (l r : List Judgment) : H (l ++ r) = max (H l) (H r) := by
  induction l with
  | nil => simp [H, Nat.max_eq_right (ge5 r)]
  | cons j l ih => simp only [List.cons_append,H,ih,Nat.max_assoc]

theorem weakSize (p o c d : Nat) (a : Proper) :
    size (Syntax.weaken p o c d a) = size a := by
  induction a generalizing c d with
  | all b a ih => cases b <;> simp [size,Syntax.weaken,ih]
  | _ => simp_all [size,Syntax.weaken]

theorem bumpMax (op : Bool) (Γ : List Proper) :
    maximum (Γ.map (bump op)) = maximum Γ := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    rw [List.map_cons,maximum,maximum,ih,bump,weakSize]

theorem idem (x y : Nat) : max x (max x y) = max x y := by omega

theorem subleft (x y : Proper) (n : Nat) :
    max (size x) (max n (size (.arr x y))) = max n (size (.arr x y)) := by
  simp only [size]
  omega

theorem correct (d : Deriv Γ t a) : H d.rows = max 5 (max (maximum Γ) (core d)) := by
  induction d <;> simp only [Deriv.rows,core,H,maximum,Option.map,Option.getD,append,
    specialized,specializeAt,specSize] <;>
    simp_all [maximum,bumpMax,Nat.max_assoc,Nat.max_left_comm,Nat.max_comm,idem,subleft]

-- The CPS proof rewrites its term and type indices. Transport in
-- those indices does not add any annotation to the derivation.
theorem erase {t u a b} (h : Deriv Γ t a = Deriv Γ u b) (d : Deriv Γ u b)
    (eq : t = u) (ty : a = b) : core (Eq.mpr h d) = core d := by
  cases eq; cases ty; rfl

theorem forward {t u a b} (h : Deriv Γ t a = Deriv Γ u b) (d : Deriv Γ t a)
    (eq : t = u) (ty : a = b) : core (Eq.mp h d) = core d := by
  cases eq; cases ty; rfl

-- A continuation has a numerical action on the height of the value
-- it receives. This law must hold after *every* allowed renaming.
def Cost (d : Accept Γ a k) (f : Nat → Nat) : Prop :=
  ∀ {Δ r} (hr : Ren Γ Δ r) {x} (v : Deriv Δ x a), core (d hr v) = f (core v)

theorem call (d : Deriv Γ t (.arr a .ground)) :
    Cost (acceptCall d) (fun x => max (size .ground) (max (core d) x)) := by
  intro Δ r hr x v
  unfold acceptCall
  repeat rw [erase]
  all_goals first | rfl | rw [core,rename] | rw [renUp] | rw [subCall] | rw [plugCall] | rw [renVar]

variable {d : Accept Γ a k} {f : Nat → Nat}

theorem Cost.rename (h : Cost d f) (hr : Ren Γ Δ r) : Cost (d.rename hr) f := by
  intro Θ s hs x v
  have e : liftRen s ∘ liftRen r = liftRen (s ∘ r) := by funext i; cases i <;> rfl
  unfold Accept.rename
  repeat rw [erase]
  all_goals first | rfl | exact h (r := s ∘ r) (fun g => hs (hr g)) v | rw [renComp] | rw [e]

theorem Cost.run (h : Cost d f) (v : Deriv Γ t a) : core (d.run v) = f (core v) := by
  have e : T.var ∘ liftRen id = T.var := by funext i; cases i <;> rfl
  unfold Accept.run
  repeat rw [forward]
  all_goals first | rfl | apply h | rw [renVar] | rw [e] | rw [subId]

theorem Cost.body (h : Cost d f) : core d.body = f (size a) := by
  have e : extend (T.var 0) T.var ∘ liftRen Nat.succ = T.var := by funext i; cases i <;> rfl
  unfold Accept.body
  repeat rw [forward]
  all_goals first | rfl | apply h | rw [subRen] | rw [e] | rw [subId]

def appScore (a : Proper) (funScore argScore : Nat) (f : Nat → Nat) :=
  max (size .ground)
    (max (max (size (C a)) (max funScore argScore))
      (max (size (.arr a .ground)) (f (size a))))

theorem applyCost (g : Deriv Γ t (.arr b (C a))) (h : Cost d f) :
    Cost (acceptApply g d) (fun y => appScore a (core g) y f) := by
  intro Δ r hr x v
  unfold acceptApply
  repeat rw [erase]
  all_goals first | rfl | rw [renUp] | rw [subApply] | rw [plugApply] | rw [renVar] | skip
  all_goals first | rfl | rw [renUp] | rw [renVar] | skip
  simp only [core]
  erw [Scan.rename g hr,Cost.body (d := d.rename hr) (h.rename hr)]
  rfl

def instScore (a : Proper) (x : Argument) (y : Nat) :=
  max (size (normalize (VA x) (V a))) (max (size (V a)) (max (size (VA x).body) y))

theorem instanceCost (x) (v : Deriv Γ t (V (.all x.operator a))) :
    core (atInstance x v) = instScore a x (core v) := by
  unfold atInstance
  rw [erase]
  · cases x <;> rfl
  · rfl
  · exact vNorm x a

theorem numScore (Γ) : core (typedNum Γ) = core (typedNum []) := by rfl

-- Interpret application with the result type of both intermediate
-- continuations. Specialization counts its actual normalized result,
-- the uninstantiated body and the argument, just as Syntax.H does.
def scan {Γ m a} (d : CBV Γ m a) (f : Nat → Nat) : Nat :=
  match d with
  | .var _ => f (size (V a))
  | @CBV.lam _ _ _ u t => f (max (size (V a))
      (max (size (C (V u))) (scan t (fun y => max (size .ground)
        (max (size (.arr (V u) .ground)) y)))))
  | .app h t => scan h (fun x => scan t (fun y => appScore (V a) x y f))
  | .draw => max (size .ground) (max (size (.arr N .ground)) (f (core (typedNum []))))
  | .gen _ u => f (max (size (V a)) (scan u id))
  | @CBV.spec _ _ b x u => scan u (fun y => f (instScore b x y))

variable {m : S}

structure Paid (d : Typed Γ m a) (J : (Nat → Nat) → Nat) : Prop where
  code : ∀ {Δ ρ k} (map : Maps Γ Δ ρ) (cont : Accept Δ (V a) k) (f : Nat → Nat),
    Cost cont f → core (d.code map cont) = J f
  value : ∀ {Δ ρ} (map : Maps Γ Δ ρ) (v : ValueForm m),
    core (d.value map v) = J id

theorem payValue (v : ValueForm m)
    (d : ∀ {Δ ρ}, Maps Γ Δ ρ → Deriv Δ (imageOf ρ m) (V a))
    (n : Nat) (h : ∀ {Δ ρ} (map : Maps Γ Δ ρ), core (d map) = n) :
    Paid (fromValue v d) (fun f => f n) := by
  constructor
  · intro Δ ρ k map cont f e
    simp only [fromValue]
    rw [erase,Cost.run e,h]
    · exact compileValue v ρ k
    · rfl
  · intro Δ ρ map _
    exact h map

theorem valueScan (d : CBV Γ m a) (v : ValueForm m) (f : Nat → Nat) :
    scan d f = f (scan d id) := by
  induction d generalizing f with
  | var | lam | gen => rfl
  | app | draw => contradiction
  | spec x u ih =>
    simp only [scan]
    rw [ih v, ih v (fun y => id (instScore _ x y))]; rfl

-- Simultaneously audit code and value forms against CBV.typed.
theorem pay (d : CBV Γ m a) : Paid d.typed (scan d) := by
  induction d with
  | var e =>
    rw [CBV.typed]
    change Paid _ (fun f => f _)
    apply payValue
    intro Δ ρ map
    repeat rw [erase]
    all_goals first | rfl | exact (map e).term
  | @lam Γ b a u t ih =>
    rw [CBV.typed]
    change Paid _ (fun f => f _)
    apply payValue
    intro Δ ρ map
    simp only [core]
    let u0 : Deriv (.arr (V u) .ground :: V a :: Δ) (.var 0) (.arr (V u) .ground) :=
      .var rfl
    erw [ih.code (Maps.body map) (acceptCall u0)
      (fun y => max (size .ground) (max (core u0) y)) (fun hr => call u0 hr)]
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
      simp only [scan,core]
      erw [Cost.run (Cost.rename e _),numScore]
    · intro _ _ _ v; contradiction
  | gen v u ih =>
    rw [CBV.typed]
    change Paid _ (fun f => f _)
    apply payValue
    intro Δ ρ map
    simp only [core]
    erw [ih.value _ v]
  | spec x u ih =>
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
      exact (valueScan u v _).symm

-- The final continuation discards its value and contributes zero.
def height (d : CBV [] m a) := max 5 (scan d (fun _ => 0))

theorem heightEq (d : CBV [] m a) :
    H (typedSeed d).rows = height d := by
  rw [correct]
  unfold typedSeed
  exact congrArg (max 5) ((Nat.zero_max _).trans
    ((pay d).code (Δ := []) (ρ := T.var) (fun {i b} h => by simp at h) (k := .z)
      (by intro Δ r h v hv; exact .z) (fun _ => 0) (by intro Δ r hr x v; rfl)))

theorem exactScan (d : CBV [] m a) :
    Width.aperture ((typedSeed d).rows.map Judgment.row) = 32 * (height d + 1) := by
  rw [Width.aperture,Syntax.exactScan,heightEq]

def naturals : CBV [] Oracle.Natural.term Online.I :=
  Online.seedTyped (Online.library Online.Control.less) Oracle.Natural.source.typed.translate.code

theorem naturalEq : H Oracle.Natural.typing.rows = height naturals := heightEq naturals

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem concrete : height naturals = 39 := by decide +kernel
theorem full : H Oracle.Natural.typing.rows = 39 := naturalEq.trans concrete
theorem concreteWidth : Width.aperture (Oracle.Natural.typing.rows.map Judgment.row) = 1280 := by
  rw [Width.aperture,Syntax.exactScan,full]
end Aperture.Pure.Scan

namespace Aperture.Bridge
open Pure.Oracle.Natural (typing)

-- Numeric front end for the existing Stages index. These definitions
-- do not materialize a dialogue, invoke the oracle, or run the proof.
def witnessTyped (p : PR 2) (w : Pure.Oracle.Source) :=
  Pure.Online.seedTyped (Pure.Online.library p) w.typed.translate.code

def witnessIndex (p : PR 2) (w : Pure.Oracle.Source) :=
  32 * (Pure.Scan.height (witnessTyped p w) + 1)

theorem witnessFits (p : PR 2) (w : Pure.Oracle.Source) :
    (Factor.program (Pure.typedSeed (witnessTyped p w))).width ≤ witnessIndex p w := by
  have h := Factor.scan (Pure.typedSeed (witnessTyped p w))
  rw [Pure.Scan.heightEq] at h
  exact h

theorem witnessExact {rep : Representation} (s : Stages rep) (i : Input rep) :
    s.index i = witnessIndex i.code
      (s.extracted (s.extract (s.stabilize (s.extensionality i)))) :=
  Pure.Scan.exactScan (s.readerTyped (s.seed i))

def Counter.index (p : PR 2) (w : Counter.Negative p) :=
  witnessIndex p (Counter.discharge p w)

theorem Counter.fits {rep : Representation} (back : Backend)
    (lower : Counter.Lowering rep) (i : Input rep) :
    ((Counter.assemble back lower).program i).width ≤ Counter.index i.code (lower i) := by
  have h := (Counter.assemble back lower).fitsIndex i
  rw [witnessExact] at h
  exact h

theorem naturalWidth : (Factor.program typing).width ≤ 1280 := by
  have h := Factor.scan typing
  rw [Pure.Scan.full] at h
  exact h

theorem naturalBound (back : Backend) :
    Tree.Below (Descent.descent Pure.Online.Control.order) (cap 1280 false) := by
  have h := (Pure.Oracle.Natural.clock back).2.2
  rw [Pure.Scan.full] at h
  exact h

end Aperture.Bridge

namespace Aperture.Bridge.Counter.Bounce

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem correctedIndex : Counter.index edge proof = 1408 := by decide +kernel

end Aperture.Bridge.Counter.Bounce
