import GradedClocks.ClosedOpening.Numerical.Programs
import L2Logic.ConeProgress
import L2Logic.Pi11AccessibilityPR

/-!
# Arithmetic predicates for decorated prefixes

Search terms · cone occupancy | Kleene–Brouwer least member | arbitrary H |
final state | prefix recognition | two-sorted arithmetic | T(x,k)

The prefix test reuses the common-head iteration of the public comparator.
The cone selects a single constituent throughout. In particular a word whose
last Build was refused is eligible, but a failed Wire check gives no prefix.
The formulas use only the PR graph compiler and first-order quantification
over numbers with H as the sole set parameter.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ConeForm
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code
open L2Logic.Arithmetized L2Logic.L2

/-- After all common digits, the first word has been exhausted. -/
def prefixPR : PR 2 :=
  let matched := two (iterate Aperture.Code.skip) (.proj 0) (pair (.proj 0) (.proj 1))
  chooseZero (one first matched) (inc .zero) .zero

/-- A numerical history for the decorated constituent, independently of
whether an arrow-only history with these digits exists. -/
def history (f : PR 2) : Relation 1 := .check (boardWordPR f)

/-- Arguments are (word, box, stack). Positive output distinguishes an
actual final state from a failed prefix. The state carries its cache. -/
def endsAt (f : PR 2) : Relation 3 :=
  .check (eqIf (one (Words.resultPR f (stateCode start)) (.proj 0))
    (inc (pair (.proj 1) (.proj 2))) (inc .zero) .zero)

/-- Arguments are (candidate extension, prefix). -/
def candidates (f : PR 2) : Relation 2 :=
  .and (.check (one (boardWordPR f) (.proj 0)))
    (.check (two prefixPR (.proj 1) (.proj 0)))

def earlier : Relation 2 := .check compareWords

def occupied (f : PR 2) (H : Nat) : Relation 1 :=
  Cone.occupied H (candidates f)
def least (f : PR 2) (H : Nat) : Relation 2 :=
  Cone.least H (candidates f) earlier
def good (f : PR 2) (H : Nat) : Relation 1 :=
  Cone.good H (candidates f) earlier

/-- Every valid history ending with precisely this box and stack has a
good cone. The bound number is the whole candidate prefix code. -/
def T (f : PR 2) (H : Nat) : Relation 2 :=
  .all (.imp (endsAt f) ((good f H).project (fun _ => 0)))

theorem T_setNames (f : PR 2) (H : Nat) : (T f H).setNames = [H,H,H] := rfl

theorem T_scope (f : PR 2) (H : Nat) (ts : Fin 2 → PALogic.Spec.PA.Term) :
    let p := (T f H).compile ts
    IsArith p ∧ p.freeSetVars = [H,H,H] ∧
      (∀ v, v ∈ p.freeNumVars → ∃ i, v ∈ (ts i).vars) ∧
      (∀ x y, y < 11 → SafeSubst0 x (.var y) p) :=
  ⟨Relation.compile_arith _ _, (Relation.compileSetNames _ _).trans (T_setNames f H),
   Relation.compile_numScope _ _, fun x y hy => Relation.compileSafeSmall _ x y hy _⟩

private theorem stripped (i u v : Nat) (h : u ≤ i) :
    (decode (loop (unary Aperture.Code.skip) i (encode u v))).1 = 0 ↔
      unpack u <+: unpack v := by
  induction i generalizing u v with
  | zero =>
    have : u = 0 := by omega
    simp [this,loop,decoded,unpack]
  | succ i ih =>
    cases u with
    | zero =>
      have stop : unary Aperture.Code.skip (encode 0 v) = encode 0 v := by simp [skipPair]
      rw [frozen stop]
      simp [decoded,unpack]
    | succ u =>
      cases v with
      | zero =>
        have stop : unary Aperture.Code.skip (encode (u+1) 0) = encode (u+1) 0 := by simp [skipPair]
        rw [frozen stop]
        simp [decoded,unpack]
      | succ v =>
        by_cases eq : (decode u).1 = (decode v).1
        · rw [loopStep,skipPair]
          simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,eq,ite_true]
          rw [ih _ _ (by have := small u; omega)]
          simp [unpack, List.cons_prefix_cons, eq]
        · have stop : unary Aperture.Code.skip (encode (u+1) (v+1)) = encode (u+1) (v+1) :=
            by simp [skipPair,eq]
          rw [frozen stop]
          simp [decoded,unpack,List.cons_prefix_cons,eq]

theorem prefixPR_exact (u v : Nat) :
    test prefixPR u v = 1 ↔ unpack u <+: unpack v := by
  unfold test prefixPR
  rw [runChoose,runOne,runFirst,runTwo,runPair,runIterate,runInc]
  change (if (decode (loop _ u (encode u v))).1 = 0 then 0+1 else 0) = 1 ↔ _
  simp [stripped u u v (Nat.le_refl _)]

open L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)

section ProofRules
variable {Θ : L2Logic.L2.Form → Prop} {Γ : List L2Logic.L2.Form}
  {H : Nat} {f : PR 2} {ts : Fin 2 → Term}

/-- The number binders of the compiled graph cause no side condition on
the prefix term or on the surrounding assumptions. -/
theorem readT (w : Term) (d : D Θ Γ ((T f H).compile ts))
    (e : D Θ Γ ((endsAt f).compile (Fin.cases w ts))) :
    D Θ Γ ((good f H).compile (fun _ => w)) := by
  let body := Relation.imp (endsAt f) ((good f H).project (fun _ => (0 : Fin 3)))
  have a := Relation.allCompileElim body ts w d
  have p : D Θ Γ (((good f H).project (fun _ => 0)).compile (Fin.cases w ts)) := mp a e
  rw [Relation.projectRead] at p
  have r : (fun _ : Fin 1 => Fin.cases w ts 0) = (fun _ => w) := rfl
  rw [r] at p
  exact p

/-- It suffices to prove goodness for one fresh, otherwise arbitrary,
history variable under the literal final-state hypothesis. -/
theorem proveT (avoid : List Nat)
    (branch : ∀ w, w ∉ avoid → (∀ i, w ∉ (ts i).vars) →
      (∀ p ∈ Γ, w ∉ p.freeNumVars) →
      D Θ (Γ ++ [(endsAt f).compile (Fin.cases (.var w) ts)])
        ((good f H).compile (fun _ => .var w))) :
    D Θ Γ ((T f H).compile ts) := by
  apply Relation.allCompileIntroFresh _ _ avoid
  intro w a b c
  apply introImp
  change D Θ _ (((good f H).project (fun _ => 0)).compile (Fin.cases (.var w) ts))
  rw [Relation.projectRead]
  have r : (fun _ : Fin 1 => Fin.cases (Term.var w) ts 0) = (fun _ => Term.var w) := rfl
  rw [r]
  exact branch w a b c
end ProofRules

section Standard
variable {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)

theorem composeEval {k n : Nat} (p : PR k) (gs : Fin k → PR n) (xs : Fin n → Nat) :
    (composeInputs p gs).eval xs = p.eval (fun i => (gs i).eval xs) := by
  induction p with
  | comp f args _ ih => simp only [composeInputs, PR.eval, ih]
  | _ => rfl

theorem projectHolds {k m : Nat} (p : Relation k) (idx : Fin k → Fin m) (xs : Fin m → Nat) :
    Relation.holds M s (p.project idx) xs ↔ Relation.holds M s p (fun i => xs (idx i)) := by
  induction p generalizing m with
  | check => rfl
  | mem => rw [Relation.project,Relation.holds,Relation.holds,composeEval]; rfl
  | imp p q ih jh => rw [Relation.project,Relation.holds,Relation.holds,ih,jh]
  | neg p ih => rw [Relation.project,Relation.holds,Relation.holds,ih]
  | all p ih =>
    rw [Relation.project,Relation.holds,Relation.holds]
    apply forall_congr' fun a => ?_
    rw [ih]
    have e : (fun i => cons a xs (Relation.liftIndices idx i)) =
        cons a (fun i => xs (idx i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [e]

variable {n d : Nat} {f : PR 2}
  (h : ∀ x a, Good n d x → test f (stateCode x) a = optionStateCode (next n d a x))

/-- Membership in the H part of the constituent cone. -/
def inCone (n d : Nat) (P : Nat → Prop) (w v : Nat) : Prop :=
  P v ∧ Port.legal n d (unpack v) ∧ unpack w <+: unpack v

def minimum (n d : Nat) (P : Nat → Prop) (w v : Nat) : Prop :=
  inCone n d P w v ∧ ∀ u, inCone n d P w u → ¬ before (unpack u) (unpack v)

def goodCone (n d : Nat) (P : Nat → Prop) (w : Nat) : Prop :=
  (∃ v, inCone n d P w v) → ∃ v, minimum n d P w v

include h

theorem history_exact (xs : Fin 1 → Nat) :
    Relation.holds M s (history f) xs ↔ Port.legal n d (unpack (xs 0)) := by
  have e : xs = cons (xs 0) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [history,Relation.holds]
  conv => lhs; rw [e]
  change unary (boardWordPR f) (xs 0) = 1 ↔ _
  simp [boardWordPR_exact n d f h]

theorem member_exact (H : Nat) (xs : Fin 2 → Nat) :
    Relation.holds M s (Cone.member H (candidates f)) xs ↔
      inCone n d (M (s H)) (xs 1) (xs 0) := by
  rw [Cone.member,Relation.holds_and,candidates,Relation.holds_and]
  simp only [Relation.holds,runOne,runTwo,PR.eval,boardWordPR_exact n d f h,prefixPR_exact]
  simp [inCone]

theorem occupied_exact (H : Nat) (xs : Fin 1 → Nat) :
    Relation.holds M s (occupied f H) xs ↔ ∃ v, inCone n d (M (s H)) (xs 0) v := by
  rw [occupied,Cone.occupied,Relation.holds_ex]
  exact exists_congr (fun v => member_exact M s h H (cons v xs))

theorem least_exact (H : Nat) (xs : Fin 2 → Nat) :
    Relation.holds M s (least f H) xs ↔ minimum n d (M (s H)) (xs 1) (xs 0) := by
  rw [least,Cone.least,Relation.holds_and,member_exact M s h,minimum]
  apply and_congr_right
  intro _
  rw [Relation.holds]
  apply forall_congr' fun u => ?_
  rw [Relation.holds,Relation.holds,projectHolds,projectHolds,member_exact M s h]
  apply imp_congr_right
  intro _
  change (¬test compareWords u (xs 0) = 1) ↔ _
  simp [compareExact]

theorem good_exact (H : Nat) (xs : Fin 1 → Nat) :
    Relation.holds M s (good f H) xs ↔ goodCone n d (M (s H)) (xs 0) := by
  change Relation.holds M s (.imp (occupied f H) (.ex (least f H))) xs ↔ _
  rw [Relation.holds,occupied_exact M s h,Relation.holds_ex,goodCone]
  exact imp_congr_right (fun _ => exists_congr (fun v => least_exact M s h H (cons v xs)))

def running (x : Cell) (k : List Frame) : Fin 2 → Nat :=
  Fin.cases (Graded.Code.box (payload.box x))
    (fun _ => Graded.Code.stack (k.map payload.frame))

theorem endsAt_exact (w : Nat) (x : Cell) (k : List Frame) :
    Relation.holds M s (endsAt f) (cons w (running x k)) ↔
      Port.play n d start (unpack w) = some (.run x k) := by
  rw [endsAt,Relation.holds,runEq,runOne,runInc,runPair,runInc]
  change (if unary (Words.resultPR f (stateCode start)) w =
    optionStateCode (some (.run x k)) then 0+1 else 0) = 1 ↔ _
  rw [boardResultPR_exact n d f h start (good_start n d)]
  simp
  exact ⟨fun e => optionStateCode_inj e, congrArg optionStateCode⟩

theorem T_exact (H : Nat) (x : Cell) (k : List Frame) :
    Relation.holds M s (T f H) (running x k) ↔
      ∀ w, Port.play n d start (unpack w) = some (.run x k) →
        goodCone n d (M (s H)) w := by
  rw [T,Relation.holds]
  apply forall_congr' fun w => ?_
  rw [Relation.holds,endsAt_exact M s h,projectHolds,good_exact M s h]
  rfl

/-- Standard number interpretation with arbitrary indexed sets. No
claim of nonstandard graph absoluteness enters the proof. -/
theorem formula_exact (H : Nat) (ts : Fin 2 → Term) (a : PALogic.Spec.PA.Env)
    (x : Cell) (k : List Frame) (e : (fun i => (ts i).eval a) = running x k) :
    ((T f H).compile ts).holdsIndexed M a s ↔
      ∀ w, Port.play n d start (unpack w) = some (.run x k) →
        goodCone n d (M (s H)) w := by
  rw [Relation.compile_holds,e,T_exact M s h]

end Standard

/-- Candidate, next digit, prefix. The residual pair already used by
prefixPR supplies the digit. At the parent itself no digit is present. -/
def nextDigit : Relation 3 :=
  let w : PR 3 := .proj 2
  let v : PR 3 := .proj 0
  let r := one second (two (iterate Aperture.Code.skip) w (pair w v))
  .check (chooseZero r .zero (eqIf (hd r) (.proj 1) (inc .zero) .zero))

def child (f : PR 2) := Cone.restrict (candidates f) nextDigit
def initialSegment : Relation 2 := .check (two prefixPR (.proj 1) (.proj 0))

/-- Here only the two order laws on the unfiltered PR tests remain
premises. No induction or comprehension assumption on H is added. -/
theorem progress (f : PR 2) (H : Nat) (ts : Fin 1 → Term)
    (g : Cone.DigitLaws L2Logic.Pi11CA0.Extra [] initialSegment nextDigit earlier ts) :
    L2Logic.Pi11CA0.Derives
      (.imp ((Relation.all (Cone.good H (child f) earlier)).compile ts)
        ((good f H).compile ts)) :=
  Cone.pi11Progress (g.geometry (.check (one (boardWordPR f) (.proj 0)))) H

private theorem suffixLoop (i u v : Nat) (h : u ≤ i) (a : Nat)
    (p : unpack u <+: unpack v) :
    let r := (decode (loop (unary Aperture.Code.skip) i (encode u v))).2
    (r ≠ 0 ∧ (decode (r-1)).1 = a) ↔ (unpack u ++ [a]) <+: unpack v := by
  induction i generalizing u v with
  | zero =>
    have : u = 0 := by omega
    cases v <;> simp [this,loop,decoded,unpack,List.cons_prefix_cons,eq_comm]
  | succ i ih =>
    cases u with
    | zero =>
      have stop : unary Aperture.Code.skip (encode 0 v) = encode 0 v := by simp [skipPair]
      rw [frozen stop]
      cases v <;> simp [decoded,unpack,List.cons_prefix_cons,eq_comm]
    | succ u =>
      cases v with
      | zero => simp [unpack] at p
      | succ v =>
        rw [unpack,unpack,List.cons_prefix_cons] at p
        rw [loopStep,skipPair]
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,p.1,ite_true]
        have prev := ih _ _ (by have := small u; omega) p.2
        dsimp only at prev
        rw [prev]
        simp [unpack,List.cons_prefix_cons,p.1]

theorem child_exact {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
    {n d : Nat} {f : PR 2}
    (h : ∀ x a, Good n d x → test f (stateCode x) a = optionStateCode (next n d a x))
    (xs : Fin 3 → Nat) :
    Relation.holds M s (child f) xs ↔
      Port.legal n d (unpack (xs 0)) ∧ unpack (xs 2) ++ [xs 1] <+: unpack (xs 0) := by
  rw [child,Cone.restrict,Relation.holds_and,projectHolds,candidates,Relation.holds_and]
  simp only [Relation.holds,runOne,runTwo,PR.eval,boardWordPR_exact n d f h,prefixPR_exact]
  change (((if Port.legal n d (unpack (xs 0)) then 1 else 0) = 1 ∧
    unpack (xs 2) <+: unpack (xs 0)) ∧ Relation.holds M s nextDigit xs) ↔ _
  have step (p : unpack (xs 2) <+: unpack (xs 0)) :
      Relation.holds M s nextDigit xs ↔ unpack (xs 2) ++ [xs 1] <+: unpack (xs 0) := by
    have spec := suffixLoop (xs 2) _ _ (Nat.le_refl _) (xs 1) p
    dsimp only at spec
    rw [← spec]
    simp only [nextDigit,Relation.holds,runChoose,runEq,runOne,runTwo,runPair,runIterate,
      runSecond,runHd,runInc,PR.eval]
    split <;> simp_all
  constructor
  · rintro ⟨⟨l,p⟩,e⟩
    exact ⟨by simpa using l,(step p).mp e⟩
  · rintro ⟨l,e⟩
    have p := (List.prefix_append (unpack (xs 2)) [xs 1]).trans e
    exact ⟨⟨by simp [l],p⟩,(step p).mpr e⟩

/-- External history membership uses both whole-word tests. In contrast,
the induction on cones fixes one constituent before quantifying prefixes. -/
def accepted (n d : Nat) : Relation 1 := .check (acceptedPR n d)

/-- The final-state graph includes the terminal blocked position. -/
def atState (n d : Nat) : Relation 2 :=
  .check (eqIf (one (finalPR n d start) (.proj 0)) (inc (.proj 1)) (inc .zero) .zero)

theorem accepted_exact {U : Type} (M : U → Nat → Prop) (s : IndexEnv U) (n d w : Nat) :
    Relation.holds M s (accepted n d) (cons w Fin.elim0) ↔ Port.accepts n d (unpack w) := by
  change unary (acceptedPR n d) w = 1 ↔ _
  simp [acceptedPR_exact]

theorem atState_exact {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
    (n d w : Nat) (v : Position) :
    Relation.holds M s (atState n d) (cons w (fun _ => stateCode v)) ↔
      play n d start (unpack w) = some v := by
  rw [atState,Relation.holds,runEq,runOne,runInc,runInc]
  change (if unary (finalPR n d start) w = optionStateCode (some v) then 0+1 else 0) = 1 ↔ _
  rw [finalPR_exact]
  simp
  exact ⟨fun e => optionStateCode_inj e, congrArg optionStateCode⟩

/-- The actual transition at the fixed external parameters. -/
def target (n d H : Nat) : Relation 2 := T (boardNextPR n d) H

theorem target_exact {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
    (n d H : Nat) (ts : Fin 2 → Term) (a : PALogic.Spec.PA.Env)
    (x : Cell) (k : List Frame) (e : (fun i => (ts i).eval a) = running x k) :
    ((target n d H).compile ts).holdsIndexed M a s ↔
      ∀ w, Port.play n d start (unpack w) = some (.run x k) →
        goodCone n d (M (s H)) w :=
  formula_exact M s (fun v i _ => boardNextPR_exact n d v i) H ts a x k e

/-- A child is present if any history in the constituent extends through
that digit. This guard is independent of H. -/
def hasChild (f : PR 2) : Relation 2 := .ex (child f)

theorem guarded (f : PR 2) (H : Nat) (ts : Fin 1 → Term)
    (g : Cone.DigitLaws L2Logic.Pi11CA0.Extra [] initialSegment nextDigit earlier ts) :
    L2Logic.Pi11CA0.Derives
      (.imp ((Relation.all (.imp (hasChild f) (Cone.good H (child f) earlier))).compile ts)
        ((good f H).compile ts)) := by
  apply Cone.guardedProgress (g.geometry (.check (one (boardWordPR f) (.proj 0)))) H (hasChild f)
  intro i v
  apply introImp
  exact Relation.existsCompileIntro (child f) (Cone.args i ts) (.var v) (hyp (List.mem_singleton.mpr rfl))

private theorem appendOne {n d : Nat} {s t : Position} {w : Word}
    (p : play n d s w = some t) (a : Nat) :
    play n d s (w ++ [a]) = next n d a t := by
  induction w generalizing s with
  | nil =>
    cases Option.some.inj p
    simp [play]
  | cons u w ih =>
    rw [List.cons_append,play]
    rw [play] at p
    cases j : next n d u s with
    | none => simp [j] at p
    | some s' =>
      rw [j] at p
      exact ih p

theorem hasChild_exact {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
    {n d w a : Nat} {v : Position} (p : play n d start (unpack w) = some v) :
    Relation.holds M s (hasChild (boardNextPR n d)) (cons a (fun _ => w)) ↔
      (next n d a v).isSome = true := by
  rw [hasChild,Relation.holds_ex]
  simp only [child_exact M s (fun v i _ => boardNextPR_exact n d v i)]
  change (∃ u, Port.legal n d (unpack u) ∧ (unpack w ++ [a]) <+: unpack u) ↔ _
  rw [← appendOne p]
  constructor
  · rintro ⟨u,ok,ys,e⟩
    unfold Port.legal at ok
    rw [← e] at ok
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨v',hv,_⟩ := preplay ht
    exact Option.isSome_iff_exists.mpr ⟨v',hv⟩
  · intro ok
    exact ⟨pack (unpack w ++ [a]), by rw [unpack_pack]; exact ok, by simp [unpack_pack]⟩

/-- The same object proof gives a terminal rule with an explicit
no-child premise. A final refusal and an absent Wire child must be
distinguished before using this rule. -/
theorem terminal (f : PR 2) (H : Nat) (ts : Fin 1 → Term)
    (g : Cone.DigitLaws L2Logic.Pi11CA0.Extra [] initialSegment nextDigit earlier ts) :
    L2Logic.Pi11CA0.Derives
      (.imp ((Relation.all (.neg (hasChild f))).compile ts) ((good f H).compile ts)) := by
  change D L2Logic.Pi11CA0.Extra [] _
  apply introImp
  apply mp (lift (guarded f H ts g))
  apply Relation.allCompileIntroFresh _ _ []
  intro i _ _ _
  have none : D L2Logic.Pi11CA0.Extra [((Relation.all (.neg (hasChild f))).compile ts)]
      ((Relation.all (.neg (hasChild f))).compile ts) := hyp (List.mem_singleton.mpr rfl)
  have bad := Relation.allCompileElim (.neg (hasChild f)) ts (.var i) none
  exact mp ((under _ _).ex_falso _ _) bad

/-- Every Build digit is consumed. A refused selection has no following
child and remains in the parent cone as a terminal history. -/
theorem refusal {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
    {n d w a : Nat} {x : Cell} {k : List Frame} {q : Plan} {l : List Cell}
    (p : play n d start (unpack w) = some (.run x (.build q l :: k)))
    (bad : q.build n d l.length a = none) :
    Relation.holds M s (hasChild (boardNextPR n d)) (cons a (fun _ => w)) ∧
    Relation.holds M s (.all (.neg (hasChild (boardNextPR n d))))
      (fun _ => pack (unpack w ++ [a])) := by
  have e := appendOne p a
  rw [refuse a x k bad] at e
  constructor
  · rw [hasChild_exact M s p,refuse a x k bad]
    rfl
  · rw [Relation.holds]
    intro b
    rw [Relation.holds,hasChild_exact M s (w := pack (unpack w ++ [a])) (by rw [unpack_pack]; exact e)]
    exact Bool.false_ne_true

theorem wire_guard {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
    {n d w a : Nat} {x : Cell} {k : List Frame} {st : Raw.Stencil 0} {z : Nat} {r : Bool}
    (p : play n d start (unpack w) = some (.run x (.wire st z r :: k))) :
    Relation.holds M s (hasChild (boardNextPR n d)) (cons a (fun _ => w)) ↔
      a = Raw.wireCode st := by
  rw [hasChild_exact M s p]
  by_cases e : a = Raw.wireCode st <;> simp [next,legalDigit,e]

end Aperture.Graded.Port.Numerical.ConeForm

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.KB L2Logic.Arithmetized

theorem zeroPairReadsBlocked {U : Type} (M : U → Nat → Prop) (s : L2Logic.L2.IndexEnv U)
    (n d w : Nat) :
    Relation.holds M s (ConeForm.endsAt (boardNextPR n d)) (cons w (fun _ => 0)) ↔
      play n d start (unpack w) = some .blocked := by
  rw [ConeForm.endsAt,Relation.holds,runEq,runOne,runInc,runPair,runInc]
  change (if unary (finalPR n d start) w =
    optionStateCode (some .blocked) then 0+1 else 0) = 1 ↔ _
  rw [finalPR_exact]
  simp
  exact ⟨fun e => optionStateCode_inj e, congrArg optionStateCode⟩

theorem refusalReadsZero {U : Type} (M : U → Nat → Prop) (s : L2Logic.L2.IndexEnv U)
    (n d p a : Nat) (gt : d < p) :
    Relation.holds M s (ConeForm.endsAt (boardNextPR n d)) (cons (pack [p,a]) (fun _ => 0)) := by
  rw [zeroPairReadsBlocked,← Controls.outcome]
  exact (Controls.refusedThenAbsent n d p a 0 gt).1

theorem noZeroRun (x : Cell) (k : List Frame) : stateCode (.run x k) ≠ 0 := by
  intro h
  have e := stateCode_inj (s:=.run x k) (t:=.blocked) h
  cases e

end Aperture.Graded.Port.Numerical
