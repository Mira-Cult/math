import L2Logic.ACA0CertificateCode
import L2Logic.CodedRCA0
import ArithmeticCoding.ProgramIndex
import OrdinalAnalysisAdaptersTransfer436.DescentSource

/-!
# Relative primitive recursive tests for the RCA₀ interpretation
Search terms · oracle computation | paired existential tests | guarded comprehension |
bounded collection | small formulas | relative primitive recursion

At a bounded quantifier all successful computations can be collected
at a single sufficiently late stage. We use this form of collection to
compile the *actual* prenex and bounded grammars of the certificate checker.
Complementarity of the two output tests for Δ₁ comprehension uses the
equivalence premise of that very axiom. No computable selection of proofs
or test witnesses is involved.

The specification is in the standard numbers, uniformly in the oracle.
This pass does not yet give a derivation of the specification inside
IΣ₁(f), nor an elimination of WKL.
-/
set_option autoImplicit false

namespace Ground.Relative

open Aperture.Bridge L2Logic L2Logic.L2
open PALogic.Spec.PA (Env Term)

variable {n : Nat}
abbrev Stream := Nat → Nat
abbrev Vec (k : Nat) := Fin k → Nat

def inc (a : RPR n) : RPR n := .comp .succ (fun _ => a)

def op (p : PR 2) (a b : RPR n) := Small.Op.app₂ (.embed p) a b

theorem op_eval (p : PR 2) (a b : RPR n) (f : Stream) (v : Vec n) :
    (op p a b).eval f v = test p (a.eval f v) (b.eval f v) := by
  rw [op, Small.Op.evApp₂, Small.Op.run, RPR.embed_eval]
  rfl

def prod : PR 2 := .recN .zero (Aperture.Code.add (.proj 0) (.proj 2))

theorem prod_eval (x y : Nat) : test prod x y = y*x := by
  induction x with
  | zero => exact (Nat.mul_zero _).symm
  | succ x ih =>
    change (Aperture.Code.add (.proj 0) (.proj 2) : PR 3).eval
      (cons (test prod x y) (cons x (cons y Fin.elim0))) = _
    rw [Aperture.Code.runAdd, Nat.mul_succ]
    exact congrArg (· + y) ih

def lift (a : RPR n) : RPR (n+1) := .comp a (fun i => .proj i.succ)

theorem lift_eval (a : RPR n) (f : Stream) (i : Nat) (v : Vec n) :
    (lift a).eval f (cons i v) = a.eval f v := by
  simp [lift, RPR.eval, cons]

def assemble (all : Bool) (a b : RPR n) :=
  op (if all then Aperture.Code.plus else prod) a b

def fold (all : Bool) (p : RPR (n+1)) : RPR (n+1) :=
  .recN (if all then .zero else inc .zero) (assemble all (.proj 0) (lift p))

def scan (all : Bool) (t : RPR n) (p : RPR (n+1)) : RPR n :=
  .comp (fold all p) (Fin.cases t (fun i => .proj i))

theorem scan_eval (all : Bool) (t : RPR n) (p : RPR (n+1)) (f : Stream) (v : Vec n) :
    (scan all t p).eval f v = (fold all p).eval f (cons (t.eval f v) v) := by
  rw [scan, RPR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => rfl) i

theorem fold_next (all : Bool) (p : RPR (n+1)) (f : Stream) (v : Vec n) (k : Nat) :
    (fold all p).eval f (cons (k+1) v) =
      test (if all then Aperture.Code.plus else prod)
        ((fold all p).eval f (cons k v)) (p.eval f (cons k v)) := by
  let z := (fold all p).eval f (cons k v)
  change (assemble all (.proj 0) (lift p)).eval f (cons z (cons k v)) = _
  rw [assemble, op_eval, lift_eval]
  rfl

theorem scanAll (t : RPR n) (p : RPR (n+1)) (f : Stream) (v : Vec n) :
    (scan true t p).eval f v = 0 ↔ ∀ i < t.eval f v, p.eval f (cons i v) = 0 := by
  rw [scan_eval]
  generalize t.eval f v = k
  induction k with
  | zero => exact iff_of_true rfl (fun i hi => False.elim (Nat.not_lt_zero _ hi))
  | succ k ih =>
    rw [fold_next, ite_eq_left rfl, Aperture.Code.runPlus, Nat.add_eq_zero_iff, ih]
    exact ⟨fun ⟨q,h⟩ i hi => if e : i = k then e.symm ▸ q else h i (by omega),
      fun h => ⟨h k (by omega), fun i hi => h i (by omega)⟩⟩

theorem scanSome (t : RPR n) (p : RPR (n+1)) (f : Stream) (v : Vec n) :
    (scan false t p).eval f v = 0 ↔ ∃ i < t.eval f v, p.eval f (cons i v) = 0 := by
  rw [scan_eval]
  generalize t.eval f v = k
  induction k with
  | zero => exact iff_of_false (by exact Nat.succ_ne_zero 0) (by simp)
  | succ k ih =>
    rw [fold_next, ite_eq_right (by decide), prod_eval, Nat.mul_eq_zero, ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨k, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = k
      · exact .inl (e ▸ h)
      · exact .inr ⟨i, by omega, h⟩

/-- A pair of existential tests, each with numerical witness first and argument second.
Zero is success. Guarding is relative to the supplied oracle. -/
structure Pair where
  yes : RPR 2
  no : RPR 2

def Hit (f : Stream) (q : RPR 2) (i : Nat) : Prop :=
  ∃ s, q.eval f (cons s (cons i Fin.elim0)) = 0

def Member (f : Stream) (c : Pair) (i : Nat) := Hit f c.yes i
def Guard (f : Stream) (c : Pair) := ∀ i, Hit f c.no i ↔ ¬Member f c i

/-- Sound upon success and permanently successful from some stage on if true. -/
structure Stage (q : Nat → Nat) (P : Prop) : Prop where
  sound : ∀ s, q s = 0 → P
  complete : P → ∃ k, ∀ s ≥ k, q s = 0

theorem Stage.iff {q : Nat → Nat} {P Q : Prop} (h : Stage q P) (e : P ↔ Q) :
    Stage q Q :=
  ⟨fun s hs => e.mp (h.sound s hs), fun hQ => h.complete (e.mpr hQ)⟩

theorem Stage.ofExact {q : Nat → Nat} {P : Prop} (h : ∀ s, q s = 0 ↔ P) :
    Stage q P := ⟨fun s => (h s).mp, fun hp => ⟨0, fun s _ => (h s).mpr hp⟩⟩

theorem Stage.hit {q : Nat → Nat} {P : Prop} (h : Stage q P) :
    (∃ k, q k = 0) ↔ P := by
  refine ⟨fun ⟨s,hs⟩ => h.sound s hs, fun hp => ?_⟩
  obtain ⟨k,hk⟩ := h.complete hp
  exact ⟨k,hk k (Nat.le_refl k)⟩

theorem Stage.collect {q : Nat → Nat → Nat} {P : Nat → Prop}
    (h : ∀ i, Stage (q i) (P i)) (k : Nat) (hp : ∀ i < k, P i) :
    ∃ m, ∀ s ≥ m, ∀ i < k, q i s = 0 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih fun i hi => hp i (by omega)
    obtain ⟨l,hl⟩ := (h k).complete (hp k (by omega))
    refine ⟨max m l, fun s hs i hi => ?_⟩
    by_cases e : i = k
    · subst i
      exact hl s (by omega)
    · exact hm s (by omega) i (by omega)

variable {f : Stream} {v : Nat → Vec n}

def Tests (f : Stream) (v : Nat → Vec n) (p : RPR n) (P : Prop) :=
  Stage (fun s => p.eval f (v s)) P

theorem testsAll {P : Nat → Prop} {t : RPR n} {p : RPR (n+1)} {k : Nat}
    (e : ∀ s, t.eval f (v s) = k)
    (h : ∀ i, Tests f (fun s => cons i (v s)) p (P i)) :
    Tests f v (scan true t p) (∀ i < k, P i) := by
  constructor
  · intro s hs i hi
    exact (h i).sound s ((scanAll _ _ _ _).mp hs i (by rwa [e]))
  · intro hall
    obtain ⟨m,hm⟩ := Stage.collect h k hall
    exact ⟨m, fun s hs => (scanAll _ _ _ _).mpr (by rw [e]; exact hm s hs)⟩

theorem testsSome {P : Nat → Prop} {t : RPR n} {p : RPR (n+1)} {k : Nat}
    (e : ∀ s, t.eval f (v s) = k)
    (h : ∀ i, Tests f (fun s => cons i (v s)) p (P i)) :
    Tests f v (scan false t p) (∃ i < k, P i) := by
  constructor
  · intro s hs
    obtain ⟨i,hi,hq⟩ := (scanSome _ _ _ _).mp hs
    exact ⟨i, by rwa [e] at hi, (h i).sound s hq⟩
  · rintro ⟨i,hi,hp⟩
    obtain ⟨m,hm⟩ := (h i).complete hp
    exact ⟨m, fun s hs => (scanSome _ _ _ _).mpr ⟨i, by rwa [e], hm s hs⟩⟩

theorem testsExists {P : Nat → Prop} {t : RPR n} {p : RPR (n+1)}
    (e : ∀ s, t.eval f (v s) = s)
    (h : ∀ i, Tests f (fun s => cons i (v s)) p (P i)) :
    Tests f v (scan false t p) (∃ i, P i) := by
  constructor
  · intro s hs
    obtain ⟨i,_,hq⟩ := (scanSome _ _ _ _).mp hs
    exact ⟨i, (h i).sound s hq⟩
  · rintro ⟨i,hp⟩
    obtain ⟨m,hm⟩ := (h i).complete hp
    refine ⟨max m (i+1), fun s hs => (scanSome _ _ _ _).mpr ⟨i, ?_, hm s (by omega)⟩⟩
    rw [e]
    omega

theorem testsAnd {P Q : Prop} {p q : RPR n}
    (hp : Tests f v p P) (hq : Tests f v q Q) :
    Tests f v (assemble true p q) (P ∧ Q) := by
  have e (s) : (assemble true p q).eval f (v s) = 0 ↔
      q.eval f (v s) = 0 ∧ p.eval f (v s) = 0 := by
    rw [assemble, ite_eq_left rfl, op_eval, Aperture.Code.runPlus, Nat.add_eq_zero_iff]
  constructor
  · intro s hs
    obtain ⟨hsq,hsp⟩ := (e s).mp hs
    exact ⟨hp.sound s hsp,hq.sound s hsq⟩
  · rintro ⟨a,b⟩
    obtain ⟨k,hk⟩ := hp.complete a
    obtain ⟨l,hl⟩ := hq.complete b
    exact ⟨max k l, fun s hs => (e s).mpr ⟨hl s (by omega), hk s (by omega)⟩⟩

theorem testsOr {P Q : Prop} {p q : RPR n}
    (hp : Tests f v p P) (hq : Tests f v q Q) :
    Tests f v (assemble false p q) (P ∨ Q) := by
  have e (s) : (assemble false p q).eval f (v s) = 0 ↔
      q.eval f (v s) = 0 ∨ p.eval f (v s) = 0 := by
    rw [assemble, ite_eq_right (by decide), op_eval, prod_eval, Nat.mul_eq_zero]
  constructor
  · intro s hs
    exact Or.symm (((e s).mp hs).imp (hq.sound s) (hp.sound s))
  · rintro (a|b)
    · obtain ⟨k,hk⟩ := hp.complete a
      exact ⟨k, fun s hs => (e s).mpr (.inr (hk s hs))⟩
    · obtain ⟨l,hl⟩ := hq.complete b
      exact ⟨l, fun s hs => (e s).mpr (.inl (hl s hs))⟩

/-- The numerical registers may be arbitrary terms.
The stage tracks the bound on all searches in the current test. -/
structure Args (k : Nat) where
  stage : RPR k
  number : Nat → RPR k

def Args.bind (a : Args n) (x : Nat) : Args (n+1) :=
  ⟨lift a.stage, fun y => if y = x then .proj 0 else lift (a.number y)⟩

structure Models (f : Stream) (v : Nat → Vec n) (a : Args n) (e : Env) : Prop where
  clock : ∀ s, a.stage.eval f (v s) = s
  env : ∀ x s, (a.number x).eval f (v s) = e x

variable {a : Args n} {e : Env}

theorem Models.bind (h : Models f v a e) (x i : Nat) :
    Models f (fun s => cons i (v s)) (a.bind x) (e.update x i) := by
  constructor
  · exact fun s => (lift_eval ..).trans (h.clock s)
  · intro y s
    by_cases hy : y = x
    · simp [Args.bind, Env.update, hy, RPR.eval, cons]
    · simpa only [Args.bind, Env.update, ite_eq_right hy, lift_eval] using h.env y s

def term (a : Args n) : Term → RPR n
  | .var j => a.number j
  | .zero => .zero
  | .succ t => inc (term a t)
  | .add t u => op Aperture.Code.plus (term a u) (term a t)
  | .mul t u => op prod (term a u) (term a t)

theorem Models.term_eval (h : Models f v a e) (t : Term) (s : Nat) :
    (term a t).eval f (v s) = t.eval e := by
  induction t with
  | var j => exact h.env j s
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih
  | add t u ih jh => rw [term, op_eval, Aperture.Code.runPlus, ih, jh, Term.eval]
  | mul t u ih jh => rw [term, op_eval, prod_eval, ih, jh, Term.eval]

/-- The positive test means truth. A negative test produces evidence of falsity. -/
def side (b : Bool) (P : Prop) : Prop := if b then P else ¬P

def atom (lt b : Bool) : PR 2 :=
  (if lt then Aperture.Code.ltIf else Aperture.Code.eqIf) (.proj 0) (.proj 1)
    (if b then .zero else Aperture.Code.inc .zero)
    (if b then Aperture.Code.inc .zero else .zero)

theorem atom_eval (lt b : Bool) (x y : Nat) :
    test (atom lt b) x y = 0 ↔ side b (if lt then x < y else x = y) := by
  cases lt <;> cases b <;> unfold atom test <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      Aperture.Code.runEq, Aperture.Code.runLt, Aperture.Code.runInc, side, PR.eval, cons,
      Fin.cases_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ] <;>
    (by_cases he : x = y <;> by_cases hl : x < y <;> simp_all)

def seen (q : RPR 2) (t : RPR n) (w : RPR n) :=
  scan false t (Small.Op.app₂ q (.proj 0) (lift w))

theorem seen_tests (h : Models f v a e) (q : RPR 2) (t : Term) :
    Tests f v (seen q a.stage (term a t)) (Hit f q (t.eval e)) := by
  apply testsExists (P := fun i => q.eval f (cons i (cons (t.eval e) Fin.elim0)) = 0) h.clock
  intro i
  apply Stage.ofExact
  intro s
  rw [Small.Op.evApp₂, lift_eval, h.term_eval]
  exact Iff.rfl

def bounded (r : Nat → Pair) {m : Nat} (a : Args m) (b : Bool) : L2.Form → RPR m
  | .eq t u => op (atom false b) (term a t) (term a u)
  | .lt t u => op (atom true b) (term a t) (term a u)
  | .mem t X => seen (if b then (r X).yes else (r X).no) a.stage (term a t)
  | .imp p q => assemble (!b) (bounded r a (!b) p) (bounded r a b q)
  | .neg p => bounded r a (!b) p
  | .all0 x (.imp (.lt (.var _) t) p) =>
      scan b (term a t) (bounded r (a.bind x) b p)
  | _ => inc .zero

variable {r : Nat → Pair}

theorem bounded_tests (g : ∀ j, Guard f (r j)) (p : L2.Form) (hp : RCA0.Bounded p)
    (h : Models f v a e) (b : Bool) :
    Tests f v (bounded r a b p) (side b (p.holdsIndexed (Member f) e r)) := by
  fun_induction RCA0.boundedCheck p generalizing n e b
  case case1 =>
    rw [bounded]
    apply Stage.ofExact
    intro s
    simp only [op_eval, h.term_eval, atom_eval, L2.Form.holdsIndexed, Bool.false_eq_true, ite_false]
  case case2 =>
    rw [bounded]
    apply Stage.ofExact
    intro s
    simp only [op_eval, h.term_eval, atom_eval, L2.Form.holdsIndexed, ite_true]
  case case3 t j =>
    rw [bounded]
    cases b
    · exact (seen_tests h (r j).no t).iff (g j _)
    · exact seen_tests h (r j).yes t
  case case4 p q ih jh =>
    rw [bounded, L2.Form.holdsIndexed]
    cases b
    · exact (testsAnd (ih hp.1 h true) (jh hp.2 h false)).iff
        (by simp [side])
    · exact (testsOr (ih hp.1 h false) (jh hp.2 h true)).iff
        (by by_cases z : p.holdsIndexed (Member f) e r <;> simp [side, z])
  case case5 p ih =>
    rw [bounded, L2.Form.holdsIndexed]
    exact (ih hp h (!b)).iff (by cases b <;> simp [side])
  case case6 x y t p ih =>
    obtain ⟨⟨rfl,hx⟩,ok⟩ := hp
    rw [bounded]
    have E : L2.Form.holdsIndexed (Member f) e r
        (.all0 x (.imp (.lt (.var x) t) p)) ↔
        ∀ i < t.eval e, p.holdsIndexed (Member f) (e.update x i) r := by
      simp only [L2.Form.holdsIndexed, Term.eval,
        PALogic.PATrace.eval_update_of_not_mem e t x _ hx, Env.update, ite_true]
    cases b
    · apply (testsSome (h.term_eval t) (fun i => ih ok (h.bind x i) false)).iff
      simp [side, E]
    · exact (testsAll (h.term_eval t) (fun i => ih ok (h.bind x i) true)).iff E.symm
  case case7 =>
    simp_all [RCA0.Bounded]

def sigma (r : Nat → Pair) {m : Nat} (a : Args m) : L2.Form → RPR m
  | .neg (.all0 x (.neg p)) => scan false a.stage (sigma r (a.bind x) p)
  | p => bounded r a true p

def piNegative (r : Nat → Pair) {m : Nat} (a : Args m) : L2.Form → RPR m
  | p@(.all0 x q) => if RCA0.boundedCheck p then bounded r a false p
      else scan false a.stage (piNegative r (a.bind x) q)
  | p => bounded r a false p

theorem sigma_tests (g : ∀ j, Guard f (r j)) (p : L2.Form) (hp : RCA0.SigmaOne p)
    (h : Models f v a e) :
    Tests f v (sigma r a p) (p.holdsIndexed (Member f) e r) := by
  fun_induction RCA0.sigmaCheck p generalizing n e
  case case1 x p ih =>
    simp only [RCA0.SigmaOne, RCA0.Bounded, false_or] at hp
    rw [sigma]
    apply (testsExists h.clock (fun i => ih hp (h.bind x i))).iff
    simp [L2.Form.holdsIndexed]
  case case2 =>
    simp_all only [sigma, RCA0.SigmaOne]
    exact bounded_tests g _ hp h true

theorem piNegative_tests (g : ∀ j, Guard f (r j)) (p : L2.Form) (hp : RCA0.PiOne p)
    (h : Models f v a e) :
    Tests f v (piNegative r a p) (¬ p.holdsIndexed (Member f) e r) := by
  fun_induction RCA0.piCheck p generalizing n e
  case case1 x p ih =>
    rw [piNegative]
    split
    · rename_i hb
      exact bounded_tests g _ ((RCA0.boundedExact _).mp hb) h false
    · rename_i hb
      have ok := Or.resolve_left hp (mt (RCA0.boundedExact _).mpr hb)
      apply (testsExists h.clock (fun i => ih ok (h.bind x i))).iff
      simp [L2.Form.holdsIndexed]
  case case2 =>
    simp_all only [piNegative, RCA0.PiOne]
    exact bounded_tests g _ hp h false

/-- The two ports are the search stage and the varied number variable.
Each occurrence of another numerical parameter is compiled into a constant. -/
def ports (x : Nat) (e : Env) : Args 2 :=
  ⟨.proj 0, fun j => if j = x then .proj 1 else .embed (Aperture.Code.constant (e j))⟩

theorem ports_models (f : Stream) (x : Nat) (e : Env) (i : Nat) :
    Models f (fun s => cons s (cons i Fin.elim0)) (ports x e) (e.update x i) := by
  constructor
  · exact fun _ => rfl
  · intro j s
    by_cases h : j = x
    · subst j
      simp only [ports, Env.update, ite_true]
      rfl
    · simp only [ports, Env.update, ite_eq_right h, RPR.embed_eval, Aperture.Code.runConstant]

/-- Actual matrix for a small existential block in the induction pass. -/
def block (e : Env) (r : Nat → Pair) (x : Nat) (p : L2.Form) : Small.Block :=
  sigma r (ports x e) p

theorem block_exact (g : ∀ j, Guard f (r j)) (e : Env) (x i : Nat)
    {p : L2.Form} (hp : RCA0.SigmaOne p) :
    (∃ s, Small.Sat (block e r x p) f s i) ↔
      p.holdsIndexed (Member f) (e.update x i) r :=
  (sigma_tests g p hp (ports_models f x e i)).hit

def delta (d : RCA0.DeltaData) (e : Env) (r : Nat → Pair) : Pair :=
  ⟨block e r d.x d.p, piNegative r (ports d.x e) d.q⟩

theorem delta_yes (g : ∀ j, Guard f (r j)) (d : RCA0.DeltaData) (hd : d.Valid) (e : Env)
    (i : Nat) : Member f (delta d e r) i ↔ d.p.holdsIndexed (Member f) (e.update d.x i) r :=
  block_exact g e _ i hd.1.1.1

theorem delta_no (g : ∀ j, Guard f (r j)) (d : RCA0.DeltaData) (hd : d.Valid) (e : Env)
    (i : Nat) : Hit f (delta d e r).no i ↔ ¬d.q.holdsIndexed (Member f) (e.update d.x i) r :=
  (piNegative_tests g d.q hd.1.1.2 (ports_models f d.x e i)).hit

theorem delta_guard_iff (g : ∀ j, Guard f (r j)) (d : RCA0.DeltaData) (hd : d.Valid) (e : Env) :
    Guard f (delta d e r) ↔
      ∀ i, d.p.holdsIndexed (Member f) (e.update d.x i) r ↔
        d.q.holdsIndexed (Member f) (e.update d.x i) r := by
  apply forall_congr'
  intro i
  rw [delta_yes g d hd, delta_no g d hd]
  exact ⟨fun h => by simpa using not_congr h.symm, fun h => not_congr h.symm⟩

/-- The syntactic hierarchy checks alone cannot justify a new set name.
Here the positive and negative tests both succeed. -/
theorem incompatible (g : ∀ j, Guard f (r j)) (e : Env) :
    ∃ d : RCA0.DeltaData, d.Valid ∧ ¬ Guard f (delta d e r) := by
  let d : RCA0.DeltaData := ⟨0,0,.eq .zero .zero,.lt .zero .zero⟩
  have hd : d.Valid := (RCA0.DeltaData.validbExact d).mp rfl
  refine ⟨d, hd, fun guard => ?_⟩
  have eq := (delta_guard_iff g d hd e).mp guard 0
  exact Nat.lt_irrefl 0 (eq.mp rfl)

/-- A fresh oracle set names the graph of the stream in the actual L2 pairing.
Both tests ignore their witness port. -/
def graphTest (b : Bool) : Small.Block :=
  op (atom false b) (Small.Op.app .ask (Small.Op.left (.proj 1))) (Small.Op.right (.proj 1))

def graph : Pair := ⟨graphTest true, graphTest false⟩

theorem graph_test_iff (b : Bool) (f : Stream) (n : Nat) :
    Hit f (graphTest b) n ↔ side b (f (Aperture.Batch.decode n).1 = (Aperture.Batch.decode n).2) := by
  have eq (k : Nat) : Small.Sat (graphTest b) f k n ↔
      side b (f (Aperture.Batch.decode n).1 = (Aperture.Batch.decode n).2) := by
    unfold Small.Sat Small.Op.run graphTest
    rw [op_eval, atom_eval, Small.Op.evApp, Small.Op.evLeft, Small.Op.evRight, ite_eq_right (by decide)]
    rfl
  exact ⟨fun ⟨k,h⟩ => (eq k).mp h, fun h => ⟨0,(eq 0).mpr h⟩⟩

theorem graph_guard (f : Stream) : Guard f graph := by
  intro n
  unfold Member graph
  rw [graph_test_iff, graph_test_iff]
  rfl

theorem graph_member (f : Stream) (x y : Nat) :
    Member f graph (CodedOmega.pair x y) ↔ f x = y := by
  simpa only [side, ite_true, Aperture.Batch.decoded, CodedOmega.pair, Member, graph] using
    graph_test_iff true f (Aperture.Batch.encode x y)

/-! Enumerating the guarded domain. This is the original PR serialization with
one new constructor at tag 5. The set roster is a proposition about indices.
Its guard is never tested by the generated relative-PR programs. -/

open Aperture.Batch Aperture.KB Aperture.Graded.PrimitiveDescent.Index

def number : {n : Nat} → RPR n → Nat
  | _, .zero => encode 0 0
  | _, .succ => encode 1 0
  | _, .proj i => encode 2 i.val
  | _, .comp (m:=m) p args =>
      encode 3 (encode m (encode (number p) (pack (List.ofFn fun i => number (args i)))))
  | _, .recN p q => encode 4 (encode (number p) (number q))
  | _, .ask => encode 5 0

theorem number_embed (p : PR n) : number (.embed p) = serial p := by
  induction p <;> simp_all only [RPR.embed, number, serial]

theorem number_injective (p q : RPR n) (h : number p = number q) : p = q := by
  induction p <;> cases q <;> simp only [number, encEq] at h <;> try first | rfl | omega
  case proj.proj => rw [Fin.ext h.2]
  case comp.comp =>
    rename_i n m p xs hp hxs k q ys
    obtain ⟨_, rfl, he, hv⟩ := h
    have z := asVec _ _ hv
    have es : xs = ys := funext fun i => hxs i _ (congrFun z i)
    rw [hp _ he, es]
  case recN.recN =>
    rename_i n p q hp hq u v
    rw [hp _ h.2.1, hq _ h.2.2]

def index (p : Pair) := encode (number p.yes) (number p.no)

theorem index_injective (p q : Pair) (h : index p = index q) : p = q := by
  obtain ⟨a,b⟩ := encEq.mp h
  cases p
  cases q
  have he := number_injective _ _ a
  have hn := number_injective _ _ b
  dsimp at he hn
  rw [he, hn]

def roster (f : Stream) : CodedOmega.Real :=
  fun z => ∃ p, Guard f p ∧ index p = (decode z).1 ∧ Member f p (decode z).2

theorem roster_spec (f : Stream) (j i : Nat) :
    CodedOmega.member (roster f) j i ↔ ∃ p, Guard f p ∧ index p = j ∧ Member f p i := by
  simp only [CodedOmega.member, roster, CodedOmega.pair, decoded]

theorem roster_index {p : Pair} (g : Guard f p) (i : Nat) :
    CodedOmega.member (roster f) (index p) i ↔ Member f p i := by
  rw [roster_spec]
  refine ⟨?_, fun h => ⟨p,g,rfl,h⟩⟩
  rintro ⟨q,_,h,m⟩
  rwa [← index_injective q p h]

theorem roster_total (f : Stream) (j : Nat) :
    ∃ p, Guard f p ∧ ∀ i, CodedOmega.member (roster f) j i ↔ Member f p i := by
  by_cases h : ∃ p, Guard f p ∧ index p = j
  · obtain ⟨p,g,rfl⟩ := h
    exact ⟨p,g,roster_index g⟩
  · let empty : Pair := ⟨inc .zero,.zero⟩
    have no (i : Nat) : ¬Member f empty i := fun ⟨_,e⟩ => Nat.succ_ne_zero _ e
    refine ⟨empty, fun i => iff_of_true ⟨0,rfl⟩ (no i), fun i => iff_of_false ?_ (no i)⟩
    rw [roster_spec]
    exact fun ⟨p,g,hj,_⟩ => h ⟨p,g,hj⟩

theorem arith_transfer {s : IndexEnv Nat}
    (hs : ∀ j i, CodedOmega.member (roster f) (s j) i ↔ Member f (r j) i)
    (p : L2.Form) (hp : IsArith p) (e : Env) :
    p.holdsIndexed (CodedOmega.member (roster f)) e s ↔ p.holdsIndexed (Member f) e r := by
  induction p generalizing e with
  | eq | lt => rfl
  | mem t X => exact hs X (t.eval e)
  | imp p q ih jh => exact imp_congr (ih hp.1 e) (jh hp.2 e)
  | neg p ih => exact not_congr (ih hp e)
  | all0 x p ih => exact forall_congr' fun i => ih hp (e.update x i)
  | all1 => contradiction

theorem roster_model (f : Stream) : RCA0.Model false (roster f) := by
  refine ⟨?_, fun h => Bool.false_ne_true h |>.elim⟩
  intro d hd e s he
  have existsRep := fun j => roster_total f (s j)
  let r : Nat → Pair := fun j => Classical.choose (existsRep j)
  have g : ∀ j, Guard f (r j) := fun j => (Classical.choose_spec (existsRep j)).1
  have hs : ∀ j i, CodedOmega.member (roster f) (s j) i ↔ Member f (r j) i :=
    fun j => (Classical.choose_spec (existsRep j)).2
  have pos := arith_transfer hs d.p (RCA0.sigmaArith _ hd.1.1.1)
  have neg := arith_transfer hs d.q (RCA0.piArith _ hd.1.1.2)
  have ok := (delta_guard_iff g d hd e).mpr (fun i =>
    (pos _).symm.trans ((he i).trans (neg _)))
  exact ⟨index (delta d e r), fun i =>
    (roster_index ok i).trans ((delta_yes g d hd _ i).trans (pos _).symm)⟩

/-- All accepted RCA₀ proof trees are interpreted on the guarded roster,
even those with cuts and set quantifiers outside the small fragment. -/
theorem interpret {c : ACA0.Certificate} {p : L2.Form}
    (h : RCA0.check false c p = true) (f : Stream) : ACA0.Valid (roster f) p :=
  RCA0.sound (roster_model f) (RCA0.acceptsSound ((RCA0.checkExact false c p).mp h))

/-- Explicit guarded quantification. The relation on environments uses
membership agreement, so indices are never compared for set equality. -/
abbrev Name (f : Stream) := {p : Pair // Guard f p}
def holds (f : Stream) (p : Name f) := Member f p.val

theorem guarded_quantifiers (p : L2.Form) (e : Env)
    (u : IndexEnv Nat) (w : IndexEnv (Name f))
    (same : ∀ j i, CodedOmega.member (roster f) (u j) i ↔ holds f (w j) i) :
    p.holdsIndexed (CodedOmega.member (roster f)) e u ↔
      p.holdsIndexed (holds f) e w := by
  induction p generalizing e u w with
  | eq | lt => rfl
  | mem t j => exact same j (t.eval e)
  | imp p q ih jh => exact imp_congr (ih _ _ _ same) (jh _ _ _ same)
  | neg p ih => exact not_congr (ih _ _ _ same)
  | all0 x p ih => exact forall_congr' fun i => ih (e.update x i) _ _ same
  | all1 X p ih =>
    have step (c : Nat) (a : Name f)
        (h : ∀ i, CodedOmega.member (roster f) c i ↔ holds f a i) :
        p.holdsIndexed (CodedOmega.member (roster f)) e (u.update X c) ↔
          p.holdsIndexed (holds f) e (w.update X a) := by
      apply ih
      intro Y i
      by_cases hy : Y = X
      · simpa only [IndexEnv.update, hy, ite_true] using h i
      · simpa only [IndexEnv.update, ite_eq_right hy] using same Y i
    constructor
    · intro hh a
      exact (step (index a.val) a (roster_index a.property)).mp (hh _)
    · intro hh c
      obtain ⟨q,hq,eq⟩ := roster_total f c
      exact (step c ⟨q,hq⟩ eq).mpr (hh _)

theorem checked_guarded {c : ACA0.Certificate} {p : L2.Form}
    (h : RCA0.check false c p = true) (f : Stream) (e : Env) (w : IndexEnv (Name f)) :
    p.holdsIndexed (holds f) e w :=
  (guarded_quantifiers p e (fun j => index (w j).val) w
    (fun j => roster_index (w j).property)).mp (interpret h f e _)

open L2Logic.CodedOmega L2Logic.OmegaExponent L2Logic.ACA0.PRWellFoundedness

/-- Instantiating the universal set variable by the actual graph gives
the very existential block used in the small-sequent compiler. -/
theorem specialize (p : PR 2) (f : Stream) (e : Env) (w : IndexEnv (Name f)) (x : Nat) :
    (¬ (badGraph (.eq .zero .zero) (rel p (.var 2) (.var 1))).holdsIndexed
      (holds f) e (w.update 0 ⟨graph, graph_guard f⟩)) ↔
    ∃ s, Small.Sat (Small.failure p) f s x := by
  let name : Name f := ⟨graph, graph_guard f⟩
  rw [badIndexed (holds f) e (w.update 0 name) (.eq .zero .zero) (rel p (.var 2) (.var 1))
    (fun _ => True) (fun y z => test p y z = 1)
    (fun _ => iff_true_intro rfl) (fun a => Source.relMeaning (holds f) p a _)]
  change (¬ graphBad (holds f) name (fun _ => True) (fun y z => test p y z = 1)) ↔ _
  have lookup (i j : Nat) : holds f name (CodedOmega.pair i j) ↔ f i = j :=
    graph_member f i j
  have gb : graphBad (holds f) name (fun _ => True) (fun y z => test p y z = 1) ↔
      ∀ i, test p (f (i+1)) (f i) = 1 := by
    refine ⟨fun h i => h.2.2.2 i _ _ ((lookup _ _).mpr rfl) ((lookup _ _).mpr rfl), ?_⟩
    intro h
    refine ⟨fun i => ⟨_,(lookup i _).mpr rfl⟩, ?_, fun _ _ _ => trivial, ?_⟩
    · exact fun i a b ha hb => ((lookup _ _).mp ha).symm.trans ((lookup _ _).mp hb)
    · intro i a b ha hb
      rw [← (lookup _ _).mp ha, ← (lookup _ _).mp hb]
      exact h i
  rw [gb, Classical.not_forall]
  simp only [Small.failure, Small.satEx, Small.satAtom, Small.valBinder]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨encode i 0, by simpa only [decoded] using h⟩
  · exact fun ⟨s,h⟩ => ⟨(decode s).1,h⟩

/-- This supplies pointwise *truth* of the compiled existential target.
Lifting the guarded interpretation into IΣ₁(f) and eliminating nonsmall
cuts would have to supply a single proof tree before the stream is given. -/
theorem small_truth (p : Source.Input) (h : Source.check false p = true)
    (f : Stream) (x : Nat) : ∃ s, Small.Sat (Small.failure p.1) f s x := by
  let G : Name f := ⟨graph,graph_guard f⟩
  exact (specialize p.1 f (fun _ => 0) (fun _ => G) x).mp
    (checked_guarded (c:=p.2) (p:=Source.sentence p.1) h f (fun _ => 0) (fun _ => G) G)

end Ground.Relative

/-!
## Passing a WKL₀ descent proof through bounded certificate search

Search terms · Π¹₁ conservation | certificate code bound | WKL simulation |
least RCA₀ output | restricted checker

The bound is on the canonical numerical code of an RCA₀ proof of the
same sentence. A bound on a proof's symbol count in another presentation
would still require a verified recoding estimate. The search itself is an
executable Lean program. No realization of the full checker as a PR index
is assumed.
-/
namespace Ground.Conservation
open L2Logic L2Logic.ACA0 Aperture.Bridge
open Aperture.Graded.PrimitiveDescent.Index

def candidate (p : PR 2) (i : Nat) : Option Certificate := do
  let c ← Certificate.decode i
  if Source.check false (p,c) then some c else none

theorem candidate_exact (p : PR 2) (i : Nat) (c : Certificate) :
    candidate p i = some c ↔ c.encode = i ∧ Source.accepted false (p,c) := by
  unfold candidate
  cases h : Certificate.decode i with
  | none =>
    refine ⟨(fun e => nomatch e), fun ⟨code,_⟩ => ?_⟩
    rw [← code, Certificate.decode_encode] at h
    contradiction
  | some d =>
    change (if Source.check false (p,d) then some d else none) = some c ↔ _
    constructor
    · split
      · intro eq
        cases eq
        exact ⟨Certificate.encode_of_decode h,(Source.exact false _).mp ‹_›⟩
      · intro e
        contradiction
    · rintro ⟨code,ha⟩
      rw [← code, Certificate.decode_encode] at h
      cases h
      rw [ite_eq_left ((Source.exact false _).mpr ha)]

/-- Search in increasing numerical order through the bound, inclusive. -/
def findProof (p : PR 2) : Nat → Option Certificate
  | 0 => candidate p 0
  | k+1 => match findProof p k with
    | some c => some c
    | none => candidate p (k+1)

theorem no_proof (p : PR 2) (k : Nat) :
    findProof p k = none ↔
      ∀ c : Certificate, Source.accepted false (p,c) → k < c.encode := by
  have atCode (i) : candidate p i = none ↔
      ∀ c : Certificate, Source.accepted false (p,c) → c.encode ≠ i := by
    constructor
    · intro h c hc eq
      have e := (candidate_exact p i c).mpr ⟨eq,hc⟩
      rw [h] at e
      contradiction
    · intro h
      cases e : candidate p i with
      | none => rfl
      | some c =>
        have r := (candidate_exact _ _ _).mp e
        exact (h _ r.2 r.1).elim
  induction k with
  | zero =>
    rw [findProof, atCode]
    exact forall_congr' fun _ => imp_congr_right fun _ => Nat.pos_iff_ne_zero.symm
  | succ k ih =>
    rw [findProof]
    cases e : findProof p k with
    | none =>
      change candidate p (k+1) = none ↔ _
      rw [atCode]
      exact forall_congr' fun c => imp_congr_right fun h => by
        have := ih.mp e c h
        omega
    | some d =>
      refine iff_of_false (fun e => nomatch e) (fun h => ?_)
      have hn := ih.mpr (fun c hc => Nat.lt_of_succ_lt (h c hc))
      rw [e] at hn
      contradiction

theorem first {p : PR 2} {k : Nat} {c : Certificate} (h : findProof p k = some c) :
    Source.accepted false (p,c) ∧ c.encode ≤ k ∧
      ∀ d : Certificate, Source.accepted false (p,d) → c.encode ≤ d.encode := by
  induction k with
  | zero =>
    have hd := (candidate_exact _ _ _).mp h
    exact ⟨hd.2,hd.1.le,fun _ _ => hd.1.le.trans (Nat.zero_le _)⟩
  | succ k ih =>
    rw [findProof] at h
    cases e : findProof p k with
    | some d =>
      rw [e] at h
      cases h
      obtain ⟨ok,le,least⟩ := ih e
      exact ⟨ok,Nat.le_succ_of_le le,least⟩
    | none =>
      rw [e] at h
      have hd := (candidate_exact p (k+1) c).mp h
      refine ⟨hd.2,hd.1.le,fun d ha => ?_⟩
      rw [hd.1]
      exact (no_proof p k).mp e d ha

/-- Only a binary PR syntax tree supplies the budget, on the serialized
predicate and the original WKL₀ proof. -/
def budget (b : PR 2) (p : Source.Input) := test b (serial p.1) p.2.encode

def lower (b : PR 2) (p : Source.Input) : Option Certificate :=
  if Source.check true p then findProof p.1 (budget b p) else none

def Enough (b : PR 2) (p : Source.Input) :=
  ∃ c : Certificate, Source.accepted false (p.1,c) ∧ c.encode ≤ budget b p

def Bound (b : PR 2) := ∀ p, Source.accepted true p → Enough b p

theorem lower_sound {b : PR 2} {p : Source.Input} {c : Certificate}
    (h : lower b p = some c) :
    Source.accepted true p ∧ Source.accepted false (p.1,c) ∧ c.encode ≤ budget b p := by
  unfold lower at h
  split at h
  · exact ⟨(Source.exact true p).mp ‹_›,(first h).1,(first h).2.1⟩
  · contradiction

theorem lower_exact (b : PR 2) (p : Source.Input) :
    (lower b p).isSome = true ↔ Source.accepted true p ∧ Enough b p := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(lower_sound hc).1,c,(lower_sound hc).2⟩
  · rintro ⟨h,c,hc,hb⟩
    rw [lower,ite_eq_left ((Source.exact true p).mpr h)]
    cases e : findProof p.1 (budget b p) with
    | none => exact (Nat.not_lt_of_ge hb ((no_proof _ _).mp e c hc)).elim
    | some _ => rfl

def lift (b : PR 2) (pass : Source.Pass) : Source.Pass :=
  fun p => (lower b p).bind fun c => pass (p.1,c)

theorem lift_coverage (b : PR 2) (pass : Source.Pass) (rca : Source.Covers false pass) :
    Source.Covers true (lift b pass) ↔ Bound b := by
  constructor
  · intro h p hp
    apply ((lower_exact b p).mp ?_).2
    have ok := h p hp
    unfold lift at ok
    cases e : lower b p with
    | none => rw [e] at ok; contradiction
    | some _ => rfl
  · intro h p hp
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp ((lower_exact b p).mpr ⟨hp,h p hp⟩)
    rw [lift,hc]
    exact rca (p.1,c) (lower_sound hc).2.1

theorem lifted_domain (b : PR 2) (pass : Source.Pass) (rca : Source.Covers false pass) :
    OrdinalAnalysis.Capability.Reduction.CompilerExactDomain
      (Source.accepted true) (Source.compile true (lift b pass)) ↔ Bound b :=
  (Source.domain_iff _ _).trans (lift_coverage b pass rca)

theorem zero_rejects (p : Source.Input) : lower .zero p = none := by
  unfold lower
  split
  · change candidate p.1 0 = none
    rfl
  · rfl

end Ground.Conservation
