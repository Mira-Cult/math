import GradedClockArithmetic.ClosedOpening.ConeForm
import GradedClocks.ClosedOpening.Numerical.Roster
import L2Logic.FinitePi11Tests
import GradedClocks.ClosedOpening.Numerical.Interface
import L2Logic.Pi11AccessibilityPR
import L2Logic.RelationPRComposition

/-!
# The arithmetic continuation predicate and one-slot opening tests

Search terms · admissible stack suffixes | occupied cones | gates |
cached atoms | one-set comprehension | simple template | closed openings

The arguments of T are a physical box and a stack. An interpretation S
takes a box and an age. Its set parameters are left unchanged under
numerical substitution. Every quantifier inside the relation compiler
is numerical. Only the opening row binds a set variable.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Logical
open Aperture.Bridge Aperture.Batch Aperture.Code
open L2Logic L2Logic.Arithmetized L2Logic.Indexed
open L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
open L2Logic.Arithmetized.Relation

variable {k n : Nat} {U : Type} (M : U → Nat → Prop) (σ : L2.IndexEnv U)

/-- Numeric substitution through the same compiler as the object
transport theorem mapPRRead. -/
theorem mapHolds (r : Relation k) (gs : Fin k → PR n) (xs : Fin n → Nat) :
    (r.mapPRInputs gs).holds M σ xs ↔ r.holds M σ (fun i => (gs i).eval xs) := by
  induction r generalizing n with
  | check p | mem _ p => simp only [mapPRInputs,holds,ConeForm.composeEval]
  | imp p q ih jh => simp only [mapPRInputs,holds,ih,jh]
  | neg p ih => simp only [mapPRInputs,holds,ih]
  | @all k p ih =>
    simp only [mapPRInputs,holds]
    apply forall_congr'
    intro a
    rw [ih]
    have e : (fun i => (liftPRInputs gs i).eval (cons a xs)) =
        cons a (fun i => (gs i).eval xs) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [e]

theorem mapSets (r : Relation k) (gs : Fin k → PR n) :
    (r.mapPRInputs gs).setNames = r.setNames := by
  induction r generalizing n <;> simp_all only [mapPRInputs,setNames]

def twoArgs {α : Type} (x y : α) : Fin 2 → α := Fin.cases x (fun _ => y)
def atTwo (r : Relation 2) (x y : PR n) := r.mapPRInputs (twoArgs x y)

theorem atTwo_holds (r : Relation 2) (x y : PR n) (xs : Fin n → Nat) :
    (atTwo r x y).holds M σ xs ↔ r.holds M σ (twoArgs (x.eval xs) (y.eval xs)) := by
  rw [atTwo,mapHolds]
  have e : (fun i => (twoArgs x y i).eval xs) = twoArgs (x.eval xs) (y.eval xs) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [e]

def same (a b : PR n) : Relation n := .check (eqIf a b (constant 1) .zero)
theorem same_holds (a b : PR n) (xs : Fin n → Nat) :
    (same a b).holds M σ xs ↔ a.eval xs = b.eval xs := by
  simp [same,holds,runEq,runConstant,PR.eval]

def raise (p : PR n) : PR (n+1) := .comp p (fun i => .proj i.succ)
theorem raise_eval (p : PR n) (a : Nat) (xs : Fin n → Nat) :
    (raise p).eval (cons a xs) = p.eval xs := rfl

/-- Interpretation of the stack premise ∀ y, S(y,r) → T(y,k). -/
def ready (T S : Relation 2) (r k : PR n) : Relation n :=
  .all (.imp (atTwo S (.proj 0) (raise r)) (atTwo T (.proj 0) (raise k)))

def push (op k : PR n) : PR n := inc (pair op k)

def G (T S : Relation 2) (op x r : PR n) : Relation n :=
  .all (.imp (ready T S (raise r) (.proj 0))
    (atTwo T (raise x) (push (raise op) (.proj 0))))

def gate (f : PR n) := pair (pair (constant 2) f) .zero
def ask (f : PR n) := pair (constant 10) f
def call (f : PR n) := pair (constant 3) f

/-- The second branch binds f, then x, then k in that order. -/
def ends (T : Relation 2) : Relation 1 :=
  .imp (.neg (same (.proj 0) (constant (Graded.Code.box .endMark))))
    (.ex (.and (same (.proj 1) (gate (.proj 0)))
      (.all (.all (atTwo T (.proj 1) (push (ask (.proj 2)) (.proj 0)))))))

/-- The cache is zero on absence. Every present atom summary is positive. -/
def sees (P : Relation 1) (i v : PR n) : Relation n :=
  .all (.imp (same (one second (raise v))
    (inc (pair .zero (pair (raise i) (.proj 0)))))
    (P.mapPRInputs (fun _ => .proj 0)))

def slot (X : Nat) : Relation 1 := .mem X (.proj 0)

def arrow (T A B : Relation 2) : Relation 2 :=
  .all (.imp (atTwo A (.proj 0) (.proj 2))
    (G T B (call (.proj 1)) (.proj 0) (.proj 2)))

/-- The ordinary body here has no nested binders and only slot zero.
All arrows and occurrences of ground are allowed. -/
def simple (T : Relation 2) (X : Nat) : Form → Option (Relation 2)
  | .out => some (sees (ends T) (.proj 1) (.proj 0))
  | .slot 0 => some (sees (slot X) .zero (.proj 0))
  | .arr a b => do
    let A ← simple T X a
    let B ← simple T X b
    pure (arrow T A B)
  | _ => none

theorem simple_domain (T : Relation 2) (X : Nat) (a : Form) :
    (simple T X a).isSome = true ↔ a.fits 1 = true ∧ a.plain = true := by
  induction a with
  | slot i => cases i <;> simp [simple,Form.fits,Form.plain]
  | arr a b ih jh =>
    simp only [Form.fits,Form.plain,Bool.and_eq_true,simple]
    cases ea : simple T X a <;> cases eb : simple T X b <;>
      simp [ea,eb] at ih jh ⊢ <;> grind
  | _ => simp [simple,Form.fits,Form.plain]

/-- Opening row indexed by the Cantor pair of box and age. -/
def opening (T S : Relation 2) : Relation 1 :=
  G T S (constant (Graded.Code.instr .opening)) (one first (.proj 0))
    (inc (one second (.proj 0)))

/-! ## Readback and object elimination

The indexed equivalences below check the numerical programs on all
numbers. Separate Hilbert sequents consume actual graph formulas for
their arguments and do not use numerical correctness in the host.
-/

theorem ready_holds (T S : Relation 2) (r t : PR n) (xs : Fin n → Nat) :
    (ready T S r t).holds M σ xs ↔ ∀ y,
      S.holds M σ (twoArgs y (r.eval xs)) → T.holds M σ (twoArgs y (t.eval xs)) := by
  simp only [ready,holds,atTwo_holds,raise_eval]
  rfl

theorem G_holds (T S : Relation 2) (op x r : PR n) (xs : Fin n → Nat) :
    (G T S op x r).holds M σ xs ↔ ∀ t,
      (∀ y, S.holds M σ (twoArgs y (r.eval xs)) → T.holds M σ (twoArgs y t)) →
        T.holds M σ (twoArgs (x.eval xs) (encode (op.eval xs) t + 1)) := by
  simp only [G,holds,ready_holds,atTwo_holds,push,runInc,runPair,raise_eval]
  rfl

theorem opening_holds (T S : Relation 2) (f r : Nat) :
    (opening T S).holds M σ (fun _ => encode f r) ↔ ∀ t,
      (∀ y, S.holds M σ (twoArgs y (r+1)) → T.holds M σ (twoArgs y t)) →
        T.holds M σ (twoArgs f (encode (Graded.Code.instr .opening) t + 1)) := by
  simp only [opening,G_holds,runInc,runOne,runFirst,runSecond,runConstant,PR.eval,decoded]

theorem ends_holds (T : Relation 2) (v : Nat) :
    (ends T).holds M σ (fun _ => v) ↔ v = Graded.Code.box .endMark ∨
      ∃ f, v = Graded.Code.frame 2 f ∧ ∀ x t,
        T.holds M σ (twoArgs x (encode (encode 10 f) t + 1)) := by
  unfold ends
  rw [holds,holds,holds_ex,same_holds]
  simp only [holds_and,same_holds,holds,atTwo_holds,gate,ask,push,runInc,runPair,
    runConstant,PR.eval]
  change (¬ v = Graded.Code.box .endMark → _) ↔ _
  constructor
  · intro h
    by_cases e : v = Graded.Code.box .endMark
    · exact .inl e
    · exact .inr (h e)
  · rintro (h | h) e
    · exact False.elim (e h)
    · exact h

theorem sees_holds (P : Relation 1) (i v : PR n) (xs : Fin n → Nat) :
    (sees P i v).holds M σ xs ↔ ∀ t,
      (decode (v.eval xs)).2 = Graded.Code.summary 0 (i.eval xs) t →
        P.holds M σ (fun _ => t) := by
  simp only [sees,holds,same_holds,runOne,runSecond,runInc,runPair,mapHolds,raise_eval]
  rfl

theorem sees_absent (P : Relation 1) (x : Cell) (e : atom x = none) (i : Nat) :
    (sees (n:=1) P (constant i) (.proj 0)).holds M σ
      (fun _ => Graded.Code.box (payload.box x)) := by
  rw [sees_holds]
  intro t h
  change (decode (Graded.Code.box (payload.box x))).2 = _ at h
  simp [Graded.Code.cacheExact,Relabel.address,e,Graded.Code.cache,Graded.Code.summary] at h

theorem sees_present (P : Relation 1) (x z : Cell) (i : Nat) (e : atom x = some (0,i,z)) :
    (sees (n:=1) P (constant i) (.proj 0)).holds M σ
      (fun _ => Graded.Code.box (payload.box x)) ↔
    P.holds M σ (fun _ => Graded.Code.box (payload.box z)) := by
  rw [sees_holds]
  simp only [PR.eval,runConstant,Graded.Code.cacheExact,Relabel.address,e,
    Option.map_some,Graded.Code.cache,Graded.Code.summary]
  constructor
  · exact fun h => h _ rfl
  · intro h t eq
    have a := congrArg (fun j => (decode (decode j).2).2) (Nat.succ.inj eq)
    simp only [decoded] at a
    subst t
    exact h

variable {A : L2.Form → Prop} {Γ : List L2.Form}

/-- The two constructor inputs are witnessed by literal PA graph derivations. -/
theorem atTwo_read (r : Relation 2) (x y : PR n) (ts : Fin n → Term) (a b : Term)
    (hx : D A Γ (graph x ts a)) (hy : D A Γ (graph y ts b)) :
    D A Γ ((atTwo r x y).compile ts) ↔ D A Γ (r.compile (twoArgs a b)) := by
  apply mapPRRead
  intro i
  exact Fin.cases hx (fun _ => hy) i

/-- No earlier slot parameter remains in a simple one-slot body. -/
theorem simple_support (T : Relation 2) (X : Nat) (a : Form) {S : Relation 2}
    (h : simple T X a = some S) (Y : Nat) (e : Y ∉ T.setNames) (ne : Y ≠ X) :
    Y ∉ S.setNames := by
  induction a generalizing S with
  | out =>
    simp only [simple,Option.some.injEq] at h
    subst S
    simp [sees,ends,Relation.ex,Relation.and,same,atTwo,setNames,mapSets,e]
  | slot i =>
    cases i <;> simp [simple] at h
    subst S
    simp [sees,slot,same,setNames,mapSets,ne]
  | arr a b ih jh =>
    cases ha : simple T X a <;> cases hb : simple T X b <;> simp [simple,ha,hb] at h
    subst S
    simp [arrow,G,ready,atTwo,setNames,mapSets,e,ih ha,jh hb]
  | _ => simp [simple] at h

theorem opening_support (T S : Relation 2) (Y : Nat) (e : Y ∉ T.setNames) (h : Y ∉ S.setNames) :
    Y ∉ (opening T S).setNames := by
  simp [opening,G,ready,atTwo,setNames,mapSets,e,h]

/-! ## First table

It contains all simple stored bodies of height at most max(d,2),
including the compulsory body of the numeral. This part of the first
layer needs only H and the one newly bound set. -/

open L2Logic.Pi11CA0.Tests (Layer)

def matrix (f : PR 2) (H : Nat) (S : Relation 2) : L2.Form :=
  (opening (ConeForm.T f H) S).compile (fun _ => .var 1)

def rows (f : PR 2) (H d : Nat) : List L2.Form :=
  ((forms 1 (max d 2)).filterMap (simple (ConeForm.T f H) (H+1))).map (matrix f H)

theorem rows_cases {f : PR 2} {H d : Nat} {p : L2.Form} (h : p ∈ rows f H d) :
    ∃ a S, simple (ConeForm.T f H) (H+1) a = some S ∧ p = matrix f H S := by
  obtain ⟨S,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,_,e⟩ := List.mem_filterMap.mp hs
  exact ⟨a,S,e,rfl⟩

def firstLayer (f : PR 2) (H d : Nat) : Layer where
  I := H
  J := H+2
  U := H+1
  x := 1
  z := 2
  ps := rows f H d
  ji := by omega
  ju := by omega
  ui := by omega
  xz := by decide
  arith p hp := by
    obtain ⟨_,_,_,rfl⟩ := rows_cases hp
    exact compile_arith _ _
  scopedSets p hp X hX := by
    obtain ⟨a,S,e,rfl⟩ := rows_cases hp
    rw [matrix,compileSetNames] at hX
    by_cases hx : X = H
    · exact .inl hx
    by_cases hy : X = H+1
    · exact .inr hy
    have fr : X ∉ (ConeForm.T f H).setNames := by simp [ConeForm.T_setNames,hx]
    exact False.elim (opening_support _ _ _ fr (simple_support _ _ a e X fr hy) hX)
  fresh p hp := by
    obtain ⟨_,_,_,rfl⟩ := rows_cases hp
    intro h
    obtain ⟨i,hi⟩ := compile_numScope _ _ _ h
    simp [Term.vars] at hi

theorem firstLayer_derives (f : PR 2) (H d : Nat) :
    Pi11CA0.Derives (.ex1 (H+2) (firstLayer f H d).setup) :=
  (firstLayer f H d).derives

/-- Literal projection of H from the first table at any arithmetic term. -/
theorem projectH {f : PR 2} {H d : Nat} (a : Term)
    (t : D Pi11CA0.Extra Γ (firstLayer f H d).setup) :
    D Pi11CA0.Extra Γ (.iff (.mem ((firstLayer f H d).address 0 a) (H+2)) (.mem a H)) :=
  (firstLayer f H d).project t a

/-- Every admitted template has a *fixed external index* for every
numerical input, including nonstandard input in the object calculus. -/
theorem opening_row (f : PR 2) (H d : Nat) (a : Form)
    (fit : a.fits 1 = true) (plain : a.plain = true) (height : a.heightCode ≤ max d 2) :
    ∃ (S : Relation 2) (i : Nat),
      simple (ConeForm.T f H) (H+1) a = some S ∧
      (firstLayer f H d).ps[i]? = some (matrix f H S) ∧
      ∀ {Γ : List L2.Form}, D Pi11CA0.Extra Γ (firstLayer f H d).setup →
        D Pi11CA0.Extra Γ (.iff (.mem ((firstLayer f H d).address (i+1) (.var 0)) (H+2))
          (.all1 (H+1) ((matrix f H S).subst0 1 (.var 0)))) := by
  obtain ⟨S,hs⟩ := Option.isSome_iff_exists.mp ((simple_domain (ConeForm.T f H) (H+1) a).mpr ⟨fit,plain⟩)
  have e : matrix f H S ∈ (firstLayer f H d).ps :=
    List.mem_map.mpr ⟨S,List.mem_filterMap.mpr ⟨a,mem_forms fit height,hs⟩,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp e
  refine ⟨S,i,hs,hi,?_⟩
  intro Γ t
  exact (firstLayer f H d).row t hi (y:=0) (show (1:Nat) ≠ 0 by decide)
    (compileSafeSmall _ 1 0 (by decide) _)

end Aperture.Graded.Port.Numerical.Logical
