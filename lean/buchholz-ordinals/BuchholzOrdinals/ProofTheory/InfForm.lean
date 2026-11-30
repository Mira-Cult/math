import PALogic.Spec
import L2Logic.Spec
import BuchholzOrdinals.HydraSpec
import BuchholzOrdinals.Ordinal.Defs

/-!
# Infinitary NNF Formulas, Comprehension Set Codes, Search Trees, and `L2` Translation

Self-contained syntactic foundation for embedding `Π¹₁-CA + BI` (`Spec.Pi11CABI`) into
Buchholz's `Ω_{i+1}` infinitary system (`import Init` + specification/ordinal defs only):
1. Constructive polynomial bijection `nPair` / `nUnpair` and list coding `encodeList` / `decodeList`.
2. Element index type `Elem` (`.num n` and `.node x path`), arithmetical NNF `ArithNNF`,
   and strictly-positive syntactic comprehension set codes `SetCode` with stages `stg S ≥ 1`.
3. Closed infinitary NNF formulas `InfForm` with involutive `neg`, uniform finite rank `RankLe`,
   arithmetical filter `IsArithInf`, and stage positivity `IsPos j` (`IsPos 0` forbids all `.atomP`).
4. Deterministic 4-phase Schütte–Buchholz search tree (`TreeState`, `stateAt`, `unfoldSetCode`),
   positive operator substitution `substPosP`, and relativized `L2` translation `translateL2`.
-/
set_option autoImplicit false

namespace BuchholzOrdinals.ProofTheory

open PALogic.Spec
open L2Logic
open PALogic.Spec.PA
open L2Logic
open L2Logic.L2
open BuchholzOrdinals
open BuchholzOrdinals.Ordinal

/-! ## 1. Constructive Pairing and `List Nat` Encoding -/

def nPair : Nat → Nat → Nat
  | 0, 0 => 0
  | b + 1, 0 => nPair 0 b + 1
  | a, b + 1 => nPair (a + 1) b + 1
termination_by a b => (a + b, b)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · have hsum : a + 1 + b = a + (b + 1) := by omega
    rw [hsum]
    exact Prod.Lex.right _ (by omega)

def nUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | z + 1 =>
    match nUnpair z with
    | (0, b) => (b + 1, 0)
    | (a + 1, b) => (a, b + 1)

theorem nUnpair_nPair : (a b : Nat) → nUnpair (nPair a b) = (a, b)
  | 0, 0 => by simp [nPair, nUnpair]
  | b + 1, 0 => by
    rw [nPair, nUnpair, nUnpair_nPair 0 b]
  | a, b + 1 => by
    rw [nPair, nUnpair, nUnpair_nPair (a + 1) b]
termination_by a b => (a + b, b)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · have hsum : a + 1 + b = a + (b + 1) := by omega
    rw [hsum]
    exact Prod.Lex.right _ (by omega)

theorem nPair_nUnpair : (z : Nat) → nPair (nUnpair z).1 (nUnpair z).2 = z
  | 0 => by simp [nUnpair, nPair]
  | z + 1 => by
    simp only [nUnpair]
    generalize h : nUnpair z = p
    rcases p with ⟨a, b⟩
    have ih := nPair_nUnpair z
    rw [h] at ih
    cases a with
    | zero => simp [nPair, ih]
    | succ a' => simp [nPair, ih]

theorem nPair_bound : (a b : Nat) → nPair a b ≤ (a + b + 1) * (a + b + 2) + b
  | 0, 0 => by simp [nPair]
  | b + 1, 0 => by
    rw [nPair]
    have ih := nPair_bound 0 b
    simp only [Nat.zero_add, Nat.add_zero] at ih ⊢
    have hmul : (b + 1) * (b + 2) + (b + 1) = (b + 1) * (b + 3) := by
      calc (b + 1) * (b + 2) + (b + 1)
        _ = (b + 1) * (b + 2) + (b + 1) * 1 := by simp
        _ = (b + 1) * (b + 2 + 1) := (Nat.mul_add _ _ _).symm
    have hle : (b + 1) * (b + 3) ≤ (b + 2) * (b + 3) :=
      Nat.mul_le_mul_right (b + 3) (by omega)
    have hnorm : (b + 1 + 1) * (b + 1 + 2) = (b + 2) * (b + 3) := rfl
    rw [hnorm]
    omega
  | a, b + 1 => by
    rw [nPair]
    have ih := nPair_bound (a + 1) b
    have heq : a + 1 + b = a + (b + 1) := by omega
    rw [heq] at ih
    omega
termination_by a b => (a + b, b)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · have hsum : a + 1 + b = a + (b + 1) := by omega
    rw [hsum]
    exact Prod.Lex.right _ (by omega)

theorem nUnpair_le : (z : Nat) → (nUnpair z).1 ≤ z ∧ (nUnpair z).2 ≤ z
  | 0 => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | z + 1 => by
    obtain ⟨h1, h2⟩ := nUnpair_le z
    simp only [nUnpair]
    generalize hp : nUnpair z = p at h1 h2 ⊢
    rcases p with ⟨a, b⟩
    cases a <;> dsimp at h1 h2 ⊢ <;> omega

theorem le_nPair_left (a b : Nat) : a ≤ nPair a b := by
  have h := nUnpair_le (nPair a b)
  rw [nUnpair_nPair] at h
  exact h.1

theorem le_nPair_right (a b : Nat) : b ≤ nPair a b := by
  have h := nUnpair_le (nPair a b)
  rw [nUnpair_nPair] at h
  exact h.2

def encodeList : List Nat → Nat
  | [] => 0
  | x :: xs => nPair x (encodeList xs) + 1

def decodeList : Nat → List Nat
  | 0 => []
  | z + 1 =>
    let p := nUnpair z
    have _ : p.2 < z + 1 := Nat.lt_succ_of_le (nUnpair_le z).2
    p.1 :: decodeList p.2
termination_by z => z

@[simp] theorem decodeList_encodeList : (xs : List Nat) → decodeList (encodeList xs) = xs
  | [] => by simp [encodeList, decodeList]
  | x :: xs => by
    simp [encodeList, decodeList, nUnpair_nPair, decodeList_encodeList xs]

/-! ## 2. Elements (`Elem`), Arithmetical NNF (`ArithNNF`), and `SetCode` -/

inductive Elem where
  | num  : Nat → Elem
  | node : Nat → List Nat → Elem
  deriving DecidableEq, Repr

inductive ArithNNF where
  | eq   : Bool → PA.Term → PA.Term → ArithNNF
  | lt   : Bool → PA.Term → PA.Term → ArithNNF
  | mem  : Bool → PA.Term → Nat → ArithNNF
  | and  : ArithNNF → ArithNNF → ArithNNF
  | or   : ArithNNF → ArithNNF → ArithNNF
  | all0 : Nat → ArithNNF → ArithNNF
  | ex0  : Nat → ArithNNF → ArithNNF
  deriving DecidableEq, Repr

def toArithNNF (pos : Bool) : L2.Form → ArithNNF
  | .eq t u   => .eq pos t u
  | .lt t u   => .lt pos t u
  | .mem t Z  => .mem pos t Z
  | .neg p    => toArithNNF (!pos) p
  | .imp p q  =>
    if pos then .or (toArithNNF false p) (toArithNNF true q)
    else .and (toArithNNF true p) (toArithNNF false q)
  | .all0 z p =>
    if pos then .all0 z (toArithNNF true p)
    else .ex0 z (toArithNNF false p)
  | .all1 _ _ => .eq false .zero .zero

/-- Strictly-positive syntactic comprehension set codes (`stg S ≥ 1`). -/
inductive SetCode : Type where
  | empty      : SetCode
  | acc        : L2.Form → Nat → Nat → List (Nat × Nat) → List (Nat × SetCode) → SetCode
  | pi11       : L2.Form → Nat → Nat → List (Nat × Nat) → List (Nat × SetCode) → SetCode
  | failBranch : L2.Form → Nat → Nat → List (Nat × Nat) → List (Nat × SetCode) → Nat → SetCode
  deriving Repr

mutual
def setCodeEq : SetCode → SetCode → Bool
  | .empty, .empty => true
  | .acc p1 y1 x1 r1 s1, .acc p2 y2 x2 r2 s2 =>
    (p1 == p2) && (y1 == y2) && (x1 == x2) && (r1 == r2) && setEnvListEq s1 s2
  | .pi11 a1 x1 Y1 r1 s1, .pi11 a2 x2 Y2 r2 s2 =>
    (a1 == a2) && (x1 == x2) && (Y1 == Y2) && (r1 == r2) && setEnvListEq s1 s2
  | .failBranch a1 x1 Y1 r1 s1 n1, .failBranch a2 x2 Y2 r2 s2 n2 =>
    (a1 == a2) && (x1 == x2) && (Y1 == Y2) && (r1 == r2) && setEnvListEq s1 s2 && (n1 == n2)
  | _, _ => false

def setEnvListEq : List (Nat × SetCode) → List (Nat × SetCode) → Bool
  | [], [] => true
  | (k1, c1) :: xs, (k2, c2) :: ys => (k1 == k2) && setCodeEq c1 c2 && setEnvListEq xs ys
  | _, _ => false
end

mutual
theorem setCodeEq_iff : (S1 S2 : SetCode) → (setCodeEq S1 S2 = true ↔ S1 = S2)
  | .empty, .empty => by simp [setCodeEq]
  | .acc p1 y1 x1 r1 s1, .acc p2 y2 x2 r2 s2 => by
    simp only [setCodeEq, Bool.and_eq_true, beq_iff_eq, setEnvListEq_iff s1 s2]
    constructor
    · rintro ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
    · intro h; injection h with h1 h2 h3 h4 h5; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  | .pi11 a1 x1 Y1 r1 s1, .pi11 a2 x2 Y2 r2 s2 => by
    simp only [setCodeEq, Bool.and_eq_true, beq_iff_eq, setEnvListEq_iff s1 s2]
    constructor
    · rintro ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
    · intro h; injection h with h1 h2 h3 h4 h5; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  | .failBranch a1 x1 Y1 r1 s1 n1, .failBranch a2 x2 Y2 r2 s2 n2 => by
    simp only [setCodeEq, Bool.and_eq_true, beq_iff_eq, setEnvListEq_iff s1 s2]
    constructor
    · rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
    · intro h; injection h with h1 h2 h3 h4 h5 h6; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  | .empty, .acc .. | .empty, .pi11 .. | .empty, .failBranch ..
  | .acc .., .empty | .acc .., .pi11 .. | .acc .., .failBranch ..
  | .pi11 .., .empty | .pi11 .., .acc .. | .pi11 .., .failBranch ..
  | .failBranch .., .empty | .failBranch .., .acc .. | .failBranch .., .pi11 .. => by
    simp [setCodeEq]

theorem setEnvListEq_iff : (xs ys : List (Nat × SetCode)) → (setEnvListEq xs ys = true ↔ xs = ys)
  | [], [] => by simp [setEnvListEq]
  | [], _ :: _ => by simp [setEnvListEq]
  | _ :: _, [] => by simp [setEnvListEq]
  | (k1, c1) :: xs, (k2, c2) :: ys => by
    simp only [setEnvListEq, Bool.and_eq_true, beq_iff_eq, setCodeEq_iff c1 c2, setEnvListEq_iff xs ys]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    · intro h; injection h with hp htl; injection hp with hk hc; exact ⟨⟨hk, hc⟩, htl⟩
end

instance : DecidableEq SetCode := fun a b =>
  if h : setCodeEq a b = true then isTrue ((setCodeEq_iff a b).mp h)
  else isFalse (fun heq => h ((setCodeEq_iff a b).mpr heq))

mutual
def stg : SetCode → Nat
  | .empty => 1
  | .acc _ _ _ _ σ => maxStg σ + 1
  | .pi11 _ _ _ _ σ => maxStg σ + 1
  | .failBranch _ _ _ _ σ _ => maxStg σ + 2

def maxStg : List (Nat × SetCode) → Nat
  | [] => 0
  | (_, C) :: rest => max (stg C) (maxStg rest)
end

theorem stg_pos : (S : SetCode) → 1 ≤ stg S
  | .empty => Nat.le_refl 1
  | .acc .. => by simp [stg]
  | .pi11 .. => by simp [stg]
  | .failBranch .. => by simp [stg]

def lookupNum : List (Nat × Nat) → PA.Env
  | [], _ => 0
  | (k, v) :: rest, x => if x = k then v else lookupNum rest x

def applyLoc (base : PA.Env) : List (Nat × Nat) → PA.Env
  | [] => base
  | (k, v) :: rest => (applyLoc base rest).update k v

def lookupSetOpt : List (Nat × SetCode) → Nat → Option SetCode
  | [], _ => none
  | (k, C) :: rest, X => if X = k then some C else lookupSetOpt rest X

theorem lookupSetOpt_stg_le : {σ : List (Nat × SetCode)} → {X : Nat} → {C : SetCode} →
    lookupSetOpt σ X = some C → stg C ≤ maxStg σ
  | [], _, _, h => nomatch h
  | (k, C0) :: rest, X, C, h => by
    simp only [lookupSetOpt] at h
    by_cases hX : X = k
    · simp only [hX, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [maxStg, Nat.le_max_left]
    · simp only [hX, ↓reduceIte] at h
      exact Nat.le_trans (lookupSetOpt_stg_le h) (by simp [maxStg, Nat.le_max_right])

/-! ## 3. Closed Infinitary NNF Formulas (`InfForm`), Rank (`RankLe`), and Positivity (`IsPos`) -/

inductive InfForm : Type where
  | lit    : Bool → InfForm
  | guardN : Bool → Nat → InfForm
  | atomP  : Bool → SetCode → Elem → InfForm
  | and    : InfForm → InfForm → InfForm
  | or     : InfForm → InfForm → InfForm
  | all0   : (Nat → InfForm) → InfForm
  | ex0    : (Nat → InfForm) → InfForm
  | all1   : (SetCode → InfForm) → InfForm
  | ex1    : (SetCode → InfForm) → InfForm

namespace InfForm

def neg : InfForm → InfForm
  | .lit b         => .lit (!b)
  | .guardN pos m  => .guardN (!pos) m
  | .atomP pos S e => .atomP (!pos) S e
  | .and A B       => .or A.neg B.neg
  | .or  A B       => .and A.neg B.neg
  | .all0 f        => .ex0 (fun n => (f n).neg)
  | .ex0  f        => .all0 (fun n => (f n).neg)
  | .all1 F        => .ex1 (fun S => (F S).neg)
  | .ex1  F        => .all1 (fun S => (F S).neg)

@[simp] theorem neg_neg : (A : InfForm) → A.neg.neg = A
  | .lit b         => by simp [neg]
  | .guardN pos m  => by simp [neg]
  | .atomP pos S e => by simp [neg]
  | .and A B       => by simp [neg, neg_neg A, neg_neg B]
  | .or  A B       => by simp [neg, neg_neg A, neg_neg B]
  | .all0 f        => by simp [neg]; funext n; exact neg_neg (f n)
  | .ex0  f        => by simp [neg]; funext n; exact neg_neg (f n)
  | .all1 F        => by simp [neg]; funext S; exact neg_neg (F S)
  | .ex1  F        => by simp [neg]; funext S; exact neg_neg (F S)

end InfForm

/-- Uniform finite syntactic formula rank (`lit`, `guardN`, `atomP` all have rank `0`). -/
inductive RankLe : Nat → InfForm → Prop where
  | lit (r : Nat) (b : Bool) : RankLe r (.lit b)
  | guardN (r : Nat) (pos : Bool) (m : Nat) : RankLe r (.guardN pos m)
  | atomP (r : Nat) (pos : Bool) (S : SetCode) (e : Elem) : RankLe r (.atomP pos S e)
  | and {r : Nat} {A B : InfForm} : RankLe r A → RankLe r B → RankLe (r + 1) (.and A B)
  | or  {r : Nat} {A B : InfForm} : RankLe r A → RankLe r B → RankLe (r + 1) (.or A B)
  | all0 {r : Nat} {f : Nat → InfForm} : (∀ n : Nat, RankLe r (f n)) → RankLe (r + 1) (.all0 f)
  | ex0  {r : Nat} {f : Nat → InfForm} : (∀ n : Nat, RankLe r (f n)) → RankLe (r + 1) (.ex0 f)
  | all1 {r : Nat} {F : SetCode → InfForm} : (∀ S : SetCode, RankLe r (F S)) → RankLe (r + 1) (.all1 F)
  | ex1  {r : Nat} {F : SetCode → InfForm} : (∀ S : SetCode, RankLe r (F S)) → RankLe (r + 1) (.ex1 F)

theorem RankLe_mono {r1 r2 : Nat} {A : InfForm} (h : r1 ≤ r2) (hr : RankLe r1 A) :
    RankLe r2 A := by
  induction hr generalizing r2 with
  | lit _ b => exact .lit r2 b
  | guardN _ pos m => exact .guardN r2 pos m
  | atomP _ pos S e => exact .atomP r2 pos S e
  | and _ _ ihA ihB =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .and (ihA (by omega)) (ihB (by omega))
  | or _ _ ihA ihB =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .or (ihA (by omega)) (ihB (by omega))
  | all0 _ ihf =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .all0 (fun n => ihf n (by omega))
  | ex0 _ ihf =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .ex0 (fun n => ihf n (by omega))
  | all1 _ ihF =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .all1 (fun S => ihF S (by omega))
  | ex1 _ ihF =>
    cases r2 with
    | zero => omega
    | succ r2' => exact .ex1 (fun S => ihF S (by omega))

theorem RankLe_neg {r : Nat} {A : InfForm} (hr : RankLe r A) : RankLe r A.neg := by
  induction hr with
  | lit r b => exact .lit r (!b)
  | guardN r pos m => exact .guardN r (!pos) m
  | atomP r pos S e => exact .atomP r (!pos) S e
  | and _ _ ihA ihB => exact .or ihA ihB
  | or _ _ ihA ihB => exact .and ihA ihB
  | all0 _ ihf => exact .ex0 ihf
  | ex0 _ ihf => exact .all0 ihf
  | all1 _ ihF => exact .ex1 ihF
  | ex1 _ ihF => exact .all1 ihF

/-- Arithmetical infinitary formulas (`no .all1 / .ex1`). -/
def IsArithInf : InfForm → Prop
  | .lit _       => True
  | .guardN _ _  => True
  | .atomP _ _ _ => True
  | .and A B     => IsArithInf A ∧ IsArithInf B
  | .or  A B     => IsArithInf A ∧ IsArithInf B
  | .all0 f      => ∀ n : Nat, IsArithInf (f n)
  | .ex0  f      => ∀ n : Nat, IsArithInf (f n)
  | .all1 _      => False
  | .ex1  _      => False

/-- Buchholz positivity `Pos_j` (`IsArithInf`, positive `P` of `stg ≤ j`, negative `P` of `stg < j`).
    Note `IsPos 0 F` forbids all `.atomP`, `.all1`, and `.ex1` because `1 ≤ stg S` for every `S`. -/
def IsPos (j : Nat) : InfForm → Prop
  | .lit _           => True
  | .guardN _ _      => True
  | .atomP true S _  => stg S ≤ j
  | .atomP false S _ => stg S < j
  | .and A B         => IsPos j A ∧ IsPos j B
  | .or  A B         => IsPos j A ∧ IsPos j B
  | .all0 f          => ∀ n : Nat, IsPos j (f n)
  | .ex0  f          => ∀ n : Nat, IsPos j (f n)
  | .all1 _          => False
  | .ex1  _          => False

theorem IsPos_mono {j1 j2 : Nat} (hle : j1 ≤ j2) : {F : InfForm} → IsPos j1 F → IsPos j2 F
  | .lit _, _ => trivial
  | .guardN _ _, _ => trivial
  | .atomP true _ _, h => Nat.le_trans h hle
  | .atomP false _ _, h => Nat.lt_of_lt_of_le h hle
  | .and _ _, ⟨h1, h2⟩ => ⟨IsPos_mono hle h1, IsPos_mono hle h2⟩
  | .or _ _, ⟨h1, h2⟩ => ⟨IsPos_mono hle h1, IsPos_mono hle h2⟩
  | .all0 _, hf => fun n => IsPos_mono hle (hf n)
  | .ex0 _, hf => fun n => IsPos_mono hle (hf n)
  | .all1 _, h => nomatch h
  | .ex1 _, h => nomatch h

theorem IsPos_isArith {j : Nat} : {F : InfForm} → IsPos j F → IsArithInf F
  | .lit _, _ => trivial
  | .guardN _ _, _ => trivial
  | .atomP _ _ _, _ => trivial
  | .and _ _, ⟨h1, h2⟩ => ⟨IsPos_isArith h1, IsPos_isArith h2⟩
  | .or _ _, ⟨h1, h2⟩ => ⟨IsPos_isArith h1, IsPos_isArith h2⟩
  | .all0 _, hf => fun n => IsPos_isArith (hf n)
  | .ex0 _, hf => fun n => IsPos_isArith (hf n)
  | .all1 _, h => nomatch h
  | .ex1 _, h => nomatch h

/-- Whether `S` occurs anywhere inside an `IsArithInf` formula `F`. -/
def MentionsSet (S : SetCode) : InfForm → Prop
  | .lit _          => False
  | .guardN _ _     => False
  | .atomP _ S' _   => S' = S
  | .and A B        => MentionsSet S A ∨ MentionsSet S B
  | .or  A B        => MentionsSet S A ∨ MentionsSet S B
  | .all0 f         => ∃ n : Nat, MentionsSet S (f n)
  | .ex0  f         => ∃ n : Nat, MentionsSet S (f n)
  | .all1 _         => True
  | .ex1  _         => True

/-- Positive substitution of `G e` for `.atomP true S e` (leaving `.atomP false S e` untouched). -/
def substPosP (S : SetCode) (G : Elem → InfForm) : InfForm → InfForm
  | .lit b           => .lit b
  | .guardN pos m    => .guardN pos m
  | .atomP true S' e => if S' = S then G e else .atomP true S' e
  | .atomP false S' e => .atomP false S' e
  | .and A B         => .and (substPosP S G A) (substPosP S G B)
  | .or  A B         => .or (substPosP S G A) (substPosP S G B)
  | .all0 f          => .all0 (fun n => substPosP S G (f n))
  | .ex0  f          => .ex0 (fun n => substPosP S G (f n))
  | .all1 F          => .all1 (fun X => substPosP S G (F X))
  | .ex1  F          => .ex1 (fun X => substPosP S G (F X))

theorem substPosP_id_of_not_mentions {S : SetCode} {G : Elem → InfForm} :
    {F : InfForm} → ¬ MentionsSet S F → substPosP S G F = F
  | .lit _, _ => rfl
  | .guardN _ _, _ => rfl
  | .atomP true S' e, h => by
    have hne : S' ≠ S := h
    simp [substPosP, hne]
  | .atomP false _ _, _ => rfl
  | .and A B, h => by
    have hA : ¬ MentionsSet S A := fun ha => h (.inl ha)
    have hB : ¬ MentionsSet S B := fun hb => h (.inr hb)
    simp [substPosP, substPosP_id_of_not_mentions hA, substPosP_id_of_not_mentions hB]
  | .or A B, h => by
    have hA : ¬ MentionsSet S A := fun ha => h (.inl ha)
    have hB : ¬ MentionsSet S B := fun hb => h (.inr hb)
    simp [substPosP, substPosP_id_of_not_mentions hA, substPosP_id_of_not_mentions hB]
  | .all0 f, h => by
    simp only [substPosP]; congr 1; funext n
    exact substPosP_id_of_not_mentions (fun hn => h ⟨n, hn⟩)
  | .ex0 f, h => by
    simp only [substPosP]; congr 1; funext n
    exact substPosP_id_of_not_mentions (fun hn => h ⟨n, hn⟩)
  | .all1 _, h => nomatch h trivial
  | .ex1 _, h => nomatch h trivial

theorem not_mentions_of_isPos_lt {S : SetCode} {j : Nat} (hj : j < stg S) :
    {F : InfForm} → IsPos j F → ¬ MentionsSet S F
  | .lit _, _, hm => nomatch hm
  | .guardN _ _, _, hm => nomatch hm
  | .atomP true S' _, h, hm => by
    change S' = S at hm; subst hm
    change stg S' ≤ j at h; omega
  | .atomP false S' _, h, hm => by
    change S' = S at hm; subst hm
    change stg S' < j at h; omega
  | .and _ _, ⟨h1, _⟩, .inl m1 => not_mentions_of_isPos_lt hj h1 m1
  | .and _ _, ⟨_, h2⟩, .inr m2 => not_mentions_of_isPos_lt hj h2 m2
  | .or _ _, ⟨h1, _⟩, .inl m1 => not_mentions_of_isPos_lt hj h1 m1
  | .or _ _, ⟨_, h2⟩, .inr m2 => not_mentions_of_isPos_lt hj h2 m2
  | .all0 _, hf, ⟨n, mn⟩ => not_mentions_of_isPos_lt hj (hf n) mn
  | .ex0 _, hf, ⟨n, mn⟩ => not_mentions_of_isPos_lt hj (hf n) mn
  | .all1 _, h, _ => nomatch h
  | .ex1 _, h, _ => nomatch h

theorem substPosP_id_of_isPos_lt {S : SetCode} {G : Elem → InfForm} {j : Nat}
    (hj : j < stg S) {F : InfForm} (hpos : IsPos j F) : substPosP S G F = F :=
  substPosP_id_of_not_mentions (not_mentions_of_isPos_lt hj hpos)

theorem RankLe_substPosP {S : SetCode} {G : Elem → InfForm} {rF rG : Nat}
    (hG : ∀ e : Elem, RankLe rG (G e)) {F : InfForm} (hF : RankLe rF F) :
    RankLe (rF + rG) (substPosP S G F) := by
  induction hF with
  | lit r b => exact .lit (r + rG) b
  | guardN r pos m => exact .guardN (r + rG) pos m
  | atomP r pos S' e =>
    cases pos with
    | false => exact .atomP (r + rG) false S' e
    | true =>
      simp only [substPosP]
      by_cases h : S' = S
      · simp only [h, ↓reduceIte]
        exact RankLe_mono (by omega) (hG e)
      · simp only [h, ↓reduceIte]
        exact .atomP (r + rG) true S' e
  | @and r A B _ _ ihA ihB =>
    have heq : (r + 1) + rG = (r + rG) + 1 := by omega
    rw [heq]; exact .and ihA ihB
  | @or r A B _ _ ihA ihB =>
    have heq : (r + 1) + rG = (r + rG) + 1 := by omega
    rw [heq]; exact .or ihA ihB
  | @all0 r f _ ihf =>
    have heq : (r + 1) + rG = (r + rG) + 1 := by omega
    rw [heq]; exact .all0 ihf
  | @ex0 r f _ ihf =>
    have heq : (r + 1) + rG = (r + rG) + 1 := by omega
    rw [heq]; exact .ex0 ihf
  | @all1 r F0 _ ihF =>
    have heq : (r + 1) + rG = (r + rG) + 1 := by omega
    rw [heq]; exact .all1 ihF
  | @ex1 r F0 _ ihF =>
    have heq : (r + 1) + rG = (r + rG) + 1 := by omega
    rw [heq]; exact .ex1 ihF

/-! ## 4. Relativized `L2` Translation (`translateL2`) and Bounded-Stage `translateArith` -/

def l2Rank : L2.Form → Nat
  | .eq _ _   => 0
  | .lt _ _   => 0
  | .mem _ _  => 0
  | .neg p    => l2Rank p
  | .imp p q  => max (l2Rank p) (l2Rank q) + 1
  | .all0 _ p => l2Rank p + 2
  | .all1 _ p => l2Rank p + 2

abbrev CodeSetEnv := Nat → SetCode

def CodeSetEnv.update (senv : CodeSetEnv) (X : Nat) (S : SetCode) : CodeSetEnv :=
  fun Y => if Y = X then S else senv Y

/-- Relativized `L2` translation `p ↦ p^N` (`∀⁰ x` guarded by `¬N(n)`, `∀¹ X` guarded by `¬N(stg S)`). -/
def translateL2 (env0 : PA.Env) (env1 : CodeSetEnv) : L2.Form → InfForm
  | .eq t u   => .lit (decide (t.eval env0 = u.eval env0))
  | .lt t u   => .lit (decide (t.eval env0 < u.eval env0))
  | .mem t X  => .atomP true (env1 X) (.num (t.eval env0))
  | .neg p    => (translateL2 env0 env1 p).neg
  | .imp p q  => .or (translateL2 env0 env1 p).neg (translateL2 env0 env1 q)
  | .all0 x p => .all0 (fun n => .or (.guardN false n) (translateL2 (env0.update x n) env1 p))
  | .all1 X p => .all1 (fun S => .or (.guardN false (stg S)) (translateL2 env0 (env1.update X S) p))

theorem RankLe_translateL2 : (p : L2.Form) → (env0 : PA.Env) → (env1 : CodeSetEnv) →
    RankLe (l2Rank p) (translateL2 env0 env1 p)
  | .eq _ _, _, _ => .lit 0 _
  | .lt _ _, _, _ => .lit 0 _
  | .mem _ _, _, _ => .atomP 0 _ _ _
  | .neg p, env0, env1 => RankLe_neg (RankLe_translateL2 p env0 env1)
  | .imp p q, env0, env1 =>
    .or (RankLe_mono (Nat.le_max_left _ _) (RankLe_neg (RankLe_translateL2 p env0 env1)))
        (RankLe_mono (Nat.le_max_right _ _) (RankLe_translateL2 q env0 env1))
  | .all0 x p, env0, env1 =>
    .all0 (fun n => .or (.guardN (l2Rank p) false n)
      (RankLe_translateL2 p (env0.update x n) env1))
  | .all1 X p, env0, env1 =>
    .all1 (fun S => .or (.guardN (l2Rank p) false (stg S))
      (RankLe_translateL2 p env0 (env1.update X S)))

def nnfRank : ArithNNF → Nat
  | .eq _ _ _  => 0
  | .lt _ _ _  => 0
  | .mem _ _ _ => 0
  | .and A B   => max (nnfRank A) (nnfRank B) + 1
  | .or  A B   => max (nnfRank A) (nnfRank B) + 1
  | .all0 _ A  => nnfRank A + 2
  | .ex0  _ A  => nnfRank A + 2

def evalArithNNF (env0 : PA.Env) (env1 : CodeSetEnv) : ArithNNF → InfForm
  | .eq pos t u  => .lit (if pos then decide (t.eval env0 = u.eval env0)
                          else !decide (t.eval env0 = u.eval env0))
  | .lt pos t u  => .lit (if pos then decide (t.eval env0 < u.eval env0)
                          else !decide (t.eval env0 < u.eval env0))
  | .mem pos t Z => .atomP pos (env1 Z) (.num (t.eval env0))
  | .and A B     => .and (evalArithNNF env0 env1 A) (evalArithNNF env0 env1 B)
  | .or  A B     => .or  (evalArithNNF env0 env1 A) (evalArithNNF env0 env1 B)
  | .all0 z A    => .all0 (fun m => .or (.guardN false m) (evalArithNNF (env0.update z m) env1 A))
  | .ex0  z A    => .ex0  (fun m => .and (.guardN true m) (evalArithNNF (env0.update z m) env1 A))

theorem RankLe_evalArithNNF : (φ : ArithNNF) → (env0 : PA.Env) → (env1 : CodeSetEnv) →
    RankLe (nnfRank φ) (evalArithNNF env0 env1 φ)
  | .eq _ _ _, _, _ => .lit 0 _
  | .lt _ _ _, _, _ => .lit 0 _
  | .mem _ _ _, _, _ => .atomP 0 _ _ _
  | .and A B, env0, env1 =>
    .and (RankLe_mono (Nat.le_max_left _ _) (RankLe_evalArithNNF A env0 env1))
         (RankLe_mono (Nat.le_max_right _ _) (RankLe_evalArithNNF B env0 env1))
  | .or A B, env0, env1 =>
    .or (RankLe_mono (Nat.le_max_left _ _) (RankLe_evalArithNNF A env0 env1))
        (RankLe_mono (Nat.le_max_right _ _) (RankLe_evalArithNNF B env0 env1))
  | .all0 z A, env0, env1 =>
    .all0 (fun m => .or (.guardN (nnfRank A) false m)
      (RankLe_evalArithNNF A (env0.update z m) env1))
  | .ex0 z A, env0, env1 =>
    .ex0 (fun m => .and (.guardN (nnfRank A) true m)
      (RankLe_evalArithNNF A (env0.update z m) env1))

theorem evalArithNNF_toArithNNF : (p : L2.Form) → IsArith p → (pos : Bool) →
    (env0 : PA.Env) → (env1 : CodeSetEnv) →
    evalArithNNF env0 env1 (toArithNNF pos p) =
      (if pos then translateL2 env0 env1 p else (translateL2 env0 env1 p).neg)
  | .eq t u, _, pos, env0, env1 => by cases pos <;> rfl
  | .lt t u, _, pos, env0, env1 => by cases pos <;> rfl
  | .mem t Z, _, pos, env0, env1 => by cases pos <;> rfl
  | .neg p, hp, pos, env0, env1 => by
    rw [toArithNNF, evalArithNNF_toArithNNF p hp (!pos) env0 env1]
    cases pos <;> simp [translateL2]
  | .imp p q, ⟨hp, hq⟩, pos, env0, env1 => by
    cases pos with
    | true =>
      simp [toArithNNF, evalArithNNF, translateL2,
        evalArithNNF_toArithNNF p hp false env0 env1,
        evalArithNNF_toArithNNF q hq true env0 env1]
    | false =>
      simp [toArithNNF, evalArithNNF, translateL2, InfForm.neg,
        evalArithNNF_toArithNNF p hp true env0 env1,
        evalArithNNF_toArithNNF q hq false env0 env1]
  | .all0 z p, hp, pos, env0, env1 => by
    cases pos with
    | true =>
      change evalArithNNF env0 env1 (.all0 z (toArithNNF true p)) =
        translateL2 env0 env1 (.all0 z p)
      simp only [evalArithNNF, translateL2]
      congr 1; funext m; congr 1
      simpa using evalArithNNF_toArithNNF p hp true (env0.update z m) env1
    | false =>
      change evalArithNNF env0 env1 (.ex0 z (toArithNNF false p)) =
        (translateL2 env0 env1 (.all0 z p)).neg
      simp only [evalArithNNF, translateL2, InfForm.neg, Bool.not_false]
      congr 1; funext m; congr 1
      simpa using evalArithNNF_toArithNNF p hp false (env0.update z m) env1
  | .all1 _ _, h, _, _, _ => nomatch h

/-- Stage-bounded arithmetical evaluation over finite association list `σ`
    (guaranteed `IsPos j` for every `j > maxStg σ`, even on malformed inputs). -/
def evalSetAtom (σ : List (Nat × SetCode)) (pos : Bool) (Z m : Nat) : InfForm :=
  match lookupSetOpt σ Z with
  | some C => .atomP pos C (.num m)
  | none   => .lit (!pos)

theorem evalSetAtom_isPos {σ : List (Nat × SetCode)} {j : Nat} (hj : maxStg σ < j)
    (pos : Bool) (Z m : Nat) : IsPos j (evalSetAtom σ pos Z m) := by
  unfold evalSetAtom
  cases h : lookupSetOpt σ Z with
  | none => trivial
  | some C =>
    have hle := lookupSetOpt_stg_le h
    cases pos with
    | true => exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle hj)
    | false => exact Nat.lt_of_le_of_lt hle hj

theorem evalSetAtom_not_mentions {σ : List (Nat × SetCode)} {S : SetCode} (hS : maxStg σ < stg S)
    (pos : Bool) (Z m : Nat) : ¬ MentionsSet S (evalSetAtom σ pos Z m) := by
  unfold evalSetAtom
  cases h : lookupSetOpt σ Z with
  | none => intro hm; nomatch hm
  | some C =>
    have hle := lookupSetOpt_stg_le h
    rintro rfl
    omega

def evalArithBounded (env0 : PA.Env) (σ : List (Nat × SetCode)) (pos : Bool) : L2.Form → InfForm
  | .eq t u   => .lit (if pos then decide (t.eval env0 = u.eval env0)
                       else !decide (t.eval env0 = u.eval env0))
  | .lt t u   => .lit (if pos then decide (t.eval env0 < u.eval env0)
                       else !decide (t.eval env0 < u.eval env0))
  | .mem t Z  => evalSetAtom σ pos Z (t.eval env0)
  | .neg p    => evalArithBounded env0 σ (!pos) p
  | .imp p q  =>
    if pos then .or (evalArithBounded env0 σ false p) (evalArithBounded env0 σ true q)
    else .and (evalArithBounded env0 σ true p) (evalArithBounded env0 σ false q)
  | .all0 x p =>
    if pos then .all0 (fun n => .or (.guardN false n) (evalArithBounded (env0.update x n) σ true p))
    else .ex0 (fun n => .and (.guardN true n) (evalArithBounded (env0.update x n) σ false p))
  | .all1 _ _ => .lit (!pos)

theorem evalArithBounded_neg : (p : L2.Form) → (env0 : PA.Env) → (σ : List (Nat × SetCode)) →
    (pos : Bool) → (evalArithBounded env0 σ pos p).neg = evalArithBounded env0 σ (!pos) p
  | .eq _ _, _, _, pos => by cases pos <;> simp [evalArithBounded, InfForm.neg]
  | .lt _ _, _, _, pos => by cases pos <;> simp [evalArithBounded, InfForm.neg]
  | .mem t Z, env0, σ, pos => by
    unfold evalArithBounded evalSetAtom
    cases lookupSetOpt σ Z <;> cases pos <;> simp [InfForm.neg]
  | .neg p, env0, σ, pos => evalArithBounded_neg p env0 σ (!pos)
  | .imp p q, env0, σ, pos => by
    cases pos with
    | true =>
      simp [evalArithBounded, InfForm.neg,
        evalArithBounded_neg p env0 σ false, evalArithBounded_neg q env0 σ true]
    | false =>
      simp [evalArithBounded, InfForm.neg,
        evalArithBounded_neg p env0 σ true, evalArithBounded_neg q env0 σ false]
  | .all0 x p, env0, σ, pos => by
    cases pos with
    | true =>
      change (InfForm.all0 (fun n => .or (.guardN false n)
        (evalArithBounded (env0.update x n) σ true p))).neg =
        InfForm.ex0 (fun n => .and (.guardN true n)
          (evalArithBounded (env0.update x n) σ false p))
      simp only [InfForm.neg, Bool.not_false]
      congr 1; funext n; congr 1
      exact evalArithBounded_neg p (env0.update x n) σ true
    | false =>
      change (InfForm.ex0 (fun n => .and (.guardN true n)
        (evalArithBounded (env0.update x n) σ false p))).neg =
        InfForm.all0 (fun n => .or (.guardN false n)
          (evalArithBounded (env0.update x n) σ true p))
      simp only [InfForm.neg, Bool.not_true]
      congr 1; funext n; congr 1
      exact evalArithBounded_neg p (env0.update x n) σ false
  | .all1 _ _, _, _, pos => by cases pos <;> simp [evalArithBounded, InfForm.neg]

theorem evalArithBounded_isPos {j : Nat} {σ : List (Nat × SetCode)} (hj : maxStg σ < j) :
    (p : L2.Form) → (env0 : PA.Env) → (pos : Bool) → IsPos j (evalArithBounded env0 σ pos p)
  | .eq _ _, _, _ => trivial
  | .lt _ _, _, _ => trivial
  | .mem t Z, env0, pos => evalSetAtom_isPos hj pos Z (t.eval env0)
  | .neg p, env0, pos => evalArithBounded_isPos hj p env0 (!pos)
  | .imp p q, env0, pos => by
    cases pos <;> exact ⟨evalArithBounded_isPos hj p env0 _, evalArithBounded_isPos hj q env0 _⟩
  | .all0 x p, env0, pos => by
    cases pos <;> exact fun n => ⟨trivial, evalArithBounded_isPos hj p (env0.update x n) _⟩
  | .all1 _ _, _, _ => trivial

theorem evalArithBounded_not_mentions {σ : List (Nat × SetCode)} {S : SetCode}
    (hS : maxStg σ < stg S) :
    (p : L2.Form) → (env0 : PA.Env) → (pos : Bool) →
    ¬ MentionsSet S (evalArithBounded env0 σ pos p)
  | .eq _ _, _, _, hm => nomatch hm
  | .lt _ _, _, _, hm => nomatch hm
  | .mem t Z, env0, pos, hm => evalSetAtom_not_mentions hS pos Z (t.eval env0) hm
  | .neg p, env0, pos, hm => evalArithBounded_not_mentions hS p env0 (!pos) hm
  | .imp p q, env0, pos, hm => by
    cases pos
    · rcases hm with h | h
      · exact evalArithBounded_not_mentions hS p env0 true h
      · exact evalArithBounded_not_mentions hS q env0 false h
    · rcases hm with h | h
      · exact evalArithBounded_not_mentions hS p env0 false h
      · exact evalArithBounded_not_mentions hS q env0 true h
  | .all0 x p, env0, pos, hm => by
    cases pos
    · rcases hm with ⟨n, h | h⟩
      · nomatch h
      · exact evalArithBounded_not_mentions hS p (env0.update x n) false h
    · rcases hm with ⟨n, h | h⟩
      · nomatch h
      · exact evalArithBounded_not_mentions hS p (env0.update x n) true h
  | .all1 _ _, _, _, hm => nomatch hm

theorem RankLe_evalArithBounded : (p : L2.Form) → (env0 : PA.Env) → (σ : List (Nat × SetCode)) →
    (pos : Bool) → RankLe (l2Rank p) (evalArithBounded env0 σ pos p)
  | .eq _ _, _, _, _ => .lit 0 _
  | .lt _ _, _, _, _ => .lit 0 _
  | .mem t Z, env0, σ, pos => by
    unfold evalArithBounded evalSetAtom
    cases lookupSetOpt σ Z with
    | some C => exact .atomP 0 pos C (.num (t.eval env0))
    | none => exact .lit 0 (!pos)
  | .neg p, env0, σ, pos => RankLe_evalArithBounded p env0 σ (!pos)
  | .imp p q, env0, σ, pos => by
    cases pos with
    | true =>
      exact .or (RankLe_mono (Nat.le_max_left _ _) (RankLe_evalArithBounded p env0 σ false))
                (RankLe_mono (Nat.le_max_right _ _) (RankLe_evalArithBounded q env0 σ true))
    | false =>
      exact .and (RankLe_mono (Nat.le_max_left _ _) (RankLe_evalArithBounded p env0 σ true))
                 (RankLe_mono (Nat.le_max_right _ _) (RankLe_evalArithBounded q env0 σ false))
  | .all0 x p, env0, σ, pos => by
    cases pos with
    | true =>
      exact .all0 (fun n => .or (.guardN (l2Rank p) false n)
        (RankLe_evalArithBounded p (env0.update x n) σ true))
    | false =>
      exact .ex0 (fun n => .and (.guardN (l2Rank p) true n)
        (RankLe_evalArithBounded p (env0.update x n) σ false))
  | .all1 _ p, _, _, pos => .lit (l2Rank p + 2) (!pos)

/-! ## 5. Deterministic 4-Phase Schütte Search Tree & `unfoldSetCode` -/

structure TreeState where
  bits   : List Bool
  queue  : List (ArithNNF × List (Nat × Nat))
  exPool : List (Nat × ArithNNF × List (Nat × Nat))
  deriving DecidableEq, Repr

def initTreeState (φ0 : ArithNNF) : TreeState :=
  { bits := [], queue := [(φ0, [])], exPool := [] }

/-- Advance `TreeState` by one choice `c : Nat` at depth `d` (`none` = invalid/vacuous choice). -/
def stepTreeState (YVar : Nat) (baseEnv0 : PA.Env) (d : Nat) (st : TreeState) (c : Nat) :
    Option TreeState :=
  if d % 4 == 0 then
    match c with
    | 0 => some { st with bits := st.bits ++ [false] }
    | 1 => some { st with bits := st.bits ++ [true] }
    | _ => none
  else if d % 4 == 2 then
    if c == 0 then
      let p := d / 4
      let kw := nUnpair (nUnpair p).1
      match st.exPool[kw.1]? with
      | none => some st
      | some (z, A, loc) => some { st with queue := st.queue ++ [(A, (z, kw.2) :: loc)] }
    else none
  else
    match st.queue with
    | [] => if c == 0 then some st else none
    | (.eq _ _ _, _) :: rest => if c == 0 then some { st with queue := rest } else none
    | (.lt _ _ _, _) :: rest => if c == 0 then some { st with queue := rest } else none
    | (.mem pos t Z, loc) :: rest =>
      if c == 0 then
        if Z == YVar then
          let m := t.eval (applyLoc baseEnv0 loc)
          match st.bits[m]? with
          | some _ => some { st with queue := rest }
          | none   => some { st with queue := rest ++ [(.mem pos t Z, loc)] }
        else
          some { st with queue := rest }
      else none
    | (.or A B, loc) :: rest =>
      if c == 0 then some { st with queue := rest ++ [(A, loc), (B, loc)] } else none
    | (.and A B, loc) :: rest =>
      match c with
      | 0 => some { st with queue := rest ++ [(A, loc)] }
      | 1 => some { st with queue := rest ++ [(B, loc)] }
      | _ => none
    | (.ex0 z A, loc) :: rest =>
      if c == 0 then some { st with queue := rest, exPool := st.exPool ++ [(z, A, loc)] }
      else none
    | (.all0 z A, loc) :: rest =>
      some { st with queue := rest ++ [(A, (z, c) :: loc)] }

def stateAtAux (YVar : Nat) (baseEnv0 : PA.Env) : Nat → TreeState → List Nat → Option TreeState
  | _, st, [] => some st
  | d, st, c :: cs =>
    match stepTreeState YVar baseEnv0 d st c with
    | none => none
    | some st' => stateAtAux YVar baseEnv0 (d + 1) st' cs

def stateAt (φ0 : ArithNNF) (YVar : Nat) (baseEnv0 : PA.Env) (path : List Nat) : Option TreeState :=
  stateAtAux YVar baseEnv0 0 (initTreeState φ0) path

theorem stateAtAux_append (YVar : Nat) (baseEnv0 : PA.Env) :
    (d : Nat) → (st : TreeState) → (p1 p2 : List Nat) →
    stateAtAux YVar baseEnv0 d st (p1 ++ p2) =
      match stateAtAux YVar baseEnv0 d st p1 with
      | none => none
      | some st1 => stateAtAux YVar baseEnv0 (d + p1.length) st1 p2
  | d, st, [], p2 => by simp [stateAtAux]
  | d, st, c :: cs, p2 => by
    simp only [List.cons_append, stateAtAux, List.length_cons]
    cases stepTreeState YVar baseEnv0 d st c with
    | none => rfl
    | some st' =>
      dsimp only
      rw [stateAtAux_append YVar baseEnv0 (d + 1) st' cs p2]
      have heq : d + 1 + cs.length = d + (cs.length + 1) := by omega
      rw [heq]

theorem stateAt_snoc (φ0 : ArithNNF) (YVar : Nat) (baseEnv0 : PA.Env) (path : List Nat) (c : Nat) :
    stateAt φ0 YVar baseEnv0 (path ++ [c]) =
      match stateAt φ0 YVar baseEnv0 path with
      | none => none
      | some st => stepTreeState YVar baseEnv0 path.length st c := by
  unfold stateAt
  rw [stateAtAux_append]
  simp only [Nat.zero_add]
  cases stateAtAux YVar baseEnv0 0 (initTreeState φ0) path with
  | none => rfl
  | some st =>
    simp only [stateAtAux]
    cases stepTreeState YVar baseEnv0 path.length st c <;> rfl

/-- Unfold one search-tree node `(nVal, path)` of `S_tree = SetCode.pi11 α xVar YVar ρ σ`. -/
def unfoldTreeNode (S_tree : SetCode) (α : L2.Form) (xVar YVar : Nat)
    (ρ : List (Nat × Nat)) (σ : List (Nat × SetCode)) (nVal : Nat) (path : List Nat) : InfForm :=
  let baseEnv0 := (lookupNum ρ).update xVar nVal
  let φ0 := toArithNNF true α
  match stateAt φ0 YVar baseEnv0 path with
  | none => .lit true
  | some st =>
    let d := path.length
    let child (c : Nat) : InfForm := .atomP true S_tree (.node nVal (path ++ [c]))
    if d % 4 == 0 then
      .and (child 0) (child 1)
    else if d % 4 == 2 then
      let p := d / 4
      let kw := nUnpair (nUnpair p).1
      match st.exPool[kw.1]? with
      | none => child 0
      | some _ => .and (.guardN true kw.2) (child 0)
    else
      match st.queue with
      | [] => child 0
      | (.eq pos t u, loc) :: _ =>
        let env := applyLoc baseEnv0 loc
        let b := if pos then decide (t.eval env = u.eval env) else !decide (t.eval env = u.eval env)
        .or (.lit b) (child 0)
      | (.lt pos t u, loc) :: _ =>
        let env := applyLoc baseEnv0 loc
        let b := if pos then decide (t.eval env < u.eval env) else !decide (t.eval env < u.eval env)
        .or (.lit b) (child 0)
      | (.mem pos t Z, loc) :: _ =>
        let env := applyLoc baseEnv0 loc
        let m := t.eval env
        if Z == YVar then
          match st.bits[m]? with
          | some bit => .or (.lit (if pos then bit else !bit)) (child 0)
          | none     => child 0
        else
          .or (evalSetAtom σ pos Z m) (child 0)
      | (.or _ _, _) :: _ => child 0
      | (.and _ _, _) :: _ => .and (child 0) (child 1)
      | (.ex0 _ _, _) :: _ => child 0
      | (.all0 _ _, _) :: _ => .all0 (fun c => .or (.guardN false c) (child c))

/-- Formula asserting that `path` lies on the canonical leftmost failing branch of `S_tree` at `nVal`,
    including prefix failures `∀ m ≤ path.length, ¬W(path.take m)`. -/
def onFailBranchForm (S_tree : SetCode) (nVal : Nat) (path : List Nat) : InfForm :=
  .and
    (.all0 (fun m =>
      .or (.lit (!decide (m ≤ path.length)))
        (.atomP false S_tree (.node nVal (path.take m)))))
    (.all0 (fun idx =>
      .or (.lit (!decide (idx < path.length)))
        (.all0 (fun c' =>
          .or (.lit (!decide (c' < path.getD idx 0)))
            (.atomP true S_tree (.node nVal (path.take idx ++ [c'])))))))

/-- Canonical `Pos_{stg S}` unfolding `unfoldSetCode S e` for every `S : SetCode` and `e : Elem`. -/
def unfoldSetCode (S : SetCode) (e : Elem) : InfForm :=
  match S with
  | .empty => .lit false
  | .acc prec yVar xVar ρ σ =>
    match e with
    | .node _ _ => .lit false
    | .num nVal =>
      let base0 : PA.Env := (lookupNum ρ).update xVar nVal
      .all0 (fun y =>
        .or (.guardN false y)
          (.or (evalArithBounded (base0.update yVar y) σ false prec)
            (.atomP true (.acc prec yVar xVar ρ σ) (.num y))))
  | .pi11 α xVar YVar ρ σ =>
    let S_self := SetCode.pi11 α xVar YVar ρ σ
    match e with
    | .num nVal => .atomP true S_self (.node nVal [])
    | .node nVal path => unfoldTreeNode S_self α xVar YVar ρ σ nVal path
  | .failBranch α xVar YVar ρ σ nVal =>
    let S_tree := SetCode.pi11 α xVar YVar ρ σ
    match e with
    | .node _ _ => .lit false
    | .num k =>
      .ex0 (fun code =>
        let path := decodeList code
        if (path.length == 4 * k + 1) && (path[4 * k]? == some 1) then
          onFailBranchForm S_tree nVal path
        else
          .lit false)

def uRank : SetCode → Nat
  | .empty => 1
  | .acc prec _ _ _ _ => l2Rank prec + 3
  | .pi11 _ _ _ _ _ => 2
  | .failBranch _ _ _ _ _ _ => 6

theorem RankLe_onFailBranchForm (S_tree : SetCode) (nVal : Nat) (path : List Nat) :
    RankLe 5 (onFailBranchForm S_tree nVal path) := by
  unfold onFailBranchForm
  refine .and ?_ ?_
  · exact RankLe_mono (r1 := 2) (by omega)
      (.all0 (fun m => .or (.lit 0 _) (.atomP 0 _ _ _)))
  · exact .all0 (fun idx => .or (.lit 2 _)
      (.all0 (fun c' => .or (.lit 0 _) (.atomP 0 _ _ _))))

theorem RankLe_unfoldSetCode (S : SetCode) (e : Elem) : RankLe (uRank S) (unfoldSetCode S e) := by
  cases S with
  | empty =>
    unfold unfoldSetCode uRank
    exact .lit 1 false
  | acc prec yVar xVar ρ σ =>
    cases e with
    | node _ _ =>
      unfold unfoldSetCode uRank
      exact .lit _ false
    | num nVal =>
      unfold unfoldSetCode uRank
      refine .all0 (fun y => .or (.guardN _ false y) (.or ?_ (.atomP _ true _ _)))
      exact RankLe_evalArithBounded prec _ σ false
  | pi11 α xVar YVar ρ σ =>
    cases e with
    | num nVal =>
      unfold unfoldSetCode uRank
      exact .atomP 2 true _ _
    | node nVal path =>
      unfold unfoldSetCode unfoldTreeNode uRank
      dsimp only
      cases stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar nVal) path with
      | none => exact .lit 2 true
      | some st =>
        dsimp only
        split
        · exact .and (.atomP 1 _ _ _) (.atomP 1 _ _ _)
        · split
          · cases st.exPool[(nUnpair (nUnpair (path.length / 4)).1).1]? with
            | none => exact .atomP 2 _ _ _
            | some _ => exact .and (.guardN 1 _ _) (.atomP 1 _ _ _)
          · cases hq : st.queue with
            | nil => exact .atomP 2 _ _ _
            | cons hd tl =>
              rcases hd with ⟨φ, loc⟩
              cases φ with
              | eq _ _ _ => exact .or (.lit 1 _) (.atomP 1 _ _ _)
              | lt _ _ _ => exact .or (.lit 1 _) (.atomP 1 _ _ _)
              | mem pos t Z =>
                dsimp only
                split
                · cases st.bits[(t.eval (applyLoc ((lookupNum ρ).update xVar nVal) loc))]? with
                  | some _ => exact .or (.lit 1 _) (.atomP 1 _ _ _)
                  | none => exact .atomP 2 _ _ _
                · refine .or ?_ (.atomP 1 _ _ _)
                  unfold evalSetAtom
                  cases lookupSetOpt σ Z with
                  | some _ => exact .atomP 1 _ _ _
                  | none => exact .lit 1 _
              | or _ _ => exact .atomP 2 _ _ _
              | and _ _ => exact .and (.atomP 1 _ _ _) (.atomP 1 _ _ _)
              | ex0 _ _ => exact .atomP 2 _ _ _
              | all0 _ _ =>
                exact .all0 (fun c => .or (.guardN 0 false c) (.atomP 0 _ _ _))
  | failBranch α xVar YVar ρ σ nVal =>
    cases e with
    | node _ _ =>
      unfold unfoldSetCode uRank
      exact .lit 6 false
    | num k =>
      unfold unfoldSetCode uRank
      refine .ex0 (fun code => ?_)
      dsimp only
      split
      · exact RankLe_onFailBranchForm _ _ _
      · exact .lit 5 false

theorem unfoldSetCode_isPos (S : SetCode) (e : Elem) : IsPos (stg S) (unfoldSetCode S e) := by
  cases S with
  | empty =>
    unfold unfoldSetCode IsPos
    trivial
  | acc prec yVar xVar ρ σ =>
    cases e with
    | node _ _ =>
      unfold unfoldSetCode IsPos
      trivial
    | num nVal =>
      have hj : maxStg σ < stg (.acc prec yVar xVar ρ σ) := by simp [stg]
      unfold unfoldSetCode
      exact fun y => ⟨trivial, evalArithBounded_isPos hj prec _ false, Nat.le_refl _⟩
  | pi11 α xVar YVar ρ σ =>
    have hj : maxStg σ < stg (.pi11 α xVar YVar ρ σ) := by simp [stg]
    have hself : stg (.pi11 α xVar YVar ρ σ) ≤ stg (.pi11 α xVar YVar ρ σ) := Nat.le_refl _
    cases e with
    | num nVal =>
      unfold unfoldSetCode IsPos
      exact hself
    | node nVal path =>
      unfold unfoldSetCode unfoldTreeNode
      dsimp only
      cases stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar nVal) path with
      | none => trivial
      | some st =>
        dsimp only
        split
        · exact ⟨hself, hself⟩
        · split
          · cases st.exPool[(nUnpair (nUnpair (path.length / 4)).1).1]? with
            | none => exact hself
            | some _ => exact ⟨trivial, hself⟩
          · cases st.queue with
            | nil => exact hself
            | cons hd tl =>
              rcases hd with ⟨φ, loc⟩
              cases φ with
              | eq _ _ _ => exact ⟨trivial, hself⟩
              | lt _ _ _ => exact ⟨trivial, hself⟩
              | mem pos t Z =>
                dsimp only
                split
                · cases st.bits[(t.eval (applyLoc ((lookupNum ρ).update xVar nVal) loc))]? <;>
                    first | exact ⟨trivial, hself⟩ | exact hself
                · exact ⟨evalSetAtom_isPos hj pos Z _, hself⟩
              | or _ _ => exact hself
              | and _ _ => exact ⟨hself, hself⟩
              | ex0 _ _ => exact hself
              | all0 _ _ => exact fun _ => ⟨trivial, hself⟩
  | failBranch α xVar YVar ρ σ nVal =>
    have htree_lt : stg (.pi11 α xVar YVar ρ σ) < stg (.failBranch α xVar YVar ρ σ nVal) := by
      simp [stg]
    cases e with
    | node _ _ =>
      unfold unfoldSetCode IsPos
      trivial
    | num k =>
      unfold unfoldSetCode
      intro code
      dsimp only
      split
      · exact ⟨fun _ => ⟨trivial, htree_lt⟩,
               fun _ => ⟨trivial, fun _ => ⟨trivial, Nat.le_of_lt htree_lt⟩⟩⟩
      · trivial

/-- Crucial non-interference property for `§4.12`: if `S' ≠ S` and `stg S' ≤ stg S`,
    then `S` never occurs inside `unfoldSetCode S' e`! -/
theorem unfoldSetCode_not_mentions_of_ne {S S' : SetCode} (hne : S' ≠ S) (hle : stg S' ≤ stg S)
    (e : Elem) : ¬ MentionsSet S (unfoldSetCode S' e) := by
  cases S' with
  | empty =>
    unfold unfoldSetCode MentionsSet
    intro h; nomatch h
  | acc prec yVar xVar ρ σ =>
    have hj : maxStg σ < stg S := by simp [stg] at hle; omega
    cases e with
    | node _ _ =>
      unfold unfoldSetCode MentionsSet
      intro h; nomatch h
    | num nVal =>
      unfold unfoldSetCode
      intro hm
      rcases hm with ⟨y, h1 | h2 | h3⟩
      · nomatch h1
      · exact evalArithBounded_not_mentions hj prec _ false h2
      · exact hne h3
  | pi11 α xVar YVar ρ σ =>
    have hj : maxStg σ < stg S := by simp [stg] at hle; omega
    cases e with
    | num nVal =>
      unfold unfoldSetCode MentionsSet
      exact hne
    | node nVal path =>
      unfold unfoldSetCode unfoldTreeNode
      dsimp only
      cases stateAt (toArithNNF true α) YVar ((lookupNum ρ).update xVar nVal) path with
      | none => intro hm; nomatch hm
      | some st =>
        dsimp only
        split
        · rintro (h | h) <;> exact hne h
        · split
          · cases st.exPool[(nUnpair (nUnpair (path.length / 4)).1).1]? with
            | none => exact hne
            | some _ => rintro (h | h); nomatch h; exact hne h
          · cases st.queue with
            | nil => exact hne
            | cons hd tl =>
              rcases hd with ⟨φ, loc⟩
              cases φ with
              | eq _ _ _ => rintro (h | h); nomatch h; exact hne h
              | lt _ _ _ => rintro (h | h); nomatch h; exact hne h
              | mem pos t Z =>
                dsimp only
                split
                · cases st.bits[(t.eval (applyLoc ((lookupNum ρ).update xVar nVal) loc))]? with
                  | some _ => rintro (h | h); nomatch h; exact hne h
                  | none => exact hne
                · rintro (h | h)
                  · exact evalSetAtom_not_mentions hj pos Z _ h
                  · exact hne h
              | or _ _ => exact hne
              | and _ _ => rintro (h | h) <;> exact hne h
              | ex0 _ _ => exact hne
              | all0 _ _ => rintro ⟨c, h | h⟩; nomatch h; exact hne h
  | failBranch α xVar YVar ρ σ nVal =>
    have htree_ne : SetCode.pi11 α xVar YVar ρ σ ≠ S := by
      rintro rfl
      simp [stg] at hle
    cases e with
    | node _ _ =>
      unfold unfoldSetCode MentionsSet
      intro hm; nomatch hm
    | num k =>
      unfold unfoldSetCode
      rintro ⟨code, hcode⟩
      dsimp only at hcode
      split at hcode
      · rcases hcode with ⟨_, h | h⟩ | ⟨_, h | ⟨_, h | h⟩⟩
        · nomatch h
        · exact htree_ne h
        · nomatch h
        · nomatch h
        · exact htree_ne h
      · nomatch hcode

/-! ## 6. Environment Congruence & Capture-Avoiding Substitution for `translateL2` -/

theorem env_update_self (env : PA.Env) (x v1 v2 : Nat) :
    (env.update x v1).update x v2 = env.update x v2 := by
  funext y; unfold PA.Env.update; by_cases hy : y = x <;> simp [hy]

theorem env_update_comm (env : PA.Env) {x y : Nat} (hne : x ≠ y) (vx vy : Nat) :
    (env.update x vx).update y vy = (env.update y vy).update x vx := by
  funext z; unfold PA.Env.update
  by_cases hzx : z = x
  · subst hzx; simp [hne]
  · by_cases hzy : z = y
    · subst hzy; simp [hzx]
    · simp [hzx, hzy]

theorem codeSetEnv_update_self (env1 : CodeSetEnv) (X : Nat) (S1 S2 : SetCode) :
    (env1.update X S1).update X S2 = env1.update X S2 := by
  funext Y; unfold CodeSetEnv.update; by_cases hY : Y = X <;> simp [hY]

theorem codeSetEnv_update_comm (env1 : CodeSetEnv) {X Y : Nat} (hne : X ≠ Y) (SX SY : SetCode) :
    (env1.update X SX).update Y SY = (env1.update Y SY).update X SX := by
  funext Z; unfold CodeSetEnv.update
  by_cases hZX : Z = X
  · subst hZX; simp [hne]
  · by_cases hZY : Z = Y
    · subst hZY; simp [hZX]
    · simp [hZX, hZY]

theorem term_eval_congr : (t : PA.Term) → {e1 e2 : PA.Env} →
    (∀ v ∈ t.vars, e1 v = e2 v) → t.eval e1 = t.eval e2
  | .var i, _, _, h => h i (by simp [PA.Term.vars])
  | .zero, _, _, _ => rfl
  | .succ t, _, _, h => congrArg (· + 1) (term_eval_congr t h)
  | .add t u, _, _, h => by
    simp [PA.Term.eval,
      term_eval_congr t (fun v hv => h v (List.mem_append_left _ hv)),
      term_eval_congr u (fun v hv => h v (List.mem_append_right _ hv))]
  | .mul t u, _, _, h => by
    simp [PA.Term.eval,
      term_eval_congr t (fun v hv => h v (List.mem_append_left _ hv)),
      term_eval_congr u (fun v hv => h v (List.mem_append_right _ hv))]

theorem term_eval_update_not_mem (t : PA.Term) (env : PA.Env) {x : Nat} (hx : x ∉ t.vars)
    (val : Nat) : t.eval (env.update x val) = t.eval env :=
  term_eval_congr t fun v hv => by
    unfold PA.Env.update
    have hne : v ≠ x := fun heq => hx (heq ▸ hv)
    simp [hne]

theorem term_eval_subst (env : PA.Env) (x : Nat) (s : PA.Term) : (t : PA.Term) →
    (t.subst x s).eval env = t.eval (env.update x (s.eval env))
  | .var j => by
    simp only [PA.Term.subst]; by_cases h : j = x <;> simp [h, PA.Term.eval, PA.Env.update]
  | .zero => rfl
  | .succ t => congrArg (· + 1) (term_eval_subst env x s t)
  | .add t u => by
    simp [PA.Term.subst, PA.Term.eval, term_eval_subst env x s t, term_eval_subst env x s u]
  | .mul t u => by
    simp [PA.Term.subst, PA.Term.eval, term_eval_subst env x s t, term_eval_subst env x s u]

theorem translateL2_congr : (p : L2.Form) → {e0 e0' : PA.Env} → {e1 e1' : CodeSetEnv} →
    (∀ v ∈ p.freeNumVars, e0 v = e0' v) →
    (∀ X ∈ p.freeSetVars, e1 X = e1' X) →
    translateL2 e0 e1 p = translateL2 e0' e1' p
  | .eq t u, _, _, _, _, h0, _ => by
    simp [translateL2,
      term_eval_congr t (fun v hv => h0 v (List.mem_append_left _ hv)),
      term_eval_congr u (fun v hv => h0 v (List.mem_append_right _ hv))]
  | .lt t u, _, _, _, _, h0, _ => by
    simp [translateL2,
      term_eval_congr t (fun v hv => h0 v (List.mem_append_left _ hv)),
      term_eval_congr u (fun v hv => h0 v (List.mem_append_right _ hv))]
  | .mem t X, _, _, _, _, h0, h1 => by
    simp [translateL2, term_eval_congr t h0, h1 X (by simp [L2.Form.freeSetVars])]
  | .neg p, _, _, _, _, h0, h1 =>
    congrArg InfForm.neg (translateL2_congr p h0 h1)
  | .imp p q, _, _, _, _, h0, h1 => by
    simp [translateL2,
      translateL2_congr p (fun v hv => h0 v (List.mem_append_left _ hv))
        (fun X hX => h1 X (List.mem_append_left _ hX)),
      translateL2_congr q (fun v hv => h0 v (List.mem_append_right _ hv))
        (fun X hX => h1 X (List.mem_append_right _ hX))]
  | .all0 x p, e0, e0', e1, e1', h0, h1 => by
    simp only [translateL2]
    congr 1; funext n; congr 1
    apply translateL2_congr p _ h1
    intro v hv
    unfold PA.Env.update
    by_cases hvx : v = x
    · simp [hvx]
    · simp only [hvx, ↓reduceIte]
      exact h0 v (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvx⟩)
  | .all1 X p, e0, e0', e1, e1', h0, h1 => by
    simp only [translateL2]
    congr 1; funext S; congr 1
    apply translateL2_congr p h0
    intro Z hZ
    unfold CodeSetEnv.update
    by_cases hZX : Z = X
    · simp [hZX]
    · simp only [hZX, ↓reduceIte]
      exact h1 Z (List.mem_filter.mpr ⟨hZ, bne_iff_ne.mpr hZX⟩)

theorem translateL2_subst0 : (p : L2.Form) → (env0 : PA.Env) → (env1 : CodeSetEnv) →
    {x : Nat} → {s : PA.Term} → SafeSubst0 x s p →
    translateL2 env0 env1 (p.subst0 x s) = translateL2 (env0.update x (s.eval env0)) env1 p
  | .eq t u, env0, env1, _, _, _ => by simp [L2.Form.subst0, translateL2, term_eval_subst]
  | .lt t u, env0, env1, _, _, _ => by simp [L2.Form.subst0, translateL2, term_eval_subst]
  | .mem t X, env0, env1, _, _, _ => by simp [L2.Form.subst0, translateL2, term_eval_subst]
  | .neg p, env0, env1, _, _, hs => by
    simp [L2.Form.subst0, translateL2, translateL2_subst0 p env0 env1 hs]
  | .imp p q, env0, env1, _, _, ⟨hp, hq⟩ => by
    simp [L2.Form.subst0, translateL2,
      translateL2_subst0 p env0 env1 hp, translateL2_subst0 q env0 env1 hq]
  | .all0 y p, env0, env1, x, s, hs => by
    simp only [L2.Form.subst0]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, translateL2]
      congr 1; funext n; congr 1
      rw [env_update_self]
    · simp only [hyx, ↓reduceIte, translateL2]
      rcases hs with rfl | ⟨hynot, hsp⟩
      · exact absurd rfl hyx
      · congr 1; funext n; congr 1
        rw [translateL2_subst0 p (env0.update y n) env1 hsp,
            term_eval_update_not_mem s env0 hynot n,
            env_update_comm env0 hyx n (s.eval env0)]
  | .all1 X p, env0, env1, _, _, hs => by
    simp only [L2.Form.subst0, translateL2]
    congr 1; funext S; congr 1
    exact translateL2_subst0 p env0 (env1.update X S) hs

theorem translateL2_subst1 : (p : L2.Form) → (env0 : PA.Env) → (env1 : CodeSetEnv) →
    {X Y : Nat} → SafeSubst1 X Y p →
    translateL2 env0 env1 (p.subst1 X Y) = translateL2 env0 (env1.update X (env1 Y)) p
  | .eq _ _, _, _, _, _, _ => rfl
  | .lt _ _, _, _, _, _, _ => rfl
  | .mem t Z, env0, env1, X, Y, _ => by
    simp only [L2.Form.subst1, translateL2, CodeSetEnv.update]
    by_cases h : Z = X <;> simp [h]
  | .neg p, env0, env1, _, _, hs => by
    simp [L2.Form.subst1, translateL2, translateL2_subst1 p env0 env1 hs]
  | .imp p q, env0, env1, _, _, ⟨hp, hq⟩ => by
    simp [L2.Form.subst1, translateL2,
      translateL2_subst1 p env0 env1 hp, translateL2_subst1 q env0 env1 hq]
  | .all0 x p, env0, env1, _, _, hs => by
    simp only [L2.Form.subst1, translateL2]
    congr 1; funext n; congr 1
    exact translateL2_subst1 p (env0.update x n) env1 hs
  | .all1 Z p, env0, env1, X, Y, hs => by
    simp only [L2.Form.subst1]
    by_cases hZX : Z = X
    · subst hZX
      simp only [↓reduceIte, translateL2]
      congr 1; funext S; congr 1
      rw [codeSetEnv_update_self]
    · simp only [hZX, ↓reduceIte, translateL2]
      rcases hs with rfl | ⟨hZY, hsp⟩
      · exact absurd rfl hZX
      · congr 1; funext S; congr 1
        rw [translateL2_subst1 p env0 (env1.update Z S) hsp]
        have hY_eq : (env1.update Z S) Y = env1 Y := by
          unfold CodeSetEnv.update; simp [Ne.symm hZY]
        rw [hY_eq, codeSetEnv_update_comm env1 hZX S (env1 Y)]

/-! ### Snapshot Lists `packNumEnv` / `packSetEnv` for `SetCode` Parameters -/

def packNumEnv (vs : List Nat) (env0 : PA.Env) : List (Nat × Nat) :=
  vs.map (fun v => (v, env0 v))

def packSetEnv (Vs : List Nat) (env1 : CodeSetEnv) : List (Nat × SetCode) :=
  Vs.map (fun V => (V, env1 V))

theorem lookupNum_packNumEnv : {vs : List Nat} → {x : Nat} → (env0 : PA.Env) →
    x ∈ vs → lookupNum (packNumEnv vs env0) x = env0 x
  | [], _, _, h => nomatch h
  | v :: rest, x, env0, h => by
    simp only [packNumEnv, List.map_cons, lookupNum]
    by_cases hx : x = v
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hx
      · exact lookupNum_packNumEnv env0 hm

theorem lookupSetOpt_packSetEnv : {Vs : List Nat} → {X : Nat} → (env1 : CodeSetEnv) →
    X ∈ Vs → lookupSetOpt (packSetEnv Vs env1) X = some (env1 X)
  | [], _, _, h => nomatch h
  | V :: rest, X, env1, h => by
    simp only [packSetEnv, List.map_cons, lookupSetOpt]
    by_cases hX : X = V
    · subst hX; simp
    · simp only [hX, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hX
      · exact lookupSetOpt_packSetEnv env1 hm

theorem evalArithBounded_eq_translateL2 :
    (p : L2.Form) → IsArith p → (pos : Bool) →
    {e0 e0' : PA.Env} → {σ : List (Nat × SetCode)} → {env1 : CodeSetEnv} →
    (∀ v ∈ p.freeNumVars, e0 v = e0' v) →
    (∀ Z ∈ p.freeSetVars, lookupSetOpt σ Z = some (env1 Z)) →
    evalArithBounded e0 σ pos p =
      (if pos then translateL2 e0' env1 p else (translateL2 e0' env1 p).neg)
  | .eq t u, _, pos, e0, e0', _, _, h0, _ => by
    have ht := term_eval_congr t (fun v hv => h0 v (List.mem_append_left _ hv))
    have hu := term_eval_congr u (fun v hv => h0 v (List.mem_append_right _ hv))
    cases pos <;> simp [evalArithBounded, translateL2, InfForm.neg, ht, hu]
  | .lt t u, _, pos, e0, e0', _, _, h0, _ => by
    have ht := term_eval_congr t (fun v hv => h0 v (List.mem_append_left _ hv))
    have hu := term_eval_congr u (fun v hv => h0 v (List.mem_append_right _ hv))
    cases pos <;> simp [evalArithBounded, translateL2, InfForm.neg, ht, hu]
  | .mem t Z, _, pos, e0, e0', σ, env1, h0, h1 => by
    have ht := term_eval_congr t h0
    have hZ := h1 Z (by simp [L2.Form.freeSetVars])
    cases pos <;> simp [evalArithBounded, evalSetAtom, hZ, translateL2, InfForm.neg, ht]
  | .neg p, hp, pos, e0, e0', σ, env1, h0, h1 => by
    rw [evalArithBounded, evalArithBounded_eq_translateL2 p hp (!pos) h0 h1]
    cases pos <;> simp [translateL2]
  | .imp p q, ⟨hp, hq⟩, pos, e0, e0', σ, env1, h0, h1 => by
    have ihp := fun b => evalArithBounded_eq_translateL2 p hp b (e0 := e0) (e0' := e0')
      (σ := σ) (env1 := env1)
      (fun v hv => h0 v (List.mem_append_left _ hv))
      (fun Z hZ => h1 Z (List.mem_append_left _ hZ))
    have ihq := fun b => evalArithBounded_eq_translateL2 q hq b (e0 := e0) (e0' := e0')
      (σ := σ) (env1 := env1)
      (fun v hv => h0 v (List.mem_append_right _ hv))
      (fun Z hZ => h1 Z (List.mem_append_right _ hZ))
    cases pos <;> simp [evalArithBounded, translateL2, InfForm.neg, ihp, ihq]
  | .all0 x p, hp, pos, e0, e0', σ, env1, h0, h1 => by
    have hstep : ∀ n, ∀ v ∈ p.freeNumVars, (e0.update x n) v = (e0'.update x n) v := by
      intro n v hv
      unfold PA.Env.update
      by_cases hvx : v = x
      · simp [hvx]
      · simp [hvx, h0 v (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvx⟩)]
    cases pos with
    | true =>
      change InfForm.all0 (fun n => .or (.guardN false n)
        (evalArithBounded (e0.update x n) σ true p)) =
        InfForm.all0 (fun n => .or (.guardN false n)
          (translateL2 (e0'.update x n) env1 p))
      congr 1; funext n; congr 1
      simpa using evalArithBounded_eq_translateL2 p hp true (hstep n) h1
    | false =>
      change InfForm.ex0 (fun n => .and (.guardN true n)
        (evalArithBounded (e0.update x n) σ false p)) =
        InfForm.ex0 (fun n => .and (.guardN true n)
          (translateL2 (e0'.update x n) env1 p).neg)
      congr 1; funext n; congr 1
      simpa using evalArithBounded_eq_translateL2 p hp false (hstep n) h1
  | .all1 _ _, h, _, _, _, _, _, _, _ => nomatch h

end BuchholzOrdinals.ProofTheory
