import GradedClocks.Internal.AperturePositiveStable
import GradedClocks.Internal.AperturePositiveRec

/-! Stabilize the positive verification syntax by structural recursion
    on its result spine. A negative return requires no traversal of
    any of its hidden subgoals. This is about Positive.ty and Positive.sem,
    not validity or classical truth of an arbitrary source formula. -/
namespace Aperture.Bridge.Stable.Spine
open Pure.Oracle Descent
open Aperture.Pure (extend bump)
open Syntax (Proper)
open Arith (N nodes)
open Counter (Arr Comp)
open Positive (fn jt stT gdT realT PRel Real Reals X0 St Gd All Both J ty)
open Z3Source (NumTm Fm)

variable {g : Stream} {ρ : Pure.Oracle.Env} {Γ : List Proper}
  {n m : Nat} {v : Formula.Val} {R : PRel} {σ : Reals}

abbrev Loc := Nat → Nat
def off (v : Loc) (d : Nat) : Loc := fun i => v i+d
def live (n : Nat) : NumTm → Prop
  | .zero => True
  | .var i => i < n
  | .succ t => live n t
  | .add a b | .mul a b => live n a ∧ live n b

abbrev NatTy (Γ : List Proper) (v : Loc) (n : Nat) := ∀ i, i < n → Γ[v i]? = some N
abbrev NatEnv (ρ : Pure.Oracle.Env) (l : Loc) (v : Formula.Val) (n : Nat) :=
  ∀ i, i < n → ρ (l i) = .num (v i)

def duo : Arith.Slots 2 := cons 1 (cons 0 Fin.elim0)
def plus : PR 2 := Code.add (.proj 0) (.proj 1)
def eval2 (p : PR 2) (l r : E) : E :=
  .bind l (.bind r (Arith.emit p duo))

def number : NumTm → Loc → E
  | .zero, _ => .zero
  | .var i, v => .ret (v i)
  | .succ t, v => .bind (number t v) (.succ 0)
  | .add a b, v => eval2 plus (number a v) (number b (off v 1))
  | .mul a b, v => eval2 Positive.mul (number a v) (number b (off v 1))

def eval2Typed {l r : E} (p : PR 2) (hl : Check Γ l N) (hr : Check (N::Γ) r N) :
    Check Γ (eval2 p l r) N :=
  .bind hl (.bind hr (Arith.checked p _ duo (fun i =>
    Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i)))

def numberTyped : {Γ : List Proper} → (t : NumTm) → (L : Loc) → live n t → NatTy Γ L n → Check Γ (number t L) N
  | _, .zero, _, _, _ => .zero
  | _, .var i, _, ok, ht => .ret (ht i ok)
  | _, .succ t, L, ok, ht => .bind (numberTyped t L ok ht) (.succ rfl)
  | _, .add a b, L, ok, ht | _, .mul a b, L, ok, ht =>
    eval2Typed _ (numberTyped a L ok.1 ht)
      (numberTyped b (off L 1) ok.2 (fun i h => ht i h))

theorem eval2Sound {l r : E} {x y : Nat} (p : PR 2)
    (hl : Run g (.run l ρ) (.num x))
    (hr : Run g (.run r (extend (.num x) ρ)) (.num y)) :
    Run g (.run (eval2 p l r) ρ) (.num (test p x y)) :=
  .bind hl (.bind hr (Arith.run g p _ duo (cons x (cons y Fin.elim0))
    (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i)))

theorem numberRun (t : NumTm) (L : Loc) (ok : live n t) (hv : NatEnv ρ L v n) :
    Run g (.run (number t L) ρ) (.num (Formula.num v t)) := by
  induction t generalizing L ρ with
  | zero => exact .zero
  | var i =>
    rw [Formula.num,← hv i ok]
    exact .ret
  | succ t ih => exact .bind (ih L ok hv) (.succ (n := Formula.num v t) rfl)
  | add a b p q =>
    have eq (x y) : test plus x y = x+y := by rw [plus,test,Code.runAdd]; rfl
    rw [Formula.num,← eq]
    exact eval2Sound _ (p L ok.1 hv) (q (off L 1) ok.2 (fun i h => hv i h))
  | mul a b p q =>
    rw [Formula.num,← Positive.runMul]
    exact eval2Sound _ (p L ok.1 hv) (q (off L 1) ok.2 (fun i h => hv i h))

def price : NumTm → Nat
  | .zero | .var _ => 1
  | .succ t => price t + 2
  | .add a b => price a + price b + Arith.budget plus + 2
  | .mul a b => price a + price b + Arith.budget Positive.mul + 2

theorem numberCost (t : NumTm) (L) : nodes (number t L) = price t := by
  induction t generalizing L <;> simp_all only [number,price,eval2,nodes,Arith.count] <;> omega

/- A plan checks only the occurrences the stabilizer needs. In
   particular .neg and .ex terminate at a continuation type, and the
   premise of .imp is not traversed. No conclusion about admissibility
   of an unchecked subformula is part of this certificate. -/
inductive Plan : Nat → Nat → Fm → Type where
  | bot {n m : Nat} : Plan n m .bot
  | eq {n m : Nat} {x y} : Plan n m (.eqN x y)
  | mem {n m : Nat} {t i} : live n t → i < m → Plan n m (.memN t i)
  | neg {n m : Nat} {a} : Plan n m (.neg a)
  | pair {n m : Nat} {a b} : Plan n m (.and a b)
  | existsN {n m : Nat} {a} : Plan n m (.ex .nat a)
  | arrow {n m : Nat} {a b} : Plan n m b → Plan n m (.imp a b)
  | allN {n m : Nat} {a} : Plan (n+1) m a → Plan n m (.all .nat a)
  | allX {n m : Nat} {a} : Plan n (m+1) a → Plan n m (.all .real a)

abbrev RealTy (Γ : List Proper) (U : Loc) (m : Nat) :=
  ∀ i, i < m → Γ[U i]? = some (stT (.var i))
abbrev RealEnv (ρ : Pure.Oracle.Env) (U : Loc) (σ : Reals) (m : Nat) (g : Stream) (R : PRel) :=
  ∀ i, i < m → St g R (σ i) (ρ (U i))

def moreN (L : Loc) := Formula.push 0 (off L 2)
def moreX (U : Loc) := Formula.push 2 (off U 4)

def emit : {n m : Nat} → {a : Fm} → Plan n m a → Loc → Loc → E
  | _, _, _, .bot, _, _ => bottom
  | _, _, _, .eq, _, _ => Stable.join
  | _, _, _, .mem (t := t) (i := i) _ _, L, U => .bind (number t L) (.call (U i+1) 0)
  | _, _, _, .neg, _, _ | _, _, _, .pair, _, _ | _, _, _, .existsN, _, _ => step bottom
  | _, _, _, .arrow p, L, U => step (emit p (off L 2) (off U 2))
  | _, _, _, .allN p, L, U => step (emit p (moreN L) (off U 2))
  | _, _, _, .allX p, L, U => every (emit p (off L 4) (moreX U))

theorem pushNi {L} {a : Proper} (h : NatTy Γ L n) :
    NatTy (N::a::Γ) (moreN L) (n+1) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

theorem pushXn {L} {a b : Proper} (h : NatTy Γ L n) :
    NatTy (gdT X0::a::stT X0::b::Γ.map (bump false)) (off L 4) n := by
  intro i hi
  change (Γ.map (bump false))[L i]? = some N
  rw [List.getElem?_map,h i hi]
  rfl

theorem pushXr {U} {a b : Proper} (h : RealTy Γ U m) :
    RealTy (gdT X0::a::stT X0::b::Γ.map (bump false)) (moreX U) (m+1) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    change (Γ.map (bump false))[U i]? = some (stT (.var (i+1)))
    rw [List.getElem?_map,h i (Nat.lt_of_succ_lt_succ hi)]
    rfl

def typed : {Γ : List Proper} → {n m : Nat} → {a : Fm} →
    (p : Plan n m a) → (L U : Loc) → NatTy Γ L n → RealTy Γ U m →
    Check Γ (emit p L U) (sty (ty a))
  | _, _, _, _, .bot, _, _, _, _ => bottomTyped _
  | _, _, _, _, .eq, _, _, _, _ => Stable.joinTyped _ N
  | _, _, _, _, .mem (t := t) (i := i) ht hi, L, _, x, y =>
    .bind (numberTyped t L ht x) (realMemTyped (a := .var i) (y i hi) rfl)
  | _, _, _, _, .neg, _, _, _, _ | _, _, _, _, .pair, _, _, _, _
  | _, _, _, _, .existsN, _, _, _, _ => stepTyped (bottomTyped _)
  | _, _, _, _, .arrow p, L, U, x, y =>
    stepTyped (typed p (off L 2) (off U 2) (fun i hi => x i hi) (fun i hi => y i hi))
  | _, _, _, _, .allN p, L, U, x, y =>
    stepTyped (typed p (moreN L) (off U 2) (pushNi x) (fun i hi => y i hi))
  | _, _, _, _, .allX p, L, U, x, y =>
    everyTyped (typed p (off L 4) (moreX U) (pushXn x) (pushXr y))

theorem pushEnvN {L h i} (ok : NatEnv ρ L v n) :
    NatEnv (extend (.num i) (extend h ρ)) (moreN L) (Formula.push i v) (n+1) := by
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact ok j (Nat.lt_of_succ_lt_succ hj)

theorem pushEnvX {U h s t d X} (ok : RealEnv ρ U σ m g R) (hs : St g R X s) :
    RealEnv (extend d (extend t (extend s (extend h ρ))))
      (moreX U) (Formula.push X σ) (m+1) g R := by
  intro j hj
  cases j with
  | zero => exact hs
  | succ j => exact ok j (Nat.lt_of_succ_lt_succ hj)

theorem sound {a : Fm} (p : Plan n m a) (L U : Loc)
    (x : NatEnv ρ L v n) (y : RealEnv ρ U σ m g R) :
    Comp g (Stab g R (Positive.sem g R v σ a)) (.run (emit p L U) ρ) := by
  induction p generalizing L U ρ v σ with
  | bot => exact bottomSound _ _ _
  | eq => exact atomSound _ _ _ _ _
  | neg | pair | existsN => exact negativeSound _ _ _ _
  | @mem n m t i ht hi =>
    obtain ⟨k,hk,ok⟩ := y i hi (Formula.num v t)
    exact ⟨k,.bind (numberRun t L ht x) (.call hk),ok⟩
  | arrow p ih =>
    apply arrowSound
    intro _ _ _ _
    exact ih (off L 2) (off U 2) (fun i hi => x i hi) (fun i hi => y i hi)
  | allN p ih =>
    apply allSound
    intro _ _ _
    exact ih (moreN L) (off U 2) (pushEnvN x) (fun i hi => y i hi)
  | allX p ih =>
    apply everySound
    intro _ _ _ _ _ _ hs _ _
    exact ih (off L 4) (moreX U) (fun i hi => x i hi) (pushEnvX y hs)

def charge : {n m : Nat} → {a : Fm} → Plan n m a → Nat
  | _, _, _, .bot => 5
  | _, _, _, .eq => 6
  | _, _, _, .mem (t := t) _ _ => price t + 2
  | _, _, _, .neg | _, _, _, .pair | _, _, _, .existsN => 17
  | _, _, _, .arrow p | _, _, _, .allN p => charge p + 12
  | _, _, _, .allX p => charge p + 26

theorem cost {a : Fm} (p : Plan n m a) (L U : Loc) :
    nodes (emit p L U) = charge p := by
  induction p generalizing L U <;>
    simp_all only [emit,charge,Stable.join,bottom,step,every,familyStep,applyBody,
      freshGet,nodes,numberCost] <;> omega

/- Exact instantiation at the graph syntax, before evaluation. -/
def pack : (d : Nat) → {a : Fm} → Plan n m a → Plan n m (Formula.exVec d a)
  | 0, _, h => h
  | d+1, _, _ => pack d .existsN

theorem packPrice (d) {a : Fm} (p : Plan n m a) (h : charge p = 17) :
    charge (pack d p) = 17 := by
  induction d generalizing a with
  | zero => exact h
  | succ d ih => exact ih .existsN rfl

def key (x y : NumTm) := NumTm.add (.mul (.add x y) (.add x y)) x

def represented {k : Nat} (p : PR k) (xs : Formula.Terms k) (y : NumTm)
    (hx : ∀ i, live n (xs i)) (hy : live n y) : Plan n m (Formula.represent p xs y) := by
  cases p with
  | zero | succ | proj => exact .eq
  | @comp _ d _ _ => exact pack d .pair
  | recN =>
    exact .allX (.arrow (.mem (t := key (xs 0) y)
      ⟨⟨⟨hx 0,hy⟩,⟨hx 0,hy⟩⟩,hx 0⟩ (Nat.succ_pos m)))

def edge (p : PR 2) : Plan 2 0 (Formula.formula p) :=
  represented p _ _ (by
    intro i; exact Fin.cases (show 0 < 2 by decide) (fun j =>
      Fin.cases (show 1 < 2 by decide) (fun k => Fin.elim0 k) j) i) trivial

def proofTarget (p : PR 2) : Plan 0 0 (WO (Formula.formula p)) :=
  .allX (.arrow .existsN)

def reserved (n : Nat) := n

def edgeTyped (p : PR 2) {L} (ht : NatTy Γ L 2) :
    Check Γ (emit (edge p) L reserved) (sty (ty (Formula.formula p))) :=
  typed _ _ _ ht (fun i h => False.elim (Nat.not_lt_zero i h))

theorem edgeSound (p : PR 2) (g R σ) {L} (hv : NatEnv ρ L v 2) :
    Comp g (Stab g R (Positive.sem g R v σ (Formula.formula p)))
      (.run (emit (edge p) L reserved) ρ) :=
  sound _ _ _ hv (fun i h => False.elim (Nat.not_lt_zero i h))

def targetTyped (p : PR 2) (Γ) :
    Check Γ (every (step (step bottom))) (sty (ty (WO (Formula.formula p)))) :=
  typed (proofTarget p) reserved reserved
    (fun i h => False.elim (Nat.not_lt_zero i h))
    (fun i h => False.elim (Nat.not_lt_zero i h))

theorem targetSound (p : PR 2) (g R v σ ρ) :
    Comp g (Stab g R (Positive.sem g R v σ (WO (Formula.formula p))))
      (.run (every (step (step bottom))) ρ) :=
  sound (proofTarget p) reserved reserved (fun i h => False.elim (Nat.not_lt_zero i h))
    (fun i h => False.elim (Nat.not_lt_zero i h))

theorem targetCost : nodes (every (step (step bottom))) = 55 := by
  exact cost (proofTarget .zero) reserved reserved

def rootCharge : PR 2 → Nat
  | .comp _ _ => 17
  | .recN _ _ => 115
  | _ => 6

theorem exactEdge (p : PR 2) (L) :
    nodes (emit (edge p) L reserved) = rootCharge p := by
  rw [cost]
  cases p with
  | zero | proj => rfl
  | @comp _ d _ _ => exact packPrice d .pair rfl
  | recN => rfl

theorem capEdge (p : PR 2) (L) : nodes (emit (edge p) L reserved) ≤ 115 := by
  rw [exactEdge]
  cases p <;> simp only [rootCharge] <;> decide

end Aperture.Bridge.Stable.Spine
