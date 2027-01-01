import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelRows
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
local notation "M" => s.Carrier eq hEq
noncomputable section
open Classical

def envPrefix {n : Nat} (xs : Fin n→M) (ρ : Nat→M) (i : Nat) : M :=
  if h:i<n then xs ⟨i,h⟩ else ρ (i-n)

theorem envPrefixArg {n : Nat} (xs : Fin n→M) (ρ : Nat→M) (i : Fin n) :
    s.envPrefix eq hEq xs ρ i.val=xs i := by simp [envPrefix,i.isLt]
theorem envPrefixParam {n : Nat} (xs : Fin n→M) (ρ : Nat→M) (k : Nat) :
    s.envPrefix eq hEq xs ρ (n+k)=ρ k := by
  unfold envPrefix
  split
  · omega
  · simp

structure Definable {n : Nat} (P : (Fin n→M)→Prop) where
  formula : Formula
  params : Nat→M
  exact : ∀ xs,s.Eval eq hEq formula (s.envPrefix eq hEq xs params)↔P xs

namespace Definable
variable {s eq hEq} {n m : Nat} {P Q : (Fin n→s.Carrier eq hEq)→Prop}

def congr (d : s.Definable eq hEq P) (h : ∀ xs,P xs↔Q xs) :
    s.Definable eq hEq Q :=
  ⟨d.formula,d.params,fun xs=>(d.exact xs).trans (h xs)⟩

def neg (d : s.Definable eq hEq P) : s.Definable eq hEq (fun xs=>¬P xs) :=
  ⟨d.formula.neg,d.params,fun xs=>(s.evalNeg eq hEq _ _).trans (not_congr (d.exact xs))⟩

def reindex (d : s.Definable eq hEq P) (f : Fin n→Fin m) :
    s.Definable eq hEq (fun xs=>P (xs ∘ f)) := by
  let r : Nat→Nat := fun j=>if h:j<n then (f ⟨j,h⟩).val else m+(j-n)
  refine ⟨d.formula.rename r,d.params,?_⟩
  intro xs
  rw [s.evalRename]
  have e : s.envPrefix eq hEq xs d.params ∘ r =
      s.envPrefix eq hEq (xs ∘ f) d.params := by
    funext j
    by_cases h:j<n
    · change s.envPrefix eq hEq xs d.params (r j) = _
      unfold r
      simp only [h, ↓reduceDIte]
      rw [envPrefixArg]
      exact (envPrefixArg s eq hEq (xs ∘ f) d.params ⟨j,h⟩).symm
    · have e : j=n+(j-n) := by omega
      conv_rhs => rw [e]
      rw [envPrefixParam]
      change s.envPrefix eq hEq xs d.params (r j)=_
      unfold r
      simp only [h, ↓reduceDIte]
      rw [envPrefixParam]
  rw [e]
  exact d.exact _

def leftRename (n : Nat) (i : Nat) : Nat := if i<n then i else n+2*(i-n)
def rightRename (n : Nat) (i : Nat) : Nat := if i<n then i else n+2*(i-n)+1

def mergeParams {X : Type} (a b : Nat→X) (i : Nat) : X :=
  if i%2=0 then a (i/2) else b (i/2)

theorem mergeLeft (xs : Fin n→s.Carrier eq hEq) (a b : Nat→s.Carrier eq hEq) :
    s.envPrefix eq hEq xs (mergeParams a b) ∘ leftRename n = s.envPrefix eq hEq xs a := by
  funext i
  by_cases h:i<n
  · simp [leftRename,h,envPrefix]
  · change s.envPrefix eq hEq xs (mergeParams a b) (leftRename n i)=_
    unfold leftRename
    simp only [h,↓reduceIte]
    have e : i=n+(i-n) := by omega
    conv_rhs => rw [e]
    rw [envPrefixParam,envPrefixParam]
    simp [mergeParams]
theorem mergeRight (xs : Fin n→s.Carrier eq hEq) (a b : Nat→s.Carrier eq hEq) :
    s.envPrefix eq hEq xs (mergeParams a b) ∘ rightRename n = s.envPrefix eq hEq xs b := by
  funext i
  by_cases h:i<n
  · simp [rightRename,h,envPrefix]
  · change s.envPrefix eq hEq xs (mergeParams a b) (rightRename n i)=_
    unfold rightRename
    simp only [h,↓reduceIte]
    have e : i=n+(i-n) := by omega
    conv_rhs => rw [e]
    rw [envPrefixParam]
    rw [Nat.add_assoc,envPrefixParam]
    simp [mergeParams]
    congr 1; omega

def conj (d : s.Definable eq hEq P) (e : s.Definable eq hEq Q) :
    s.Definable eq hEq (fun xs=>P xs∧Q xs) := by
  refine ⟨.conj (d.formula.rename (leftRename n)) (e.formula.rename (rightRename n)),
    mergeParams d.params e.params,?_⟩
  intro xs
  rw [s.evalConj,s.evalRename,s.evalRename,mergeLeft,mergeRight,d.exact,e.exact]

def disj (d : s.Definable eq hEq P) (e : s.Definable eq hEq Q) :
    s.Definable eq hEq (fun xs=>P xs∨Q xs) := by
  refine ⟨.disj (d.formula.rename (leftRename n)) (e.formula.rename (rightRename n)),
    mergeParams d.params e.params,?_⟩
  intro xs
  rw [s.evalDisj,s.evalRename,s.evalRename,mergeLeft,mergeRight,d.exact,e.exact]

theorem bindPrefix (xs : Fin n→s.Carrier eq hEq) (x : s.Carrier eq hEq)
    (ρ : Nat→s.Carrier eq hEq) :
    bindEnv x (s.envPrefix eq hEq xs ρ) =
      s.envPrefix eq hEq (Fin.cases x xs) ρ := by
  funext i
  cases i with
  | zero=>rfl
  | succ k=>
    change s.envPrefix eq hEq xs ρ k=_
    by_cases h:k<n
    · have h' : k+1<n+1 := by omega
      have a := envPrefixArg s eq hEq xs ρ ⟨k,h⟩
      have b := envPrefixArg s eq hEq (Fin.cases x xs) ρ ⟨k+1,h'⟩
      exact a.trans b.symm
    · have e : k=n+(k-n) := by omega
      conv_lhs => rw [e]
      have e' : k+1=(n+1)+(k-n) := by omega
      conv_rhs => rw [e']
      rw [envPrefixParam,envPrefixParam]

def ex {P : (Fin (n+1)→s.Carrier eq hEq)→Prop} (d : s.Definable eq hEq P) :
    s.Definable eq hEq (fun xs=>∃ x,P (Fin.cases x xs)) := by
  refine ⟨.ex d.formula,d.params,?_⟩
  intro xs
  rw [s.evalEx]
  apply exists_congr
  intro x
  rw [bindPrefix]
  exact d.exact _

def all {P : (Fin (n+1)→s.Carrier eq hEq)→Prop} (d : s.Definable eq hEq P) :
    s.Definable eq hEq (fun xs=>∀ x,P (Fin.cases x xs)) := by
  refine ⟨.all d.formula,d.params,?_⟩
  intro xs
  rw [s.evalAll]
  apply forall_congr'
  intro x
  rw [bindPrefix]
  exact d.exact _

end Definable
#print axioms Definable.reindex
#print axioms Definable.conj
#print axioms Definable.ex
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
