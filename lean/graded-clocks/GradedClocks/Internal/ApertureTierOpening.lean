import GradedClocks.Internal.ApertureTierStabilize

/-! Normalize the actual comprehension handler, at every finite grade.
The definition may retain older objects, including other inputs of
the quantified sort and their dependencies. -/
namespace Aperture.Tier.Source.Comprehension
open Z3Source
open Scan (instArr instAll)
open Alias (long)

def handler (s d b : Ty) := fn s (fn d (fn b N))
def body (t : SortTy) (a : Fm) :=
  handler (stT t.level 0) (gdT t.level 0) (ty (specFormula t a))
def stableAt (t : SortTy) (a : Fm) := universalT t (sty (ty a))
def evidenceAt (t : SortTy) (a : Fm) := universalT t (biT (ty a) (ty a))
def guardAt (t : SortTy) (a : Fm) := inst t.level 0 (ty a) (gdT t.level 0)

theorem atN (j : Nat) (a : Ty) : inst j 0 a N = N := by cases j <;> rfl

theorem atBinder {j k : Nat} (ne : j ≠ k) (a u : Ty) :
    inst j 0 a (allT k u) = allT k (inst j 0 (operand j k a) u) := by
  have s := Alias.drop j 0 (operand j k a) (stT k 0)
  have d := Alias.drop j 0 (operand j k a) (gdT k 0)
  rw [(natural k).st] at s
  rw [(natural k).gd] at d
  have z : Alias.gap j 0 k 0 = 0 := by simp [Alias.gap,ne]
  rw [z] at s d
  change inst j 0 a (.all k (fn (stT k 0) (fn (gdT k 0) u))) = _
  rw [instAll,show raised j 0 k = 0 by simp [raised,ne],instArr,instArr,s,d]
  rfl

theorem atUniversal (t : SortTy) (a u : Ty) :
    inst t.level 0 a (universalT t u) =
      universalT t (inst t.level 0 (argOperand t.level a t.level) u) := by
  cases t with
  | nat => rfl
  | set t => exact atBinder (Nat.succ_ne_self _) _ _

theorem atom (t : SortTy) :
    ty (.mem t (Tm.var0 t) (.setVar t 0)) = long t.level 0 := by
  cases t with
  | nat => rfl
  | set t => exact memberTy t 0 0

theorem st (t : SortTy) : stT t.level 0 = universalT t (sty (long t.level 0)) := by
  cases t <;> rfl

theorem atStable (t : SortTy) (a : Fm) : inst t.level 0 (ty a) (stT t.level 0) = stableAt t a := by
  rw [st,atUniversal,stableAt]
  simp only [sty,jt,fn,instArr,Alias.plug,atN]

theorem atEvidence (t : SortTy) (a : Fm) :
    inst t.level 0 (ty a) (ty (specFormula t a)) = evidenceAt t a := by
  change inst t.level 0 (ty a) (universalT t
    (biT (ty (.mem t (Tm.var0 t) (.setVar t 0))) (ty (a.lift (.set t) 0)))) = _
  rw [atom,liftTy,atUniversal,evidenceAt,← Alias.gapZero t.level]
  simp only [biT,andT,fn,instArr,Alias.plug,Alias.drop,atN]

theorem opening (t : SortTy) (a : Fm) :
    inst t.level 0 (ty a) (body t a) =
      handler (stableAt t a) (guardAt t a) (evidenceAt t a) := by
  simp only [body,handler,fn,instArr,atStable,atEvidence,guardAt,atN]

theorem atRealGuard (a : Fm) :
    guardAt .nat a = fn N (fn N (fn (jt N) (biT (ty a) (ty a)))) := rfl


def after (r s : Rename) : Rename := fun k i => r k (s k i)

theorem afterLift (r s : Rename) (j : Nat) :
    after (lift r j) (lift s j) = lift (after r s) j := by
  funext k i
  by_cases h : j = k
  · subst k; cases i <;> simp [after,lift,up]
  · simp [after,lift,h]

theorem afterUnder (r s : Rename) (j : Nat) :
    after (under r j) (under s j) = under (after r s) j := by
  cases j with
  | zero => rfl
  | succ k => exact afterLift _ _ _

theorem chain (r s : Rename) (u : Ty) : rename r (rename s u) = rename (after r s) u := by
  induction u generalizing r s with
  | ground | var => rfl
  | arr _ _ l q => rw [rename,rename,rename,l,q]
  | all _ _ l => rw [rename,rename,rename,l,afterLift]
  | app _ _ _ l => rw [rename,rename,rename,l,afterUnder]; rfl

def twice (j : Nat) (u : Ty) := operand (j+1) j (operand (j+1) j u)

theorem oldNames (j i : Nat) (hi : i ≤ 1) :
    after (after (Alias.replace j 0 i) (lift (bump j) j)) (lift (bump j) j) =
      Alias.gap j (1-i) := by
  funext k n
  by_cases h : j = k
  · subst k
    cases n with
    | zero =>
      rcases Nat.eq_zero_or_pos i with q | q
      · subst i; simp [after,Alias.replace,lift,up,Alias.gap]
      · have z : i = 1 := by omega
        subst i; simp [after,Alias.replace,lift,up,Alias.gap]
    | succ n =>
      simp only [after,lift,bump,ite_true,up,Alias.gap,Alias.replace,lower,true_and,Nat.zero_lt_succ,Nat.succ_sub_one,Nat.zero_ne_add_one]
      repeat' split
      all_goals first | contradiction | rfl | omega
  · simp [Alias.replace,Alias.gap,lift,after,bump,h]

theorem reopened (j i : Nat) (hi : i ≤ 1) (u : Ty) :
    inst (j+1) 0 (twice j u) (point j 0 i) = rename (Alias.gap j (1-i)) u := by
  rw [point,Alias.activation,twice,operand,operand,under,chain,chain,oldNames j i hi]

theorem atSetGuard (t : SortTy) (a : Fm) :
    guardAt (.set t) a = allT t.level (allT t.level
      (fn (eqT t.level 1 0) (biT (ty (act (Alias.gap t.level 0) a))
        (ty (act (Alias.gap t.level 1) a))))) := by
  let j := t.level
  have e := Alias.drop (j+1) 0 (twice j (ty a)) (eqT j 1 0)
  rw [(natural j).eq] at e
  have z (i : Nat) : Alias.gap (j+1) 0 j i = i := by simp [Alias.gap,-Nat.add_eq_left,show j+1 ≠ j by omega]
  rw [z,z] at e
  rw [guardAt,SortTy.level,gdNext,atBinder (Nat.succ_ne_self _),atBinder (Nat.succ_ne_self _),
    instArr,coded,coded]
  change allT j (allT j (fn (inst (j+1) 0 (twice j (ty a)) (eqT j 1 0))
    (inst (j+1) 0 (twice j (ty a)) (biT (point j 0 1) (point j 0 0))))) = _
  rw [e]
  simp only [biT,andT,fn,instArr,reopened j 1 (Nat.le_refl _),
    reopened j 0 (Nat.zero_le _),atN]
  rfl


open Pure.Oracle (E)
open Tame (Check)

structure Guard (c : Ctx) (t : SortTy) (a : Fm) where
  term : Frame c → E
  typed : ∀ Δ, Check (grade c) Δ.types (term Δ) (guardAt (.set t) a)
  sound : ∀ Δ g R (v : Assignment) ρ, Ready v g R Δ ρ →
    Comp g (Gd g R (t.level+1) (fun X => sem g R a (v.set t.level X))) (.run (term Δ) ρ)

end Aperture.Tier.Source.Comprehension
