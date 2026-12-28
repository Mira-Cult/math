import GradedClocks.Internal.ApertureTierCoat

/-! Long variables at every finite unary grade. Freely substituting
a set variable is just capture-avoiding renaming. A positive
argument contributes its implicit binder even on a variable-only path. -/
namespace Aperture.Tier.Alias
open Scan

def long : Nat → Nat → Ty
  | 0, i => .var i
  | j+1, i => .app j i (long j 0)

def replace (j c i : Nat) : Rename :=
  fun k b => if j = k then if c = b then i else lower c b else b

theorem applyInst {j c k f : Nat} {a u : Ty} : inst j c a (.app k f u) =
    (let t := inst j (localCut j c k) (argOperand j a k) u
     if j = k+1 ∧ c = f then plugAt j a t
     else .app k (if j = k+1 then lower c f else f) t) := by
  cases j with
  | zero => rfl
  | succ j =>
    by_cases h : j+1 = k+1
    · by_cases p : c = f <;> simp only [inst,splice,plugAt,h,p,ite_true,ite_false,true_and]
    · simp only [inst,splice,h,ite_false,false_and]

theorem renamed (r : Rename) (j i : Nat) :
    rename (under r j) (long j i) = long j (r j i) := by
  induction j generalizing r i with
  | zero => rfl
  | succ j ih =>
    rw [long,rename,ih]
    simp [under,lift,up,long,-Nat.left_eq_add,show j ≠ j+1 by omega]

theorem displaced (j k i : Nat) : operand j k (long j i) = long j (raised j i k) := by
  rw [operand,renamed,raised,bump]
  by_cases h : j = k
  · subst j; simp
  · simp [h,Ne.symm h]

theorem displacedArg (j k i : Nat) :
    argOperand j (long j i) k = long j (localCut j i k) := by
  cases k with
  | zero => rfl
  | succ k => exact displaced _ _ _

theorem pushed (j c i k : Nat) :
    lift (replace j c i) k = replace j (raised j c k) (raised j i k) := by
  funext b n
  by_cases e : k = b
  · subst b
    by_cases h : j = k
    · subst j
      cases n with
      | zero => simp [lift,replace,raised,up,lower]
      | succ n =>
        simp [lift,replace,raised,up,lower]
        split
        · rfl
        · split <;> omega
    · cases n <;> simp [lift,replace,up,h]
  · by_cases h : j = b
    · subst j; simp [lift,replace,raised,e,Ne.symm e]
    · simp [lift,replace,e,h]

theorem below (j c i k : Nat) :
    under (replace j c i) k = replace j (localCut j c k) (localCut j i k) := by
  cases k with
  | zero => rfl
  | succ k => exact pushed _ _ _ _

def Cancels (r s : Rename) := ∀ k n, r k (s k n) = n
variable {r s : Rename}

theorem Cancels.lifted (p : Cancels r s) (j : Nat) : Cancels (lift r j) (lift s j) := by
  intro k n
  by_cases e : j = k
  · subst j; cases n <;> simp [lift,up,p k]
  · simp [lift,e,p k]

theorem Cancels.mapped (p : Cancels r s) (a : Ty) :
    rename r (rename s a) = a := by
  induction a generalizing r s with
  | ground => rfl
  | var i => simp [rename,p 0]
  | arr _ _ l h => rw [rename,rename,l p,h p]
  | all j _ t => rw [rename,rename,t (p.lifted j)]
  | app k f _ t =>
    rw [rename,rename,p]
    cases k with
    | zero => rw [under,under,t p]
    | succ k => rw [under,under,t (p.lifted k)]

theorem cancels (j : Nat) :
    Cancels (replace j 0 0) (lift (bump j) j) := by
  intro k n
  by_cases e : j = k
  · subst j; cases n <;> simp only [replace,lift,bump,up,lower,ite_true,Nat.zero_ne_add_one,ite_false,Nat.zero_lt_succ,Nat.succ_sub_one]
  · simp [replace,lift,bump,e]

theorem height (j i : Nat) : ht (long j i) = 5*j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [long,ht,ih,Nat.mul_succ]

theorem untouched (j c k i : Nat) (a : Ty) (l : k < j) :
    inst j c a (long k i) = long k i := by
  induction k generalizing a c i with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ k h =>
    rw [long,applyInst]
    simp [show j ≠ k+1 by omega,h _ _ _ (by omega)]

end Aperture.Tier.Alias

namespace Aperture.Tier.Alias
open Scan

def Resolves (j : Nat) := ∀ c i u, inst j c (long j i) u = rename (replace j c i) u

theorem answer (j : Nat) (lo : ∀ k, j = k+1 → Resolves k) (x : Ty) (i : Nat) :
    inst j 0 x (long (j+1) i) = .app j i x := by
  rw [long,applyInst]
  simp only [show j ≠ j+1 by omega,false_and,ite_false]
  congr 1
  cases j with
  | zero => rfl
  | succ k =>
    have head : localCut (k+1) 0 (k+1) = 0 := by simp only [localCut,raised,ite_eq_right (Nat.succ_ne_self _)]
    rw [head,long,applyInst]
    simp only [true_and,ite_true,plugAt]
    rw [untouched (a := _) (l := Nat.lt_succ_self k)]
    rw [lo k rfl 0 0]
    exact (cancels k).mapped x

theorem step (j : Nat) (lo : ∀ k, k < j → Resolves k) : Resolves j := by
  intro c i u
  induction u generalizing c i with
  | ground => cases j <;> rfl
  | var b =>
    cases j with
    | zero =>
      simp [inst,splice,rename,long,replace]
      split <;> rfl
    | succ k => simp [inst,splice,rename,replace]
  | arr _ _ l r => rw [instArr,rename,l,r]
  | all k _ h => rw [instAll,rename,displaced,h,pushed]
  | app k f u h =>
    rw [applyInst,rename]
    simp only [displacedArg,h,below]
    by_cases e : j = k+1
    · subst j
      by_cases d : c = f
      · subst c
        simp only [replace,true_and,ite_true,plugAt]
        exact answer k (fun b q => lo b (by omega)) _ _
      · simp [replace,d]
    · simp [replace,e]

theorem resolved (j : Nat) : Resolves j := Nat.strongRecOn j step

end Aperture.Tier.Alias

namespace Aperture.Tier.Alias
open Scan
variable {j c k i H : Nat} {x : Ty}

theorem inPlace (j c i : Nat) (u : Ty) : ht (inst j c (long j i) u) = ht u := by
  rw [resolved j c i,ht_rename]

theorem plug (j : Nat) (x : Ty) : inst j 0 (argOperand j x j) (long j 0) = x := by
  have h := answer j (fun k _ => resolved k) x 1
  have z : localCut j 0 j = 0 := by cases j <;> simp only [localCut,raised,ite_eq_right (Nat.succ_ne_self _)]
  rw [long,applyInst,z] at h
  simpa only [show j ≠ j+1 by omega,false_and,ite_false,Ty.app.injEq,true_and] using h

theorem short (e : k < j) (c i : Nat) (a : Ty) (ha : ht a ≤ H) (hk : 5*k ≤ H) :
    Req H j c a (long k i) := by
  induction k generalizing c i a with
  | zero =>
    have b : cost j c a (long 0 i) ≤ H := by rw [cost,height,untouched _ _ _ _ _ e,height]; omega
    cases j <;> exact b
  | succ k ih =>
    have b : cost j c a (long (k+1) i) ≤ H := by rw [cost,height,untouched _ _ _ _ _ e,height]; omega
    rw [Req,long,scanApp]
    apply Nat.max_le.mpr
    refine ⟨b,Nat.max_le.mpr ⟨ih (by omega) _ _ _ (by simpa using ha) (by omega),?_⟩⟩
    simp [show j ≠ k+1 by omega]

def Paid (j : Nat) : Prop := ∀ {H c i} {u : Ty},
  5*j ≤ H → ht u ≤ H → Req H j c (long j i) u

theorem shifted (lo : ∀ k, k < j → Paid k) (hx : ht x ≤ H) (hj : 5*j ≤ H) :
    Req H j 0 (argOperand j x j) (long j 0) := by
  have b : cost j 0 (argOperand j x j) (long j 0) ≤ H := by
    rw [cost,plug,height,ht_argOperand]; omega
  cases j with
  | zero => exact b
  | succ k =>
    rw [Req,long,scanApp]
    refine Nat.max_le.mpr ⟨b,Nat.max_le.mpr ⟨?_,?_⟩⟩
    · apply short (Nat.lt_succ_self k)
      · simpa using hx
      · omega
    · simp only [true_and,ite_true,lowerScan,untouched _ _ _ _ _ (Nat.lt_succ_self k)]
      exact lo k (Nat.lt_succ_self k) (by omega) (by simpa using hx)

theorem body (lo : ∀ k, k < j → Paid k) (hx : ht x + 5 ≤ H) (hj : 5*(j+1) ≤ H) :
    Req H j 0 x (long (j+1) i) := by
  have b : cost j 0 x (long (j+1) i) ≤ H := by
    rw [cost,answer j (fun k _ => resolved k),height,ht]; omega
  have z : localCut j 0 j = 0 := by cases j <;> simp only [localCut,raised,ite_eq_right (Nat.succ_ne_self _)]
  rw [Req,long,scanApp]
  dsimp only
  rw [z]
  refine Nat.max_le.mpr ⟨b,Nat.max_le.mpr ⟨shifted lo (by omega) (by omega),?_⟩⟩
  simp only [show j ≠ j+1 by omega,false_and,ite_false,Nat.zero_le]

theorem costed (hi : 5*j ≤ H) {u : Ty} (hu : ht u ≤ H) : cost j c (long j i) u ≤ H := by
  rw [cost,height,inPlace]; omega

theorem payOne (j : Nat) (lo : ∀ k, k < j → Paid k) : Paid j := by
  intro H c i u hj hu
  induction u generalizing c i with
  | ground | var =>
    have b := costed (c := c) (i := i) hj hu
    cases j <;> exact b
  | arr u v p q =>
    rw [Req,scanArr]
    refine Nat.max_le.mpr ⟨costed hj hu,Nat.max_le.mpr ⟨p (by rw [ht] at hu; omega),
      q (by rw [ht] at hu; omega)⟩⟩
  | all k u ih =>
    rw [Req,scanAll,displaced]
    exact Nat.max_le.mpr ⟨costed hj hu,ih (by rw [ht] at hu; omega)⟩
  | app k f u ih =>
    rw [Req,scanApp]
    simp only [displacedArg]
    refine Nat.max_le.mpr ⟨costed hj hu,Nat.max_le.mpr ⟨ih (by rw [ht] at hu; omega),?_⟩⟩
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      rw [lowerScan]
      apply body (fun b h => lo b (by omega)) _ hj
      rw [inPlace]
      exact hu
    · exact Nat.zero_le _

theorem paid (j : Nat) : Paid j := Nat.strongRecOn (motive := Paid) j payOne

theorem exactScan (j c i : Nat) (u : Ty) :
    scan j c (long j i) u = max (5*j) (ht u) := by
  apply Nat.le_antisymm (paid j (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have b := Req.bounds (j := j) (c := c) (a := long j i) (u := u) (Nat.le_refl _)
  rw [height] at b
  exact Nat.max_le.mpr ⟨b.1,b.2.1⟩

end Aperture.Tier.Alias

namespace Aperture.Tier.Alias

/-- In a strict interpretation the actual, older variable is returned,
including at positive grades.  No strictness is assumed by the raw game. -/
theorem interpreted {A : Type} {B : Alg A} (S : Strict B) (Γ : Dict A) (j i : Nat) :
    arg (sem B (long j i)) Γ j = Γ j i := by
  induction j generalizing Γ i with
  | zero => rfl
  | succ j ih =>
    funext x
    change sem B (long (j+1) i) (push Γ j x) = Γ (j+1) i x
    rw [long,sem,S,ih,push0,pushN _ _ (Nat.ne_of_lt (Nat.lt_succ_self j))]

theorem meaning {A : Type} {B : Alg A} (S : Strict B) (Γ : Dict A) (j i : Nat) (u : Ty) :
    sem B (rename (replace j 0 i) u) Γ = sem B u (push Γ j (Γ j i)) := by
  rw [← resolved j 0 i,semInst S,interpreted S]

end Aperture.Tier.Alias
