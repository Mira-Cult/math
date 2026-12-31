import ParameterFreeReaders.BuchholzIDCandidateFormula
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

/-- Apply a numerical substitution underneath the principal slot of a
unary predicate. This is the exact capture-avoiding operation used
when candidate witnesses are specialized at new numeric parameters. -/
def paramSubst (C : Formula) (σ : Nat→NTerm) : Formula := C.subst (subLift σ)

def liftN : Nat → (Nat→NTerm) → Nat→NTerm
  | 0, σ=>σ
  | k+1, σ=>subLift (liftN k σ)

theorem liftN_env (k i : Nat) (σ : Nat→NTerm) :
    (env k i).subst (liftN k σ)=(σ i).rename (fun j=>k+j) := by
  induction k with
  | zero =>
    change σ (0+i)=(σ i).rename (fun j=>0+j)
    simp only [Nat.zero_add]
    exact (NTerm.rename_id (σ i)).symm
  | succ k ih =>
    simp only [env,NTerm.subst,liftN]
    rw [show k+1+i=(k+i)+1 by omega]
    change ((liftN k σ (k+i)).rename Nat.succ)=_
    have h : liftN k σ (k+i)=(σ i).rename (fun j=>k+j) := ih
    rw [h,NTerm.rename_comp]
    congr 1
    funext n; simp; omega

theorem retOK_subst (s : RuntimeSymbols) (v k : NTerm) (f : Nat→NTerm) :
    (retOK s v k).subst f=retOK s (v.subst f) (k.subst f) := by
  simp only [retOK,Formula.subst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem callOK_subst (s : RuntimeSymbols) (v a k : NTerm) (f : Nat→NTerm) :
    (callOK s v a k).subst f=callOK s (v.subst f) (a.subst f) (k.subst f) := by
  simp only [callOK,Formula.subst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem evalOK_subst (s : RuntimeSymbols) (t e k : NTerm) (f : Nat→NTerm) :
    (evalOK s t e k).subst f=evalOK s (t.subst f) (e.subst f) (k.subst f) := by
  simp only [evalOK,Formula.subst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem openOK_subst (s : RuntimeSymbols) (v k : NTerm) (f : Nat→NTerm) :
    (openOK s v k).subst f=openOK s (v.subst f) (k.subst f) := by
  simp only [openOK,Formula.subst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

/-- Replacing ambient numerical parameters before or after embedding
an argument has exactly the same formula. -/
theorem inst_param (C : Formula) (t : NTerm) (ρ σ : Nat→NTerm) :
    inst (paramSubst C σ) t ρ=inst C t (fun i=>(σ i).subst ρ) := by
  unfold inst paramSubst
  rw [Formula.subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    simp only [subLift,NTerm.rename_subst]
    rfl

theorem good_param (s : RuntimeSymbols) (C : Formula) (σ : Nat→NTerm) :
    paramSubst (good s C) σ=good s (paramSubst C σ) := by
  simp only [paramSubst,good,Formula.subst,Formula.neg_subst,inst_subst,retOK_subst]
  rw [show (inst (C.subst (subLift σ)) (.var 0) (env 2)) = inst C (.var 0) (fun i=>(σ i).subst (env 2)) from inst_param C (.var 0) (env 2) σ]
  congr 4
  funext i
  change (env 2 i).subst (liftN 2 σ)=(σ i).subst (env 2)
  rw [liftN_env]
  cases σ i <;> rfl

#print axioms inst_param
#print axioms good_param
end ParameterFreeReaders.Buchholz.ID.Candidates
