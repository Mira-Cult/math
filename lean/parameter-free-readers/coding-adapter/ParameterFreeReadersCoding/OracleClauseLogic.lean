import ParameterFreeReadersCoding.OracleClauseReadback
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (liftN liftN_env)
open Candidates.ND (Derives hyp imp impIntro impElim allIntro allElim weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def closeN : Nat→Formula→Formula
  | 0,F=>F
  | n+1,F=>.all (closeN n F)

def slotSub (n : Nat) (σ : Nat→NTerm) (i : Nat) : NTerm :=
  if i<n then σ i else .var (i-n)

theorem liftNComm (n : Nat) (σ : Nat→NTerm) : liftN n (subLift σ)=liftN (n+1) σ := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [liftN,ih]

theorem closeNSubst (n : Nat) (F : Formula) (σ : Nat→NTerm) :
    (closeN n F).subst σ=closeN n (F.subst (liftN n σ)) := by
  induction n generalizing σ with
  | zero=>rfl
  | succ n ih=>simp only [closeN,Formula.subst,ih,liftNComm]

theorem liftNBelow (m i : Nat) (σ : Nat→NTerm) (hi : i<m) : liftN m σ i=.var i := by
  induction m generalizing i with
  | zero=>omega
  | succ m ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      change (liftN m σ i).rename Nat.succ=_
      rw [ih _ (by omega)]; rfl

theorem slotSubShift (m : Nat) (σ : Nat→NTerm) (t : NTerm) :
    (t.rename (fun i=>m+i)).subst (slotSub m σ)=t := by
  rw [NTerm.rename_subst]
  have e : (fun i=>slotSub m σ (m+i))=NTerm.var := by
    funext i
    simp only [slotSub]
    have h : ¬m+i<m := by omega
    rw [ite_eq_right_iff.mpr (fun h' => False.elim (h h'))]
    congr 1
    omega
  change t.subst (fun i=>slotSub m σ (m+i))=t
  rw [e,NTerm.subst_var]

theorem slotSubStep (m : Nat) (σ : Nat→NTerm) :
    (fun i=>(liftN m (argSub (σ m)) i).subst (slotSub m σ))=slotSub (m+1) σ := by
  funext i
  by_cases hi:i<m
  · rw [liftNBelow _ _ _ hi]
    simp [slotSub,hi,show i<m+1 by omega,NTerm.subst]
  · have h : i=m+(i-m) := by omega
    have h' := liftN_env m (i-m) (argSub (σ m))
    change (NTerm.var (m+(i-m))).subst (liftN m (argSub (σ m)))=_ at h'
    change liftN m (argSub (σ m)) (m+(i-m))=_ at h'
    rw [←h] at h'
    rw [h']
    rw [slotSubShift]
    by_cases he : i=m
    · subst i; simp [slotSub,argSub]
    · have hj : m<i := by omega
      have hs : i-m=(i-m-1)+1 := by omega
      rw [hs]
      simp only [argSub]
      unfold slotSub
      rw [ite_eq_right_iff.mpr (fun h=>False.elim (by omega))]
      congr 1

/-- Eliminate an arbitrary finite universal prefix at exactly the
given numerical assignments, preserving all remaining parameters. -/
def closeNElim (n : Nat) (F : Formula) (σ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (closeN n F)) :
    Derives B truth Γ (F.subst (slotSub n σ)) := by
  induction n generalizing F with
  | zero=>
    have e : slotSub 0 σ=NTerm.var := by
      funext i; simp [slotSub]
    rw [e,Formula.subst_var]
    exact d
  | succ m ih=>
    have d' := allElim (σ m) d
    change Derives B truth Γ ((closeN m F).at (σ m)) at d'
    rw [Formula.at,closeNSubst] at d'
    have h := ih (F.subst (liftN m (argSub (σ m)))) d'
    rw [Formula.subst_comp,slotSubStep] at h
    exact h

def closeContext : Nat→Sequent→Sequent
  | 0,Γ=>Γ
  | n+1,Γ=>closeContext n (Γ.map (Formula.rename Nat.succ))

def closeNIntro (n : Nat) (F : Formula) (Γ : Sequent)
    (d : Derives B truth (closeContext n Γ) F) :
    Derives B truth Γ (closeN n F) := by
  induction n generalizing Γ with
  | zero=>exact d
  | succ m ih=>exact allIntro (ih _ d)

theorem closeContextEq (n : Nat) (Γ : Sequent) :
    closeContext n Γ=Γ.map (Formula.rename (fun i=>n+i)) := by
  induction n generalizing Γ with
  | zero=>
    simp only [closeContext,Nat.zero_add]
    have h : (fun i : Nat=>i)=id:=rfl
    rw [h]
    have e : Formula.rename id=id := by funext x; exact Formula.rename_id x
    rw [e,List.map_id]
  | succ n ih=>
    simp only [closeContext,ih,List.map_map,Function.comp_def,Formula.rename_comp]
    apply List.map_congr_left
    intro f hf
    congr 1
    funext i
    change n+(i+1)=n+1+i
    omega

def impChain : Sequent→Formula→Formula
  | [],F=>F
  | p::ps,F=>imp p (impChain ps F)

theorem impChainSubst (ps : Sequent) (F : Formula) (σ : Nat→NTerm) :
    (impChain ps F).subst σ=impChain (ps.map (Formula.subst σ)) (F.subst σ) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [impChain,imp,Formula.subst,Formula.neg_subst,List.map_cons,ih]

noncomputable def impChainElim (ps : Sequent) (F : Formula) (Γ : Sequent)
    (d : Derives B truth Γ (impChain ps F)) (h : ∀ p∈ps,Derives B truth Γ p) :
    Derives B truth Γ F := by
  induction ps with
  | nil=>exact d
  | cons p ps ih=>exact ih (impElim d (h _ List.mem_cons_self)) (fun q hq=>h _ (List.mem_cons_of_mem _ hq))

noncomputable def impChainIntro (ps : Sequent) (F : Formula) (Γ : Sequent)
    (d : Derives B truth (ps++Γ) F) :
    Derives B truth Γ (impChain ps F) := by
  induction ps generalizing Γ with
  | nil=>exact d
  | cons p ps ih=>
    apply impIntro
    apply ih
    exact weaken (by
      intro q hq
      simp only [List.cons_append,List.mem_cons,List.mem_append] at hq ⊢
      rcases hq with h|h
      · exact Or.inr (Or.inl h)
      · rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)) d

#print axioms closeNElim
#print axioms impChainIntro
end ParameterFreeReaders.Buchholz.ID.ND
