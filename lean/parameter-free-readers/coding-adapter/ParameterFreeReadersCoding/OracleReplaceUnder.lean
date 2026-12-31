import ParameterFreeReadersCoding.OracleUnaryRoot
import ParameterFreeReadersCoding.OracleCellSpec
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (paramSubst paramSubstComp useSequent)
open Candidates.ND (Derives hyp andIntro andLeft andRight orLeft orRight orElim allIntro allElim existsIntro existsElim negIntro weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Source equality of two external unary oracle predicates, available
under all finite numerical substitutions of the common hypothesis. -/
structure OracleUnder (B : Bank) (truth : Nat→List Nat→Bool) (H W V : Formula) where
  forward : ∀ σ t, Derives B truth [H.subst σ,(paramSubst W σ).at t] ((paramSubst V σ).at t)
  backward : ∀ σ t, Derives B truth [H.subst σ,(paramSubst V σ).at t] ((paramSubst W σ).at t)

def OracleUnder.symm {H W V : Formula} (h : OracleUnder B truth H W V) : OracleUnder B truth H V W :=
  ⟨h.backward,h.forward⟩

def OracleUnder.shift {H W V : Formula} (h : OracleUnder B truth H W V) :
    OracleUnder B truth (H.rename Nat.succ) W.shiftParams V.shiftParams := by
  have e (P : Formula) (σ : Nat→NTerm) : paramSubst P.shiftParams σ=paramSubst P (fun i=>σ (i+1)) := by
    rw [Formula.shiftParams,Candidates.shiftPredRename]
    unfold Candidates.shiftPred
    rw [paramSubstComp]
    rfl
  have eH (σ : Nat→NTerm) : (H.rename Nat.succ).subst σ=H.subst (fun i=>σ (i+1)) := by
    rw [Formula.rename_as_subst,Formula.subst_comp]; rfl
  refine ⟨?_,?_⟩
  · intro σ t; rw [e,e,eH]; exact h.forward _ _
  · intro σ t; rw [e,e,eH]; exact h.backward _ _

def OracleUnder.atForward {H W V : Formula} (h : OracleUnder B truth H W V) (t : NTerm) :
    Derives B truth [H,W.at t] (V.at t) := by
  have e (P : Formula) : paramSubst P NTerm.var=P := by
    unfold paramSubst
    have hh : subLift NTerm.var=NTerm.var:=by funext i; cases i <;> rfl
    rw [hh,Formula.subst_var]
  have hd:=h.forward NTerm.var t
  rw [Formula.subst_var,e,e] at hd
  exact hd

/-- Both-sign external predicate congruence is an actual source
transformation. Under quantifiers the entire supporting hypothesis
and both external predicates are shifted, using the uniform proof
schema rather than renaming an opaque proof. -/
noncomputable def replaceUnder (j : Nat) (F H W V : Formula) (h : OracleUnder B truth H W V) :
    Derives B truth [H,F.replace j W] (F.replace j V) := by
  induction F generalizing H W V with
  | arith=>exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  | row k t b=>
    by_cases he:k=j
    · subst k
      cases b
      · simp only [Formula.replace,ite_true]
        let Γ:=[H,(W.at t).neg]
        apply negIntro (q:=W.at t)
        · exact useTwo (h.symm.atForward t) (hyp (by simp)) (hyp List.mem_cons_self)
        · exact hyp (by simp)
      · simp only [Formula.replace,ite_true]
        exact h.atForward t
    · simp only [Formula.replace,ite_eq_right he]
      exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  | conj A C ihA ihC=>
    let Γ:=[H,.conj (A.replace j W) (C.replace j W)]
    change Derives B truth Γ (.conj (A.replace j V) (C.replace j V))
    have d : Derives B truth Γ (.conj (A.replace j W) (C.replace j W)):=hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    exact andIntro (useTwo (ihA H W V h) (hyp List.mem_cons_self) (andLeft d))
      (useTwo (ihC H W V h) (hyp List.mem_cons_self) (andRight d))
  | disj A C ihA ihC=>
    let Γ:=[H,.disj (A.replace j W) (C.replace j W)]
    change Derives B truth Γ (.disj (A.replace j V) (C.replace j V))
    apply orElim (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact orLeft (useTwo (ihA H W V h) (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self))
    · exact orRight (useTwo (ihC H W V h) (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self))
  | all C ih=>
    let P:=C.replace j W.shiftParams
    let Q:=C.replace j V.shiftParams
    let Γ:=[H,.all P]
    change Derives B truth Γ (.all Q)
    apply allIntro
    let Δ:=[H.rename Nat.succ,.all (P.rename (renLift Nat.succ))]
    change Derives B truth Δ Q
    have d:=allElim (B:=B) (truth:=truth) (.var 0) (hyp (Γ:=Δ) (List.mem_cons_of_mem _ List.mem_cons_self))
    change Derives B truth Δ ((P.rename (renLift Nat.succ)).at (.var 0)) at d
    rw [Candidates.liftRenameAt] at d
    exact useTwo (ih (H.rename Nat.succ) W.shiftParams V.shiftParams h.shift) (hyp List.mem_cons_self) d
  | ex C ih=>
    let P:=C.replace j W.shiftParams
    let Q:=C.replace j V.shiftParams
    let Γ:=[H,.ex P]
    change Derives B truth Γ (.ex Q)
    apply existsElim (hyp (List.mem_cons_of_mem _ List.mem_cons_self) : Derives B truth Γ (.ex P))
    let Δ:=P::Γ.map (Formula.rename Nat.succ)
    change Derives B truth Δ (.ex (Q.rename (renLift Nat.succ)))
    apply existsIntro (.var 0)
    rw [Candidates.liftRenameAt]
    exact useTwo (ih (H.rename Nat.succ) W.shiftParams V.shiftParams h.shift)
      (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self)

#print axioms replaceUnder
end ParameterFreeReaders.Buchholz.ID.ND
