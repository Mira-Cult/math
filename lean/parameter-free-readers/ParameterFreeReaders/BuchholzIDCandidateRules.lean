import ParameterFreeReaders.BuchholzIDCandidateND
import ParameterFreeReaders.BuchholzIDCandidateFormulaTransport
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp hyp weaken theoremIn impIntro impElim andIntro andLeft andRight allIntro allElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def shiftAssignment (ρ : Nat→NTerm) : Nat→NTerm := fun i=>(ρ i).rename Nat.succ

theorem instGood (s : RuntimeSymbols) (C : Formula) (k : NTerm) (ρ : Nat→NTerm) :
    inst (good s C) k ρ=.all (imp (inst C (.var 0) (shiftAssignment ρ))
      (retOK s (.var 0) (k.rename Nat.succ))) := by
  unfold good imp
  simp only [inst,Formula.subst,Formula.neg_subst,Formula.subst_comp,retOK_subst]
  let f : Nat→NTerm := fun | 0=>k | i+1=>ρ i
  have hf : (fun n=>(match n with | 0=>NTerm.var 0 | i+1=>env 2 i).subst (subLift f)) =
      (fun | 0=>NTerm.var 0 | i+1=>shiftAssignment ρ i) := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>
      simp only [env,NTerm.subst]
      rw [show 2+i=i+1+1 by omega]
      rfl
  change Formula.all (.disj (C.subst (fun n=>(match n with | 0=>NTerm.var 0 | i+1=>env 2 i).subst (subLift f))).neg
      (retOK s (.var 0) (k.rename Nat.succ)))= _
  rw [hf]
  rfl

theorem goodBodyAt (s : RuntimeSymbols) (C : Formula) (k v : NTerm) (ρ : Nat→NTerm) :
    (imp (inst C (.var 0) (shiftAssignment ρ)) (retOK s (.var 0) (k.rename Nat.succ))).at v =
    imp (inst C v ρ) (retOK s v k) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,inst_subst,retOK_subst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub v)=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]
  rfl

/-- Literal finite logical elimination of a good stack hypothesis. -/
def goodElim (s : RuntimeSymbols) (C : Formula) (k v : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (g : Derives B truth Γ (inst (good s C) k ρ)) (a : Derives B truth Γ (inst C v ρ)) :
    Derives B truth Γ (retOK s v k) := by
  rw [instGood] at g
  have d:=allElim v g
  rw [goodBodyAt] at d
  exact impElim d a

/-- Literal finite logical introduction of a good stack, with exactly
one new value variable, and candidate membership as a source assumption. -/
def goodIntro (s : RuntimeSymbols) (C : Formula) (k : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth (inst C (.var 0) (shiftAssignment ρ)::Γ.map (Formula.rename Nat.succ))
      (retOK s (.var 0) (k.rename Nat.succ))) :
    Derives B truth Γ (inst (good s C) k ρ) := by
  rw [instGood]
  exact allIntro (impIntro d)

theorem compBodyAt (s : RuntimeSymbols) (C : Formula) (t e k : NTerm) (ρ : Nat→NTerm) :
    (imp (inst (good s C) (.var 0) (shiftAssignment ρ))
      (evalOK s (t.rename Nat.succ) (e.rename Nat.succ) (.var 0))).at k =
      imp (inst (good s C) k ρ) (evalOK s t e k) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,inst_subst,evalOK_subst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub k)=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]
  rfl

def compElim (s : RuntimeSymbols) (C : Formula) (t e k : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (comp s C t e ρ)) (g : Derives B truth Γ (inst (good s C) k ρ)) :
    Derives B truth Γ (evalOK s t e k) := by
  change Derives B truth Γ (.all (imp (inst (good s C) (.var 0) (shiftAssignment ρ))
    (evalOK s (t.rename Nat.succ) (e.rename Nat.succ) (.var 0)))) at d
  have h:=allElim k d
  rw [compBodyAt] at h
  exact impElim h g

def compIntro (s : RuntimeSymbols) (C : Formula) (t e : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth (inst (good s C) (.var 0) (shiftAssignment ρ)::Γ.map (Formula.rename Nat.succ))
      (evalOK s (t.rename Nat.succ) (e.rename Nat.succ) (.var 0))) :
    Derives B truth Γ (comp s C t e ρ) := allIntro (impIntro d)

#print axioms goodElim
#print axioms goodIntro
#print axioms compElim
#print axioms compIntro
end ParameterFreeReaders.Buchholz.ID.Candidates

namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp andLeft andRight andIntro allElim allIntro impElim impIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def callComp (s : RuntimeSymbols) (C : Formula) (v a : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (imp (inst (good s C) (.var 0) (shiftAssignment ρ))
    (callOK s (v.rename Nat.succ) (a.rename Nat.succ) (.var 0)))

theorem callCompSubst (s : RuntimeSymbols) (C : Formula) (v a : NTerm) (ρ σ : Nat→NTerm) :
    (callComp s C v a ρ).subst σ=callComp s C (v.subst σ) (a.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [callComp,imp,Formula.subst,Formula.neg_subst,inst_subst,callOK_subst,shiftAssignment,renameShiftSub]
  rfl

theorem instArrow (s : RuntimeSymbols) (A C : Formula) (v : NTerm) (ρ : Nat→NTerm) :
    inst (arrow s A C) v ρ=.conj (.arith s.lambda [v] true)
      (.all (imp (inst A (.var 0) (shiftAssignment ρ))
        (callComp s C (v.rename Nat.succ) (.var 0) (shiftAssignment ρ)))) := by
  let f : Nat→NTerm := fun | 0=>v | i+1=>ρ i
  have h1 : (fun n=>(match n with | 0=>NTerm.var 0 | i+1=>env 2 i).subst (subLift f)) =
    (fun | 0=>NTerm.var 0 | i+1=>shiftAssignment ρ i) := by
    funext n; cases n with
    | zero=>rfl
    | succ n=>simp only [env,NTerm.subst]; rw [show 2+n=n+1+1 by omega]; rfl
  have h2 : (fun n=>(match n with | 0=>NTerm.var 0 | i+1=>env 3 i).subst (subLift (subLift f))) =
    (fun | 0=>NTerm.var 0 | i+1=>shiftAssignment (shiftAssignment ρ) i) := by
    funext n; cases n with
    | zero=>rfl
    | succ n=>simp only [env,NTerm.subst]; rw [show 3+n=n+1+1+1 by omega]; rfl
  unfold arrow callComp imp
  simp only [inst,Formula.subst,Formula.neg_subst,Formula.subst_comp,callOK_subst,List.map_cons,List.map_nil]
  change Formula.conj (.arith s.lambda [v] true)
    (.all (.disj (A.subst (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift f))).neg
      (.all (.disj ((good s C).subst (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 3 j).subst (subLift (subLift f)))).neg
        (callOK s ((v.rename Nat.succ).rename Nat.succ) (.var 1) (.var 0)))))) = _
  rw [h1,h2]
  rfl

theorem arrowDomainAt (s : RuntimeSymbols) (A C : Formula) (v a : NTerm) (ρ : Nat→NTerm) :
    (imp (inst A (.var 0) (shiftAssignment ρ))
      (callComp s C (v.rename Nat.succ) (.var 0) (shiftAssignment ρ))).at a =
      imp (inst A a ρ) (callComp s C v a ρ) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,inst_subst,callCompSubst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub a)=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]
  rfl

theorem callCompAt (s : RuntimeSymbols) (C : Formula) (v a k : NTerm) (ρ : Nat→NTerm) :
    (imp (inst (good s C) (.var 0) (shiftAssignment ρ))
      (callOK s (v.rename Nat.succ) (a.rename Nat.succ) (.var 0))).at k=
      imp (inst (good s C) k ρ) (callOK s v a k) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,inst_subst,callOK_subst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub k)=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]
  rfl

def arrowElim (s : RuntimeSymbols) (A C : Formula) (v a k : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (vf : Derives B truth Γ (inst (arrow s A C) v ρ)) (va : Derives B truth Γ (inst A a ρ))
    (g : Derives B truth Γ (inst (good s C) k ρ)) : Derives B truth Γ (callOK s v a k) := by
  rw [instArrow] at vf
  have d := allElim a (andRight vf)
  rw [arrowDomainAt] at d
  have c : Derives B truth Γ (callComp s C v a ρ) := impElim d va
  have d' := allElim k c
  rw [callCompAt] at d'
  exact impElim d' g

/-- Literal arrow introduction, the body proof is in exactly the
argument/continuation-extended source context. -/
def arrowIntro (s : RuntimeSymbols) (A C : Formula) (v : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (shape : Derives B truth Γ (.arith s.lambda [v] true))
    (d : Derives B truth
      (inst (good s C) (.var 0) (shiftAssignment (shiftAssignment ρ))::
       (inst A (.var 0) (shiftAssignment ρ)::Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      (callOK s ((v.rename Nat.succ).rename Nat.succ) (.var 1) (.var 0))) :
    Derives B truth Γ (inst (arrow s A C) v ρ) := by
  rw [instArrow]
  exact andIntro shape (allIntro (impIntro (allIntro (impIntro d))))

#print axioms arrowElim
#print axioms arrowIntro
end ParameterFreeReaders.Buchholz.ID.Candidates
