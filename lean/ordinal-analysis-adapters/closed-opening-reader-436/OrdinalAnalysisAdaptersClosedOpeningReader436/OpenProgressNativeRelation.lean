import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPRAModel
import GradedClockArithmetic.CandidateFormula
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge UniformHenkin
open L2Logic.Arithmetized
noncomputable section

/-- Literal ordinary first-order relationalization of the actual native
arithmetic template syntax. A set name is replaced by a supplied unary
ordinary formula; arithmetic atoms use the actual PR graph ABI. -/
def relationCode (sets : Nat→Formula) : {k : Nat}→Relation k→Formula
  | k,.check p=>graphAtom p (vars k) (.num 1)
  | k,.mem X p=>.ex (.conj (graphBody p (vars k)) (sets X))
  | _,.imp a b=>.disj (relationCode sets a).neg (relationCode sets b)
  | _,.neg a=>(relationCode sets a).neg
  | _,.all a=>.all (relationCode sets a)

variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressNativeRelation : Aperture.PRA.Ops M := modelOps parity s
local instance instModelOpenProgressNativeRelation : Aperture.PRA.Model M := modelPRA parity s

theorem modelOne : (Aperture.PRA.O : M)=s.mkTerm ES HE (.num 1) := by
  change modelEval parity s .succ (Aperture.PRA.push (modelEval parity s (.zero : PR 0) Fin.elim0) Fin.elim0)=_
  rw [modelSucc,modelZero]
  rfl

theorem termValueAgree (t : NTerm) (ρ σ : Nat→M) (h : ∀ j∈t.free,ρ j=σ j) :
    s.termValue ES HE t ρ=s.termValue ES HE t σ := by
  unfold Seed.termValue
  congr 1
  apply NTerm.subst_congr
  intro n hn
  unfold Seed.envTerms
  rw [h n hn]

theorem evalWithFreeAgree (i : Nat) (X : M→Prop) (A : Formula) (ρ σ : Nat→M)
    (h : ∀ j∈A.free,ρ j=σ j) :
    s.evalWith ES HE i X A ρ↔s.evalWith ES HE i X A σ := by
  induction A generalizing ρ σ with
  | arith sym args b =>
    have e : args.map (fun t=>s.termValue ES HE t ρ)=args.map (fun t=>s.termValue ES HE t σ) := by
      apply List.map_congr_left
      intro t ht
      apply termValueAgree parity s t ρ σ
      intro j hj
      exact h j (List.mem_flatMap.mpr ⟨t,ht,hj⟩)
    simp only [Seed.evalWith,e]
  | row j t b =>
    have e := termValueAgree parity s t ρ σ h
    simp only [Seed.evalWith,e]
  | conj a b ia ib =>
    rw [Seed.evalWith,Seed.evalWith,ia ρ σ (fun j hj=>h j (List.mem_append_left _ hj)),
      ib ρ σ (fun j hj=>h j (List.mem_append_right _ hj))]
  | disj a b ia ib =>
    rw [Seed.evalWith,Seed.evalWith,ia ρ σ (fun j hj=>h j (List.mem_append_left _ hj)),
      ib ρ σ (fun j hj=>h j (List.mem_append_right _ hj))]
  | all a ih =>
    rw [Seed.evalWith,Seed.evalWith]
    apply forall_congr'
    intro x
    apply ih
    intro j hj
    cases j with
    | zero=>rfl
    | succ j=>exact h j (mem_bindFree.mpr hj)
  | ex a ih =>
    rw [Seed.evalWith,Seed.evalWith]
    apply exists_congr
    intro x
    apply ih
    intro j hj
    cases j with
    | zero=>rfl
    | succ j=>exact h j (mem_bindFree.mpr hj)

def setInterpret (sets : Nat→Formula) (i : Nat) (X : M→Prop) (j : Nat) (x : M) : Prop :=
  s.evalWith ES HE i X (sets j) (Seed.bindEnv x (fun _=>s.zero ES HE))

theorem varsValueEnv (k : Nat) (ρ : Nat→M) :
    (vars k).map (fun t=>s.termValue ES HE t ρ)=List.ofFn (fun j : Fin k=>ρ j.val) := by
  unfold vars
  rw [List.map_ofFn]
  congr 1
  funext j
  exact s.termValueVar ES HE ρ j.val

theorem evalWithGraph (i : Nat) (X : M→Prop) {k : Nat} (p : PR k)
    (xs : List NTerm) (t : NTerm) (ρ : Nat→M) (values : Fin k→M)
    (h : xs.map (fun z=>s.termValue ES HE z ρ)=List.ofFn values) :
    s.evalWith ES HE i X (graphAtom p xs t) ρ↔
      s.termValue ES HE t ρ=modelEval parity s p values := by
  change s.arithRel ES HE (graphSymbol p)
      ((s.termValue ES HE t ρ)::xs.map (fun z=>s.termValue ES HE z ρ))↔_
  rw [h]
  exact modelEvalGraph parity s p values _

theorem evalWithNeg (i : Nat) (X : M→Prop) (A : Formula) (ρ : Nat→M) :
    s.evalWith ES HE i X A.neg ρ↔¬s.evalWith ES HE i X A ρ := by
  induction A generalizing ρ with
  | arith sym args b => cases b <;> simp [Formula.neg,Seed.evalWith]
  | row j t b => cases b <;> simp [Formula.neg,Seed.evalWith]
  | conj c d ic id =>
    simp [Formula.neg,Seed.evalWith,ic,id]
    tauto
  | disj c d ic id => simp [Formula.neg,Seed.evalWith,ic,id]
  | all c ic | ex c ic => simp [Formula.neg,Seed.evalWith,ic]

theorem relationCodeReadWith (sets : Nat→Formula)
    (setScoped : ∀ j n,n∈(sets j).free→n=0)
    (i : Nat) (X : M→Prop) {k : Nat} (r : Relation k) (ρ : Nat→M) :
    s.evalWith ES HE i X (relationCode sets r) ρ ↔
      Aperture.Graded.ArrowFloor.Candidate.modelHolds (setInterpret parity s sets i X) r
        (fun j=>ρ j.val) := by
  induction r generalizing ρ with
  | check p =>
    rw [relationCode,evalWithGraph parity s i X p (vars _) (.num 1) ρ _ (varsValueEnv parity s _ ρ)]
    rw [s.termValueNum]
    change s.mkTerm ES HE (.num 1)=modelEval parity s p _ ↔ modelEval parity s p _=(Aperture.PRA.O : M)
    rw [modelOne parity s]
    exact eq_comm
  | @mem n j p =>
    rw [relationCode,Seed.evalWith]
    change (∃ y, s.evalWith ES HE i X (graphBody p (vars n)) (Seed.bindEnv y ρ) ∧
      s.evalWith ES HE i X (sets j) (Seed.bindEnv y ρ)) ↔
      setInterpret parity s sets i X j (modelEval parity s p (fun j=>ρ j.val))
    have h (y : M) : ((vars n).map (NTerm.rename Nat.succ)).map
        (fun t=>s.termValue ES HE t (Seed.bindEnv y ρ))=List.ofFn (fun j : Fin n=>ρ j.val) := by
      unfold vars
      rw [List.map_ofFn,List.map_ofFn]
      congr 1
      funext j
      change s.termValue ES HE (.var (j.val+1)) (Seed.bindEnv y ρ)=ρ j.val
      exact s.termValueVar ES HE _ _
    have hg (y : M) : s.evalWith ES HE i X (graphBody p (vars n)) (Seed.bindEnv y ρ) ↔
        y=modelEval parity s p (fun j=>ρ j.val) := by
      unfold graphBody
      rw [evalWithGraph parity s i X p _ (.var 0) _ _ (h y),s.termValueVar]
      rfl
    have hs (y : M) : s.evalWith ES HE i X (sets j) (Seed.bindEnv y ρ)↔setInterpret parity s sets i X j y := by
      unfold setInterpret
      apply evalWithFreeAgree parity s i X
      intro n hn
      rw [setScoped j n hn]
      rfl
    constructor
    · rintro ⟨y,hy,hq⟩
      have e:=(hg y).mp hy
      rw [←e]
      exact (hs y).mp hq
    · intro hq
      exact ⟨_,(hg _).mpr rfl,(hs _).mpr hq⟩
  | imp a b ia ib =>
    rw [relationCode,Seed.evalWith]
    rw [evalWithNeg parity s,ia,ib]
    change (¬_∨_)↔(_→_)
    tauto
  | neg a ih =>
    rw [relationCode]
    rw [evalWithNeg parity s,ih]
    rfl
  | @all n a ih =>
    rw [relationCode,Seed.evalWith]
    change (∀ x,_)↔∀ x,_
    apply forall_congr'
    intro x
    have q := ih (Seed.bindEnv x ρ)
    have e : (fun j : Fin (n+1)=>Seed.bindEnv x ρ j.val)=Fin.cases x (fun j : Fin n=>ρ j.val) := by
      funext j
      refine Fin.cases ?_ (fun k=>?_) j <;> rfl
    rwa [e] at q

#print axioms relationCodeReadWith
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
