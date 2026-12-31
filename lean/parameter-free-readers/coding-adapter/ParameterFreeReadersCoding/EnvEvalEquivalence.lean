import ParameterFreeReadersCoding.EnvEvalQuantifiers
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody)
open Candidates (envConsPR)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The exact finite source equivalence for every fixed NNF formula.
The only hypotheses are actual lookup formulas for its free indices;
there is no uniform formula-truth graph or external satisfaction axiom.
All data are literal ordinary ID derivations of both directions. -/
noncomputable def envEvalEquiv (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (e : NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth F.free e σ (F.subst σ) (envEval F e) := by
  induction F generalizing e σ with
  | arith s args b=>
    exact envBindEquiv parity eq hEq (.arith s) b args e [] σ
  | row i t b=>
    simpa only [Formula.free,Formula.subst,envEval,List.flatMap_cons,List.flatMap_nil,List.append_nil,EnvLiteral.form,List.nil_append,List.map_cons,List.map_nil,List.headD_cons] using
      envBindEquiv (B:=B) parity eq hEq (.row i) b [t] e [] σ
  | conj P Q ihP ihQ=>exact (ihP e σ).conj (ihQ e σ)
  | disj P Q ihP ihQ=>exact (ihP e σ).disj (ihQ e σ)
  | ex P ih=>exact envExEquiv parity P ih e σ
  | all P ih=>
    have hNeg (e : NTerm) (σ : Nat→NTerm) : LookupEquiv B truth P.neg.free e σ (P.neg.subst σ) (envEval P.neg e) := by
      simpa only [Formula.free_neg,Formula.neg_subst,envEvalNeg] using (ih e σ).neg
    have h := (envExEquiv parity P.neg hNeg e σ).neg
    have he : ((Formula.ex P.neg).subst σ).neg=(Formula.all P).subst σ := by
      rw [←Formula.neg_subst,Formula.neg,Formula.neg_neg]
    rw [he] at h
    simpa only [Formula.free,Formula.free_neg,envEvalNeg,Formula.neg,Formula.neg_neg] using h

/-- A literal source proof of the original formula can now be passed
through the actual environment interpreter using the actual lookup
proofs, and conversely (not just a semantic truth equivalence). -/
noncomputable def envEvalFrom (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (e : NTerm) (σ : Nat→NTerm)
    {Γ : Sequent} (d : Candidates.ND.Derives B truth Γ (F.subst σ))
    (hr : ∀ i∈F.free,Candidates.ND.Derives B truth Γ (lookup e σ i)) :
    Candidates.ND.Derives B truth Γ (envEval F e) :=
  (envEvalEquiv parity eq hEq F e σ).applyForward d hr

noncomputable def envEvalTo (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (e : NTerm) (σ : Nat→NTerm)
    {Γ : Sequent} (d : Candidates.ND.Derives B truth Γ (envEval F e))
    (hr : ∀ i∈F.free,Candidates.ND.Derives B truth Γ (lookup e σ i)) :
    Candidates.ND.Derives B truth Γ (F.subst σ) :=
  (envEvalEquiv parity eq hEq F e σ).applyBackward d hr

private theorem envBindPos (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm) (acc : List NTerm) (i : Nat) :
    (envBind l b ts e acc).pos i ↔ (l.form b acc).pos i := by
  induction ts generalizing e acc with
  | nil=>rfl
  | cons t ts ih=>
    cases b <;> cases l <;> simp [envBind,Formula.pos,Formula.neg,graphBody,graphAtom,EnvLiteral.form,ih]

private theorem envBindLower (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm) (acc : List NTerm) (i : Nat) :
    (envBind l b ts e acc).lower i ↔ (l.form b acc).lower i := by
  induction ts generalizing e acc with
  | nil=>rfl
  | cons t ts ih=>
    cases b <;> cases l <;> simp [envBind,Formula.lower,Formula.neg,graphBody,graphAtom,EnvLiteral.form,ih]

/-- Environment readback does not change any row level or polarity.
Every added formula is an arithmetic graph atom. -/
theorem envEvalPos (F : Formula) (e : NTerm) (i : Nat) :
    (envEval F e).pos i ↔ F.pos i := by
  induction F generalizing e with
  | arith | row=>rw [envEval,envBindPos]; rfl
  | conj P Q ihP ihQ | disj P Q ihP ihQ=>simp [envEval,Formula.pos,ihP,ihQ]
  | all P ih | ex P ih=>simp [envEval,Formula.pos,Formula.neg,graphAtom,ih]

theorem envEvalLower (F : Formula) (e : NTerm) (i : Nat) :
    (envEval F e).lower i ↔ F.lower i := by
  induction F generalizing e with
  | arith | row=>rw [envEval,envBindLower]; rfl
  | conj P Q ihP ihQ | disj P Q ihP ihQ=>simp [envEval,Formula.lower,ihP,ihQ]
  | all P ih | ex P ih=>simp [envEval,Formula.lower,Formula.neg,graphAtom,ih]

#print axioms envEvalEquiv
#print axioms envEvalFrom
#print axioms envEvalTo
#print axioms envEvalPos
#print axioms envEvalLower
end ParameterFreeReaders.Buchholz.ID.ND
