import L2LogicMathlib436.ModelSentence
import L2Logic.ACA0Context
import L2Logic.PAEmbedding

/-! Syntactic scope and elimination rules for the coded omega-model sentence.
These are judgments in the original ACA0 Hilbert calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open L2Logic.ACA0.Context
namespace Relation

def setVars : {n : Nat}→Relation n→List Nat
  | _,.check _=>[]
  | _,.mem X _=>[X]
  | _,.imp p q=>setVars p++setVars q
  | _,.neg p=>setVars p
  | _,.all p=>setVars p

theorem compile_setVars {n : Nat} (r : Relation n) : ∀ ts, (r.compile ts).freeSetVars=r.setVars := by
  induction r with
  | check p =>
    intro ts
    exact L2Logic.ofPA_freeSetVars_nil _
  | mem X p =>
    intro ts
    simp [compile,L2.Form.ex0,L2.Form.and,L2.Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil,setVars]
  | imp p q ih jh=>intro ts; simp [compile,L2.Form.freeSetVars,setVars,ih,jh]
  | neg p ih=>intro ts; simp [compile,L2.Form.freeSetVars,setVars,ih]
  | all p ih=>intro ts; simp [compile,L2.Form.freeSetVars,setVars,ih]

theorem closeAll_setVars {n : Nat} (r : Relation n) : (closeAll r).setVars=r.setVars := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact ih (.all r)

def canonicalTerms : (n : Nat)→Fin n→Term
  | 0=>Fin.elim0
  | n+1=>Fin.cases (.var (bound (canonicalTerms n) .zero)) (canonicalTerms n)

theorem peelCloseAll {T : L2.Form→Prop} {Γ : List L2.Form} {n : Nat} (r : Relation n)
    (d : D T Γ ((closeAll r).compile Fin.elim0)) :
    D T Γ (r.compile (canonicalTerms n)) := by
  induction n with
  | zero=>exact d
  | succ n ih=>exact all0Self (ih (.all r) d)

end Relation
open L2Logic.Arithmetized.Relation

theorem modelBody_setVars (R S : Nat) (X : Nat) (h : X∈(modelBody R S).freeSetVars) : X=R ∨ X=S := by
  rw [modelBody,compile_setVars] at h
  simp [Relation.and,Relation.iff,Relation.setVars,compositionalRel,eqClause,ltClause,
    memClause,impClause,negClause,all0Clause,all1Clause,comprehensionClause,
    closeAll_setVars,relEq,relLt,termValid,formValid,satCode,rowCode] at h
  rcases h with h|h <;> simp_all

theorem closeNumbers_setVars (p : L2.Form) : (closeNumbers p).freeSetVars=p.freeSetVars := by
  unfold closeNumbers
  generalize p.freeNumVars=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>exact ih

theorem omegaSentence_setClosed : omegaSentence.freeSetVars=[] := by
  rw [omegaSentence,closeNumbers_setVars]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro X h
  have h' : X∈(modelBody 0 1).freeSetVars ∧ X≠0 ∧ X≠1 := by
    simpa [omegaUnclosed,L2.Form.ex1,L2.Form.freeSetVars,and_assoc,and_left_comm,and_comm] using h
  exact (modelBody_setVars 0 1 X h'.1).elim h'.2.1 h'.2.2

theorem peelCloseNumbers {T : L2.Form→Prop} {Γ : List L2.Form} {p : L2.Form}
    (d : D T Γ (closeNumbers p)) : D T Γ p := by
  unfold closeNumbers at d
  generalize p.freeNumVars=xs at d
  induction xs with
  | nil=>exact d
  | cons x xs ih=>exact ih (all0Self d)

theorem openOmega {T : L2.Form→Prop} {q : L2.Form}
    (d : L2Logic.ACA0.Derives T omegaSentence)
    (b : D T [modelBody 0 1] q)
    (h0 : 0∉q.freeSetVars) (h1 : 1∉q.freeSetVars) : L2Logic.ACA0.Derives T q := by
  have o : D T [] omegaUnclosed := peelCloseNumbers (lift d)
  have i : D T [.ex1 1 (modelBody 0 1)] q := by
    apply ex1Elim (hyp (by simp) : D T [.ex1 1 (modelBody 0 1)] (.ex1 1 (modelBody 0 1)))
    · exact weaken b (by intro a ha; simp_all)
    · intro a ha; have e : a=.ex1 1 (modelBody 0 1) := by simpa using ha
      subst a
      simp [L2.Form.ex1,L2.Form.freeSetVars]
    · exact h1
  exact ex1Elim o i (by simp) h0

#print axioms Relation.peelCloseAll
#print axioms omegaSentence_setClosed
#print axioms openOmega

/-- Actual contextual derivations of all seven compositional clauses
and the uniform arithmetic-comprehension clause. -/
structure ModelClauses (T : L2.Form→Prop) (Γ : List L2.Form) (R S : Nat) : Prop where
  eq : D T Γ ((eqClause S).compile Fin.elim0)
  lt : D T Γ ((ltClause S).compile Fin.elim0)
  mem : D T Γ ((memClause R S).compile Fin.elim0)
  imp : D T Γ ((impClause S).compile Fin.elim0)
  neg : D T Γ ((negClause S).compile Fin.elim0)
  all0 : D T Γ ((all0Clause S).compile Fin.elim0)
  all1 : D T Γ ((all1Clause S).compile Fin.elim0)
  comprehension : D T Γ ((comprehensionClause S).compile Fin.elim0)

theorem extractModelClauses {T : L2.Form→Prop} {Γ : List L2.Form} {R S : Nat}
    (d : D T Γ (modelBody R S)) : ModelClauses T Γ R S := by
  let H := under T Γ
  change D T Γ (.and ((compositionalRel R S).compile Fin.elim0)
    ((comprehensionClause S).compile Fin.elim0)) at d
  have hc := H.mp (H.and_right _ _) d
  have e := H.mp (H.and_left _ _) d
  let aR : Relation 0 := .and (all0Clause S) (all1Clause S)
  let nR : Relation 0 := .and (negClause S) aR
  let iR : Relation 0 := .and (impClause S) nR
  let mR : Relation 0 := .and (memClause R S) iR
  let lR : Relation 0 := .and (ltClause S) mR
  change D T Γ (.and ((eqClause S).compile Fin.elim0) (lR.compile Fin.elim0)) at e
  have he := H.mp (H.and_left _ _) e
  have l := H.mp (H.and_right _ _) e
  change D T Γ (.and ((ltClause S).compile Fin.elim0) (mR.compile Fin.elim0)) at l
  have hl := H.mp (H.and_left _ _) l
  have m := H.mp (H.and_right _ _) l
  change D T Γ (.and ((memClause R S).compile Fin.elim0) (iR.compile Fin.elim0)) at m
  have hm := H.mp (H.and_left _ _) m
  have i := H.mp (H.and_right _ _) m
  change D T Γ (.and ((impClause S).compile Fin.elim0) (nR.compile Fin.elim0)) at i
  have hi := H.mp (H.and_left _ _) i
  have n := H.mp (H.and_right _ _) i
  change D T Γ (.and ((negClause S).compile Fin.elim0) (aR.compile Fin.elim0)) at n
  have hn := H.mp (H.and_left _ _) n
  have a := H.mp (H.and_right _ _) n
  change D T Γ (.and ((all0Clause S).compile Fin.elim0) ((all1Clause S).compile Fin.elim0)) at a
  exact ⟨he,hl,hm,hi,hn,H.mp (H.and_left _ _) a,H.mp (H.and_right _ _) a,hc⟩

#print axioms extractModelClauses
end L2Logic.Arithmetized
