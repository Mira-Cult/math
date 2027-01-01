import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelAtoms
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
noncomputable section
open Classical

def evalWith (i : Nat) (X : s.Carrier eq hEq→Prop) :
    Formula→(Nat→s.Carrier eq hEq)→Prop
  | .arith sym args b,ρ => if b then s.arithRel eq hEq sym
      (args.map (fun t=>s.termValue eq hEq t ρ)) else ¬s.arithRel eq hEq sym
      (args.map (fun t=>s.termValue eq hEq t ρ))
  | .row j t b,ρ =>
    let P := if j=i then X else s.rowRel eq hEq j
    if b then P (s.termValue eq hEq t ρ) else ¬P (s.termValue eq hEq t ρ)
  | .conj a b,ρ => evalWith i X a ρ ∧ evalWith i X b ρ
  | .disj a b,ρ => evalWith i X a ρ ∨ evalWith i X b ρ
  | .all a,ρ => ∀ x,evalWith i X a (bindEnv x ρ)
  | .ex a,ρ => ∃ x,evalWith i X a (bindEnv x ρ)

theorem evalWithCongr (i : Nat) (X Y : s.Carrier eq hEq→Prop)
    (h : ∀ x,X x↔Y x) (A : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.evalWith eq hEq i X A ρ↔s.evalWith eq hEq i Y A ρ := by
  have e : X=Y := funext (fun x=>propext (h x))
  rw [e]

theorem evalWithOriginal (i : Nat) (A : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.evalWith eq hEq i (s.rowRel eq hEq i) A ρ↔s.Eval eq hEq A ρ := by
  induction A generalizing ρ with
  | arith sym args b =>
    cases b
    · exact (s.evalArithNeg eq hEq sym args ρ).symm
    · exact (s.evalArith eq hEq sym args ρ).symm
  | row j t b =>
    by_cases h:j=i
    · subst j
      cases b <;> simp [evalWith,s.evalRowNeg,s.evalRow]
    · cases b <;> simp [evalWith,h,s.evalRowNeg,s.evalRow]
  | conj a b ia ib => rw [evalWith,s.evalConj,ia,ib]
  | disj a b ia ib => rw [evalWith,s.evalDisj,ia,ib]
  | all a ih => rw [evalWith,s.evalAll];exact forall_congr' (fun x=>ih _)
  | ex a ih => rw [evalWith,s.evalEx];exact exists_congr (fun x=>ih _)

theorem evalWithLower (i : Nat) (X : s.Carrier eq hEq→Prop)
    (A : Formula) (ρ : Nat→s.Carrier eq hEq) (h : A.lower i) :
    s.evalWith eq hEq i X A ρ↔s.Eval eq hEq A ρ := by
  induction A generalizing ρ with
  | arith sym args b =>
    cases b
    · exact (s.evalArithNeg eq hEq sym args ρ).symm
    · exact (s.evalArith eq hEq sym args ρ).symm
  | row j t b =>
    have hne : j≠i := by
      change j < i at h
      omega
    cases b <;> simp [evalWith,hne,s.evalRowNeg,s.evalRow]
  | conj a b ia ib => rw [evalWith,s.evalConj,ia _ h.1,ib _ h.2]
  | disj a b ia ib => rw [evalWith,s.evalDisj,ia _ h.1,ib _ h.2]
  | all a ih => rw [evalWith,s.evalAll];exact forall_congr' (fun x=>ih _ h)
  | ex a ih => rw [evalWith,s.evalEx];exact exists_congr (fun x=>ih _ h)

theorem evalReplace (i : Nat) (A F : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (A.replace i F) ρ↔
      s.evalWith eq hEq i (fun x=>s.Eval eq hEq F (bindEnv x ρ)) A ρ := by
  induction A generalizing F ρ with
  | arith sym args b =>
    cases b
    · exact s.evalArithNeg eq hEq sym args ρ
    · exact s.evalArith eq hEq sym args ρ
  | row j t b =>
    by_cases h:j=i
    · subst j
      cases b
      · simp [Formula.replace,evalWith,s.evalNeg,s.evalAt]
      · simp [Formula.replace,evalWith,s.evalAt]
    · cases b <;> simp [Formula.replace,evalWith,h,s.evalRowNeg,s.evalRow]
  | conj a b ia ib => rw [Formula.replace,s.evalConj,evalWith,ia,ib]
  | disj a b ia ib => rw [Formula.replace,s.evalDisj,evalWith,ia,ib]
  | all a ih =>
    rw [Formula.replace,s.evalAll,evalWith]
    apply forall_congr'
    intro x
    refine (ih F.shiftParams _).trans ?_
    exact s.evalWithCongr eq hEq i _ _ (fun y=>s.evalShiftParams eq hEq F ρ x y) _ _
  | ex a ih =>
    rw [Formula.replace,s.evalEx,evalWith]
    apply exists_congr
    intro x
    refine (ih F.shiftParams _).trans ?_
    exact s.evalWithCongr eq hEq i _ _ (fun y=>s.evalShiftParams eq hEq F ρ x y) _ _

theorem evalClosure (i : Nat) (hi : i<B.operators.length)
    (ρ : Nat→s.Carrier eq hEq) (t : NTerm)
    (h : s.Eval eq hEq ((B.operator i).at t) ρ) :
    s.rowRel eq hEq i (s.termValue eq hEq t ρ) := by
  have d := UniformInitial.ofParametric s.valuation
    (ParametricProof.closure (B:=B) (truth:=truth)
      [((B.operator i).at t).neg] i t hi (ParametricProof.identity _))
  obtain ⟨p,hp,hv⟩:=s.evalSequent eq hEq _ d ρ
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with hp|hp
  · subst p;exact (s.evalRow eq hEq i t ρ).mp hv
  · subst p;exact False.elim ((s.evalNeg eq hEq _ ρ).mp hv h)

theorem evalLeast (i : Nat) (hi : i<B.operators.length) (F : Formula)
    (ρ : Nat→s.Carrier eq hEq) (t : NTerm)
    (h : ∀ x,s.evalWith eq hEq i (fun y=>s.Eval eq hEq F (bindEnv y ρ))
        (B.operator i) (bindEnv x ρ)→s.Eval eq hEq F (bindEnv x ρ))
    (hrow : s.rowRel eq hEq i (s.termValue eq hEq t ρ)) :
    s.Eval eq hEq F (bindEnv (s.termValue eq hEq t ρ) ρ) := by
  have d := UniformInitial.ofParametric s.valuation
    (ParametricProof.least (B:=B) (truth:=truth) i F t hi)
  obtain ⟨p,hp,hv⟩:=s.evalSequent eq hEq _ d ρ
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with hp|hp|hp
  · subst p;exact False.elim ((s.evalRowNeg eq hEq i t ρ).mp hv hrow)
  · subst p
    unfold Bank.closureFailure at hv
    rw [s.evalEx] at hv
    obtain ⟨x,hx⟩:=hv
    rw [s.evalConj,s.evalNeg,s.evalReplace] at hx
    have h' := (s.evalWithCongr eq hEq i _ _
      (fun y=>s.evalShiftParams eq hEq F ρ x y) _ _).mp hx.1
    exact False.elim (hx.2 (h x h'))
  · subst p;exact (s.evalAt eq hEq F t ρ).mp hv

#print axioms evalReplace
#print axioms evalLeast
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
