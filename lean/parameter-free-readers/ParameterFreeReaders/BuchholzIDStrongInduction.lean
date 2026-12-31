import ParameterFreeReaders.BuchholzIDND
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat → List Nat → Bool}

/-- Strong induction from the ordinary numerical induction axiom,
without allocating an inductive-definition row to numerical order. -/
def beforeFormula (lt : Nat) (F : Formula) (x : NTerm) : Formula :=
  .all (.disj (.arith lt [.var 0,x.rename Nat.succ] false) F)

def shiftFamily : Nat → Formula → Formula
  | 0,F=>F
  | n+1,F=>(shiftFamily n F).shiftParams

def shiftContext : Nat → Sequent → Sequent
  | 0,Γ=>Γ
  | n+1,Γ=>(shiftContext n Γ).map (Formula.rename Nat.succ)

def beforeTemplate (lt : Nat) (F : Formula) : Formula :=
  beforeFormula lt F.shiftParams (.var 0)

theorem shiftedAt (F : Formula) (t : NTerm) :
    F.shiftParams.subst (subLift (argSub t))=F := by
  rw [Formula.shiftParams,Formula.rename_subst]
  have e : (subLift (argSub t) ∘ renLift Nat.succ)=NTerm.var := by
    funext n
    cases n <;> rfl
  rw [e,Formula.subst_var]

theorem beforeTemplateAt (lt : Nat) (F : Formula) (x : NTerm) :
    (beforeTemplate lt F).at x=beforeFormula lt F x := by
  simp only [beforeTemplate,beforeFormula,Formula.at,Formula.subst,List.map_cons,List.map_nil,shiftedAt]
  rfl

theorem beforeFormulaRename (lt : Nat) (F : Formula) (x : NTerm) (r : Nat→Nat) :
    (beforeFormula lt F x).rename r=beforeFormula lt (F.rename (renLift r)) (x.rename r) := by
  simp only [beforeFormula,Formula.rename,List.map_cons,List.map_nil]
  congr 4
  cases x <;> rfl

theorem beforeTemplateShift (lt : Nat) (F : Formula) :
    (beforeTemplate lt F).shiftParams=beforeTemplate lt F.shiftParams := by
  unfold beforeTemplate Formula.shiftParams
  rw [beforeFormulaRename,Formula.rename_comp,Formula.rename_comp]
  congr 2
  funext q
  cases q <;> rfl

def beforeFormulaPoint (lt : Nat) (F : Formula) (x y : NTerm) :
    StandardProof B truth [F.at y,.arith lt [y,x] false,(beforeFormula lt F x).neg] := by
  let L := Formula.arith lt [y,x] true
  let A := F.at y
  let Γ := [A,L.neg]
  have q : StandardProof B truth ((beforeFormula lt F x).neg::Γ) := by
    unfold beforeFormula
    apply StandardProof.ex _ _ y
    have e : ((Formula.disj (.arith lt [.var 0,x.rename Nat.succ] false) F).neg).at y =
      .conj L A.neg := by
      simp only [Formula.neg,Formula.at,Formula.subst,List.map_cons,List.map_nil,Formula.neg_subst]
      congr 2
      cases x <;> rfl
    rw [e]
    exact .conj _ _ _
      (.weaken (by simp [Sequent.Sub,Γ]) (.identity L))
      (.weaken (by simp [Sequent.Sub,Γ,Formula.neg_neg]) (.identity A.neg))
  exact .weaken (by simp [Sequent.Sub,Γ,L,Formula.neg,A]) q

def beforeZero (lt : Nat) (F : Formula) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) :
    StandardProof B truth [beforeFormula lt F (.num 0)] := by
  unfold beforeFormula
  apply StandardProof.all [] _
  apply StandardProof.disj [] _ _ false
  apply StandardProof.arithmetic
  intro env
  change truth lt [env 0,0]=false
  cases h : truth lt [env 0,0]
  · rfl
  · exact False.elim (Nat.not_lt_zero _ ((hLt _ _).mp h))

/-- If y<x+1, every z<y lies below x. This is a literal source
subsumption between the two bounded universal induction hypotheses. -/
def beforeTransfer (lt : Nat) (F : Formula) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (x y : NTerm) : StandardProof B truth [beforeFormula lt F y,.arith lt [y,x.succ] false,
      (beforeFormula lt F x).neg] := by
  unfold beforeFormula at ⊢
  apply StandardProof.all _ _
  apply mergeDisj
  let x' := x.rename Nat.succ
  let y' := y.rename Nat.succ
  let L := Formula.arith lt [.var 0,x'] true
  let E := Formula.arith lt [.var 0,y'] false
  let S := Formula.arith lt [y',x'.succ] false
  let G := (beforeFormula lt F.shiftParams x').neg
  have hS : (Formula.arith lt [y,x.succ] false).rename Nat.succ=S := by cases x <;> cases y <;> rfl
  have hG : ((Formula.all (.disj (.arith lt [.var 0,x.rename Nat.succ] false) F)).neg).rename Nat.succ=G := by
    rw [←beforeFormula,Formula.neg_rename,beforeFormulaRename]
    rfl
  simp only [List.map_cons,List.map_nil,hS,hG]
  let Γ := [F,E,S,G]
  change StandardProof B truth Γ
  apply StandardProof.cut Γ L
  · have d : StandardProof B truth [L,E,S] := by
      apply StandardProof.arithmeticClause
      · intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl <;> trivial
      · intro env
        by_cases he : env 0<y'.eval env
        · by_cases hs : y'.eval env<x'.eval env+1
          · exact ⟨lt,[.var 0,x'],true,by simp [L],(hLt _ _).mpr (by change env 0<x'.eval env; omega)⟩
          · refine ⟨lt,[y',x'.succ],false,by simp [S],?_⟩
            change truth lt [y'.eval env,x'.succ.eval env]=false
            rw [NTerm.succ,NTerm.eval_add]
            cases h : truth lt [y'.eval env,x'.eval env+1]
            · rfl
            · exact False.elim (hs ((hLt _ _).mp h))
        · refine ⟨lt,[.var 0,y'],false,by simp [E],?_⟩
          change truth lt [env 0,y'.eval env]=false
          cases h : truth lt [env 0,y'.eval env]
          · rfl
          · exact False.elim (he ((hLt _ _).mp h))
    exact .weaken (by simp [Sequent.Sub,Γ]) d
  · have d := beforeFormulaPoint (B:=B) (truth:=truth) lt F.shiftParams x' (.var 0)
    rw [Formula.shiftParams_at_var] at d
    exact .weaken (by simp [Sequent.Sub,Γ,L,G,Formula.neg]) d

def StrongStep (B : Bank) (truth : Nat→List Nat→Bool) (lt : Nat)
    (F : Formula) (Γ : Sequent) : Type :=
  ∀ k x, StandardProof B truth ((shiftFamily k F).at x::
    (beforeFormula lt (shiftFamily k F) x).neg::shiftContext k Γ)

/-- Strong numerical induction with arbitrary full-language parameter
formulas. The only arithmetic premise is the exact strict order
interpretation; the only induction rule is ordinary finite source ind. -/
def directStrongInduction (lt : Nat) (F : Formula) (Γ : Sequent)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (d : StrongStep B truth lt F Γ) (t : NTerm) :
    StandardProof B truth (F.at t::Γ) := by
  let G := beforeTemplate lt F
  have base : StandardProof B truth (G.at (.num 0)::Γ) := by
    rw [beforeTemplateAt]
    exact .weaken (by simp [Sequent.Sub] <;> grind) (beforeZero lt F hLt)
  have step : StandardProof B truth (G.neg::G.shiftParams.at (NTerm.var 0).succ::shiftContext 1 Γ) := by
    rw [beforeTemplateShift, beforeTemplateAt]
    let Δ := [G.neg] ++ shiftContext 1 Γ
    have dₛ : StandardProof B truth (beforeFormula lt F.shiftParams (NTerm.var 0).succ::Δ) := by
      unfold beforeFormula
      apply StandardProof.all _ _
      apply mergeDisj
      -- Under the child binder x = variable 1, y = variable 0.
      have eG : G.neg.rename Nat.succ=(beforeFormula lt (shiftFamily 2 F) (.var 1)).neg := by
        rw [Formula.neg_rename]
        unfold G beforeTemplate
        rw [beforeFormulaRename]
        rfl
      rw [List.map_append]
      simp only [List.map_cons,List.map_nil,eG]
      let E := Formula.arith lt [.var 0,.shifted 1 0] false
      let H := (beforeFormula lt (shiftFamily 2 F) (.var 1)).neg
      let Φ := (shiftFamily 2 F).at (.var 0)
      let Ψ := beforeFormula lt (shiftFamily 2 F) (.var 0)
      have eF : Φ=F.shiftParams := Formula.shiftParams_at_var F.shiftParams
      rw [←eF]
      let Γ' := Φ::E::H::shiftContext 2 Γ
      change StandardProof B truth Γ'
      apply StandardProof.cut Γ' Ψ
      · exact .weaken (by simp [Sequent.Sub,Γ',Ψ,H,E,NTerm.succ,NTerm.add])
          (beforeTransfer (B:=B) (truth:=truth) lt (shiftFamily 2 F) hLt (.var 1) (.var 0))
      · have s := d 2 (.var 0)
        exact .weaken (by simp [Sequent.Sub,Γ',Φ,Ψ] <;> grind) s
    exact .weaken (by simp [Sequent.Sub,Δ,shiftContext] <;> grind) dₛ
  have noFailure : StandardProof B truth (G.inductionFailure.neg::Γ) := by
    unfold Formula.inductionFailure
    simp only [Formula.neg,Formula.neg_neg]
    apply StandardProof.all _ _
    exact mergeDisj _ _ _ (step.weaken (by simp [Sequent.Sub,shiftContext] <;> grind))
  have g : StandardProof B truth (G.at t::Γ) := by
    apply StandardProof.cut _ G.inductionFailure
    · apply StandardProof.cut _ (G.at (.num 0))
      · exact .weaken (by simp [Sequent.Sub] <;> grind) base
      · exact .weaken (by simp [Sequent.Sub] <;> grind) (.ind G t)
    · exact .weaken (by simp [Sequent.Sub] <;> grind) noFailure
  apply StandardProof.cut _ (beforeFormula lt F t)
  · rw [beforeTemplateAt] at g
    exact .weaken (by simp [Sequent.Sub] <;> grind) g
  · exact .weaken (by simp [Sequent.Sub,shiftFamily,shiftContext] <;> grind) (d 0 t)

#print axioms directStrongInduction
#print axioms beforeFormulaPoint
#print axioms beforeTransfer
end ParameterFreeReaders.Buchholz.ID.ND
