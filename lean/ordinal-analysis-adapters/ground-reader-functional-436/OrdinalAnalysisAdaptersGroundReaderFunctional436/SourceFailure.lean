import OrdinalAnalysisAdaptersGroundReaderFunctional436.SourceContext
/-! Logical reduction of actual checked WO certificates to a three-number
existential counteredge over a free total single-valued graph. This is
literal source derivability; no interpretation or proof search. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Ground.RelativeFrontend
open L2Logic L2Logic.L2 L2Logic.RCA0 L2Logic.CodedOmega
open L2Logic.ACA0.PRWellFoundedness Aperture.Bridge LogicCommon.Hilbert
open PALogic.Spec.PA (Term)

def failureBody (less : Form) : Form :=
  .and (g 0 1) (.and gNext (.neg less))
def failureFormula (less : Form) : Form :=
  .ex0 0 (.ex0 1 (.ex0 2 (failureBody less)))

theorem relScope (p : PR 2) : ∀ x∈(rel p (.var 2) (.var 1)).freeNumVars, x=1 ∨ x=2 := by
  intro x hx
  by_cases h : x=1 ∨ x=2
  · exact h
  · exfalso
    apply L2Logic.ACA0.Context.graphFreeFresh (L2Logic.ACA0.Context.compileScope p)
      (pairTerms (.var 2) (.var 1)) (.num 1) x
    · intro i
      have h1 : x≠1 := fun e=>h (.inl e)
      have h2 : x≠2 := fun e=>h (.inr e)
      refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun z=>Fin.elim0 z) i) i
      · simpa [pairTerms,Term.vars] using h2
      · change x∉(Term.var 1).vars
        simpa [Term.vars] using h1
    · simp [Term.num,Term.vars]
    · exact hx

theorem failureClosed (less : Form)
    (scope : ∀ x∈less.freeNumVars,x=1 ∨ x=2) :
    (failureFormula less).freeNumVars=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  simp [failureFormula,failureBody,g,gNext,graphMember,pairFormula,Form.ex0,
    Form.and,Form.freeNumVars,Term.vars] at hj
  rcases hj with ⟨mem,_,_,_⟩
  have h:=scope j mem
  omega

private theorem ctxClosed (less : Form)
    (scope : ∀ x∈less.freeNumVars,x=1 ∨ x=2) :
    ∀ j f, f∈[totalGraph,singleGraph,.neg (failureFormula less)] → j∉f.freeNumVars := by
  intro j f h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · simp [totalGraph,g,graphMember,pairFormula,Form.ex0,Form.and,Form.freeNumVars,Term.vars]
  · simp [singleGraph,g,graphMember,pairFormula,Form.ex0,Form.and,Form.freeNumVars,Term.vars]
  · simp [Form.freeNumVars,failureClosed less scope]

theorem failureDerives (wkl : Bool) (less : Form)
    (scope : ∀ x∈less.freeNumVars,x=1 ∨ x=2)
    (proof : Derives wkl (wellOrderFormula (.eq .zero .zero) less)) :
    Derives wkl (.all1 0 (.imp totalGraph (.imp singleGraph (failureFormula less)))) := by
  apply Derives.gen1
  change D wkl [] (.imp totalGraph (.imp singleGraph (failureFormula less)))
  apply introImp
  apply introImp
  apply byContra
  let Γ := [totalGraph,singleGraph,.neg (failureFormula less)]
  change D wkl Γ (.neg (.eq .zero .zero))
  have desc : D wkl Γ (descendingGraph less) := by
    change D wkl Γ (.all0 0 (.all0 1 (.all0 2 (.imp (g 0 1) (.imp gNext less)))))
    apply gen0 _ (ctxClosed less scope 0)
    apply gen0 _ (ctxClosed less scope 1)
    apply gen0 _ (ctxClosed less scope 2)
    apply introImp
    apply introImp
    apply byContra
    let Δ := Γ++[g 0 1]++[gNext]++[.neg less]
    change D wkl Δ (.neg (.eq .zero .zero))
    have body : D wkl Δ (failureBody less) :=
      pair (hyp (by simp [Δ])) (pair (hyp (by simp [Δ])) (hyp (by simp [Δ])))
    have h : D wkl Δ (failureFormula less) := ex0Self 0 (ex0Self 1 (ex0Self 2 body))
    let H := under wkl Δ
    have nf : D wkl Δ (.neg (failureFormula less)) := hyp (by simp [Δ,Γ])
    exact H.mp (H.mp (H.ex_falso _ _) nf) h
  have legal : D wkl Γ (legalGraph (.eq .zero .zero)) := by
    change D wkl Γ (.all0 0 (.all0 1 (.imp (g 0 1) (.eq .zero .zero))))
    apply gen0 _ (ctxClosed less scope 0)
    apply gen0 _ (ctxClosed less scope 1)
    apply introImp
    exact eqZero
  have bad : D wkl Γ (badGraph (.eq .zero .zero) less) :=
    pair (hyp (by simp [Γ])) (pair (hyp (by simp [Γ])) (pair legal desc))
  have nobad : D wkl Γ (.neg (badGraph (.eq .zero .zero) less)) :=
    all1Self (lift proof)
  let H := under wkl Γ
  exact H.mp (H.mp (H.ex_falso _ _) nobad) bad

theorem checkedFailure (wkl : Bool) (p : PR 2) (c : ACA0.Certificate)
    (ok : Ground.Source.check wkl (p,c)=true) :
    Derives wkl (.all1 0 (.imp totalGraph (.imp singleGraph
      (failureFormula (rel p (.var 2) (.var 1)))))) := by
  apply failureDerives wkl _ (relScope p)
  exact RCA0.acceptsSound ((Ground.Source.exact wkl (p,c)).mp ok)

#print axioms checkedFailure
end Ground.RelativeFrontend
