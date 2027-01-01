import ArithmeticHenkin.DefinableNumericGraph
import ArithmeticHenkin.FirstOrderModelAxioms

/-! Actual PA graph readback in every arithmetic valuation and every
set assignment. Fresh numerical names permit using the same fixed
LogicalDiagram regardless of the ambient valuation. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.ACA0.ArithmeticHenkin L2Logic.ACA0.FirstOrder
open PALogic.Spec.PA (Term)
open PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {M : Type} {A : Arithmetic M} {P Q : M→Prop}

theorem ofPASetIndependent (p : PALogic.Spec.PA.Form) (a : NEnv M) (s t : SEnv A P Q) :
    holds A (ofPA p) a s ↔ holds A (ofPA p) a t := by
  induction p generalizing a with
  | eq | lt=>rfl
  | imp p q ih jh=>simp only [ofPA,holds,ih,jh]
  | neg p ih=>simp only [ofPA,holds,ih]
  | all x p ih=>simp only [ofPA,holds];exact forall_congr' (fun _=>ih _)

noncomputable section
variable (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : ∀ (v : M) (F : List Nat),∃ i,i∉F ∧ a i=v)

theorem numericGraphRead {k : Nat} (p : PR k) (ts : Fin k→Term) (t : Term)
    (ρ : NEnv M) (sets : SEnv A P Q) :
    holds A (graph p ts t) ρ sets ↔
      numericEval H a s na p (fun i=>termEval A ρ (ts i))=termEval A ρ t := by
  let F := t.vars ++ (List.ofFn ts).flatMap Term.vars
  let N := freshVar F
  let us : Fin k→Term := fun i=>.var (nameAbove a na (termEval A ρ (ts i)) N)
  let u : Term := .var (nameAbove a na (termEval A ρ t) N)
  let η : NEnv M := fun j=>if j∈F then ρ j else a j
  have hg : ∀ j∈(graph p ts t).freeNumVars,j∈F := by
    intro j hj
    rcases compileScope p ts t j hj with h|⟨i,h⟩
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩)
  have he : holds A (graph p ts t) ρ sets ↔ holds A (graph p ts t) η sets := by
    apply holdsAgree
    intro j hj
    simp [η,hg j hj]
  have hArgs (i : Fin k) : termEval A η (ts i)=termEval A ρ (ts i) := by
    apply evalAgree
    intro j hj
    have hh : j∈F := List.mem_append_right _ (List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,hj⟩)
    simp [η,hh]
  have hOut : termEval A η t=termEval A ρ t := by
    apply evalAgree
    intro j hj
    have hh : j∈F := List.mem_append_left _ hj
    simp [η,hh]
  have nameFresh (v : M) : nameAbove a na v N ∉ F := by
    intro h
    have e := le_maxVar h
    have hN := nameAboveIndex a na v N
    change maxVar F+1≤nameAbove a na v N at hN
    omega
  have hUS (i : Fin k) : termEval A η (us i)=termEval A ρ (ts i) := by
    change η (nameAbove a na (termEval A ρ (ts i)) N)=_
    rw [show η (nameAbove a na (termEval A ρ (ts i)) N)=
      a (nameAbove a na (termEval A ρ (ts i)) N) from by simp [η,nameFresh]]
    exact nameAboveValue a na _ _
  have hU : termEval A η u=termEval A ρ t := by
    change η (nameAbove a na (termEval A ρ t) N)=_
    simp [η,nameFresh,nameAboveValue a na]
  have hc := graphValuesCongr H p ts us t u η sets
    (fun i=>(hArgs i).trans (hUS i).symm) (hOut.trans hU.symm)
  have hf : ∀ j∈(graph p us u).freeNumVars,j∉F := by
    intro j hj
    rcases compileScope p us u j hj with h|⟨i,h⟩
    · have e : j=nameAbove a na (termEval A ρ t) N := by simpa [u,Term.vars] using h
      rw [e]
      exact nameFresh _
    · have e : j=nameAbove a na (termEval A ρ (ts i)) N := by simpa [us,Term.vars] using h
      rw [e]
      exact nameFresh _
  have hfixed : holds A (graph p us u) η sets ↔ holds A (graph p us u) a sets :=
    holdsAgree A _ _ _ sets (fun j hj=>by simp [η,hf j hj])
  have hset : holds A (graph p us u) a sets ↔ holds A (graph p us u) a s :=
    ofPASetIndependent _ _ _ _
  have hval := numericEvalGraph H a s na p us u
  have hUS' : (fun i=>termEval A a (us i))=fun i=>termEval A ρ (ts i) := funext (fun _=>nameAboveValue a na _ _)
  have hU' : termEval A a u=termEval A ρ t := nameAboveValue a na _ _
  rw [hUS',hU'] at hval
  exact he.trans (hc.trans (hfixed.trans (hset.trans hval.symm)))

#print axioms numericGraphRead
end
end L2Logic.ACA0.DefinableSets
