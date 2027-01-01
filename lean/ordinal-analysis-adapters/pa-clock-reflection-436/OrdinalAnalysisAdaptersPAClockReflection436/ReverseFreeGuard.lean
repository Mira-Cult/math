import OrdinalAnalysisAdaptersPAClockReflection436.ReverseGraphStop
import PALogic.NumericCheck.ReflectionInputPR

/-! Arithmetically verify the original dynamic free-variable scan after
numeral substitution. Validity and capture are not delegated to a host
free-variable list. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace OrdinalAnalysis.PAReflection.Reverse
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem termSubAbsent (x : Nat) (n y : M) (t : PALogic.Spec.PA.Term)
    (h : ∀ v∈t.vars,v≠x→y≠lit v) :
    at2 varPR (termSubM x n t) y=Z := by
  induction t with
  | var v =>
    rw [termSubM,termCode,literalPair,show (lit 0:M)=Z from rfl,subVar]
    by_cases xv : x=v
    · subst v;rw [ite_eq_left rfl,numeralNoVar]
    · rw [ite_eq_right (fun eq=>xv (litInjective _ _ eq)),varVar,ite_eq_right (h v (by simp [PALogic.Spec.PA.Term.vars]) (Ne.symm xv))]
  | zero=>rw [termSubM,termCode,literalPair,show (lit 0:M)=Z from rfl,PALogic.Spec.PA.NumericSyntax.Model.subZero,varZero]
  | succ t ih=>
    rw [termSubM,termCode,literalPair,subSucc,varSucc]
    exact ih (fun v hv ne=>h v (by simpa [PALogic.Spec.PA.Term.vars] using hv) ne)
  | add a b ih jh =>
    rw [termSubM,termCode,literalPair,literalPair,subBinary 3 _ _ _ (.inl rfl),varBinary 3 _ _ _ (.inl rfl)]
    change Aperture.PRA.cond (at2 varPR (termSubM x n a) y) (at2 varPR (termSubM x n b) y) (S Z)=Z
    rw [show at2 varPR (termSubM x n a) y=Z from ih (fun v hv ne=>h v (List.mem_append_left _ hv) ne)]
    rw [show at2 varPR (termSubM x n b) y=Z from jh (fun v hv ne=>h v (List.mem_append_right _ hv) ne),condZ]
  | mul a b ih jh =>
    rw [termSubM,termCode,literalPair,literalPair,subBinary 4 _ _ _ (.inr rfl),varBinary 4 _ _ _ (.inr rfl)]
    change Aperture.PRA.cond (at2 varPR (termSubM x n a) y) (at2 varPR (termSubM x n b) y) (S Z)=Z
    rw [show at2 varPR (termSubM x n a) y=Z from ih (fun v hv ne=>h v (List.mem_append_left _ hv) ne)]
    rw [show at2 varPR (termSubM x n b) y=Z from jh (fun v hv ne=>h v (List.mem_append_right _ hv) ne),condZ]

/-- Absent-variable test for a fixed original formula (the query variable
itself may be a nonstandard model number). -/
theorem fixedTermAbsent (t : PALogic.Spec.PA.Term) (y : M) (h : ∀ v∈t.vars,y≠lit v) :
    at2 varPR (lit (termCode t)) y=Z := by
  induction t with
  | var v=>rw [termCode,literalPair,show (lit 0:M)=Z from rfl,varVar,ite_eq_right (h v (by simp [PALogic.Spec.PA.Term.vars]))]
  | zero=>rw [termCode,literalPair,show (lit 0:M)=Z from rfl,varZero]
  | succ t ih=>rw [termCode,literalPair,varSucc];exact ih (fun v hv=>h v (by simpa [PALogic.Spec.PA.Term.vars] using hv))
  | add a b ih jh=>rw [termCode,literalPair,literalPair,varBinary 3 _ _ _ (.inl rfl),ih (fun v hv=>h v (List.mem_append_left _ hv)),jh (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | mul a b ih jh=>rw [termCode,literalPair,literalPair,varBinary 4 _ _ _ (.inr rfl),ih (fun v hv=>h v (List.mem_append_left _ hv)),jh (fun v hv=>h v (List.mem_append_right _ hv)),condZ]

theorem fixedFreeAbsent (p : Form) (y : M) (h : ∀ v∈p.freeVars,y≠lit v) :
    at2 freePR (lit (formCode p)) y=Z := by
  induction p with
  | eq t u=>rw [formCode,literalPair,literalPair,freeAtom 0 _ _ _ (.inl rfl),fixedTermAbsent _ _ (fun v hv=>h v (List.mem_append_left _ hv)),fixedTermAbsent _ _ (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | lt t u=>rw [formCode,literalPair,literalPair,freeAtom 1 _ _ _ (.inr rfl),fixedTermAbsent _ _ (fun v hv=>h v (List.mem_append_left _ hv)),fixedTermAbsent _ _ (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | imp p q ih jh=>rw [formCode,literalPair,literalPair,freeImp,ih (fun v hv=>h v (List.mem_append_left _ hv)),jh (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | neg p ih=>rw [formCode,literalPair,freeNeg];exact ih h
  | all z p ih=>
    rw [formCode,literalPair,literalPair,freeAll]
    by_cases eq : y=lit z
    · rw [ite_eq_left eq]
    · rw [ite_eq_right eq]
      apply ih
      intro v hv
      by_cases vz:v=z
      · subst v;exact eq
      · exact h v (List.mem_filter.mpr ⟨hv,by simpa using vz⟩)

theorem subFreeAbsent (x : Nat) (n y : M) (p : Form)
    (h : ∀ v∈p.freeVars,v≠x→y≠lit v) :
    at2 freePR (at2 formSubPR (lit (formCode p)) (pairN (lit x) (at1 numeralRaw n))) y=Z := by
  induction p with
  | eq t u =>
    rw [formCode,literalPair,literalPair,subAtom 0 _ _ _ (.inl rfl),freeAtom 0 _ _ _ (.inl rfl)]
    change Aperture.PRA.cond (at2 varPR (termSubM x n t) y) (at2 varPR (termSubM x n u) y) (S Z)=Z
    rw [show at2 varPR (termSubM x n t) y=Z from termSubAbsent x n y t (fun v hv=>h v (List.mem_append_left _ hv))]
    rw [show at2 varPR (termSubM x n u) y=Z from termSubAbsent x n y u (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | lt t u =>
    rw [formCode,literalPair,literalPair,subAtom 1 _ _ _ (.inr rfl),freeAtom 1 _ _ _ (.inr rfl)]
    change Aperture.PRA.cond (at2 varPR (termSubM x n t) y) (at2 varPR (termSubM x n u) y) (S Z)=Z
    rw [show at2 varPR (termSubM x n t) y=Z from termSubAbsent x n y t (fun v hv=>h v (List.mem_append_left _ hv))]
    rw [show at2 varPR (termSubM x n u) y=Z from termSubAbsent x n y u (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | imp p q ih jh =>
    rw [formCode,literalPair,literalPair,subImp,freeImp,ih (fun v hv=>h v (List.mem_append_left _ hv)),jh (fun v hv=>h v (List.mem_append_right _ hv)),condZ]
  | neg p ih=>rw [formCode,literalPair,subNeg,freeNeg];exact ih h
  | all z p ih =>
    rw [formCode,literalPair,literalPair,subAll]
    by_cases xz:x=z
    · rw [xz,ite_eq_left rfl,freeAll]
      by_cases yz : y=lit z
      · rw [ite_eq_left yz]
      · rw [ite_eq_right yz]
        apply fixedFreeAbsent
        intro v hv
        by_cases vz:v=z
        · subst v;exact yz
        · exact h v (List.mem_filter.mpr ⟨hv,by simpa using vz⟩) (fun vx=>vz (vx.trans xz))
    · rw [ite_eq_right (fun h=>xz (litInjective _ _ h)),freeAll]
      by_cases yz:y=lit z
      · rw [ite_eq_left yz]
      · rw [ite_eq_right yz]
        apply ih
        intro v hv vx
        by_cases vz:v=z
        · subst v;exact yz
        · exact h v (List.mem_filter.mpr ⟨hv,by simpa using vz⟩) vx

theorem freeLoopModel (f k : M) (h : ∀ i, ¬ i<ₚ lit 2 → at2 freePR f i=Z) :
    at2 freeOnlyLoop k f=O := by
  apply Model.induction (fun k=>at2 freeOnlyLoop k f=O) (by pra_matrix)
  · simp only [freeOnlyLoop,at2,Equations.recZ,constE];rfl
  · intro i ih
    unfold at2 freeOnlyLoop
    rw [Equations.recS,chooseE,Equations.proj]
    change cond (at2 freeOnlyLoop i f) _ _=O
    rw [ih,condNZ (show (O:M)≠Z from Equations.nz Z)]
    by_cases il:i<ₚ lit 2
    · rw [ltIfYes _ _ _ _ _ (by rw [Equations.proj,constE];exact il)]
      exact constE _ _
    · rw [ltIfNo _ _ _ _ _ (by rw [Equations.proj,constE];exact (leOrLt (lit 2) i).resolve_right il),chooseE,twoE,Equations.proj,Equations.proj]
      change cond (at2 freePR f i) _ _=O
      rw [h i il,condZ,constE];rfl

theorem graphFreeScope (v : Nat) (h : v∈graphTemplateB.freeVars) : v=1∨v=2 := by
  rcases compile_scope haltPredTwo graphArgs (.num 1) _ h with ho|⟨i,hi⟩
  · simp [PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars] at ho
  · revert hi
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>z.elim0) j) i
    all_goals intro hi
    · have h2 : v∈(PALogic.Spec.PA.Term.var 2).vars := hi
      exact .inr (by simpa [PALogic.Spec.PA.Term.vars] using h2)
    · have h1 : v∈(PALogic.Spec.PA.Term.var 1).vars := hi
      exact .inl (by simpa [PALogic.Spec.PA.Term.vars] using h1)

theorem freeGuardModel (n : M) : at1 (one freeOnlyPR (one second (.proj 0))) (at1 bodyProgramB n)=O := by
  unfold at1
  rw [oneE,oneE,Equations.proj,gE]
  change at1 freeOnlyPR (G (at1 bodyProgramB n))=O
  unfold bodyProgramB
  change at1 freeOnlyPR (G (Aperture.PRA.eval (canonF bodyRawProgramB) (push n Fin.elim0)))=O
  rw [canonFE]
  change at1 freeOnlyPR (G (canonFN (at1 bodyRawProgramB n)))=O
  unfold canonFN
  rw [sndPair]
  unfold freeOnlyPR at1
  rw [twoE,incE,Equations.proj]
  change at2 freeOnlyLoop (S (at1 bodyRawProgramB n)) (at1 bodyRawProgramB n)=O
  apply freeLoopModel
  intro i hi
  unfold bodyRawProgramB at1
  rw [twoE,constE,pairE,constE,oneE,Equations.proj]
  change at2 freePR (at2 formSubPR (lit (formCode graphTemplateB)) (pairN (lit 2) (at1 numeralRaw n))) i=Z
  apply subFreeAbsent
  intro v hv ne
  rcases graphFreeScope v hv with rfl|rfl
  · intro eq;rw [eq] at hi
    exact hi (leR _)
  · exact False.elim (ne rfl)

#print axioms freeGuardModel
end OrdinalAnalysis.PAReflection.Reverse
