import OrdinalAnalysisAdaptersPASchematic436.SchemaDerives
import OrdinalAnalysisAdaptersPAModel436.PAFixedInstantiation
import OrdinalAnalysisAdaptersPAModel436.PAModelGuards
import OrdinalAnalysisAdaptersPAModel436.PAModelSubCompose

/-! PR translation of a fixed finite schematic formula into the
original canonical PA syntax. The input is an arbitrary valid model
formula A, with distinguished free variable 0. All original source
variables are shifted above the entire input raw code, so every
variable and binder of A is in the disjoint low namespace. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
abbrev NTerm := PALogic.Spec.PA.Term
abbrev Form := L2Logic.L2.Form

def offset : PR 1 := inc (raw (.proj 0))
def shifted (x : Nat) : PR 1 := Aperture.Code.add offset (constant x)
def term : NTerm → PR 1
  | .var x => mkVar (shifted x)
  | .zero => mkZero
  | .succ t => mkSucc (term t)
  | .add t u => mkAdd (term t) (term u)
  | .mul t u => mkMul (term t) (term u)
def formula : Form → PR 1
  | .eq t u => mkEq (term t) (term u)
  | .lt t u => mkLt (term t) (term u)
  | .mem t _ => mkSubst (.proj 0) (constant 0) (term t)
  | .imp p q => mkImp (formula p) (formula q)
  | .neg p => mkNeg (formula p)
  | .all0 x p => mkAll (shifted x) (formula p)
  | .all1 _ p => formula p

abbrev ev (v : Fin 1→M) (p : PR 1) := Aperture.PRA.eval p v
abbrev rawTerm (v : Fin 1→M) (t : NTerm) := G (ev v (term t))
abbrev rawForm (v : Fin 1→M) (p : Form) := G (ev v (formula p))
abbrev varName (v : Fin 1→M) (x : Nat) := ev v (shifted x)
abbrev cutName (v : Fin 1→M) := ev v offset

theorem offsetEval (v : Fin 1→M) : cutName v=S (G (v 0)) := by
  change Aperture.PRA.eval offset v = _
  rw [offset,incE,rawModel,Equations.proj]
theorem shiftedEval (v : Fin 1→M) (x : Nat) : varName v x=cutName v ⊕ₚ lit x := by
  change Aperture.PRA.eval (shifted x) v = _
  rw [shifted,addE,constE]
theorem offsetLe (v : Fin 1→M) (x : Nat) : cutName v≤ₚ varName v x := by
  rw [shiftedEval];exact leParts _ _
theorem lowLtOffset (v : Fin 1→M) : G (v 0)<ₚ cutName v := by
  rw [offsetEval];exact leR _
theorem lowLtShift (v : Fin 1→M) (x : Nat) : G (v 0)<ₚ varName v x :=
  leTrans (lowLtOffset v) (offsetLe v x)
theorem shiftedInjective (v : Fin 1→M) (x y : Nat) (h : varName v x=varName v y) : x=y := by
  rw [shiftedEval,shiftedEval] at h
  have hh := congrArg (fun z=>z⊖ₚ cutName v) h
  rw [cancelLeft,cancelLeft] at hh
  exact litInjective _ _ hh

theorem termValid (v : Fin 1→M) (t : NTerm) : VTerm (ev v (term t)) := by
  induction t with
  | var => exact validVar _ _
  | zero => exact validZero _
  | succ _ ih => exact validSucc _ _ ih
  | add _ _ ih jh => exact validAdd _ _ _ ih jh
  | mul _ _ ih jh => exact validMul _ _ _ ih jh

theorem termRawValid (v : Fin 1→M) (t : NTerm) :
    at1 termHeightPR (rawTerm v t)≠Z := ((vTermIff _).mp (termValid v t)).2

theorem formulaValid (v : Fin 1→M) (h : VForm (v 0)) (p : Form) :
    VForm (ev v (formula p)) := by
  induction p with
  | eq => exact validEq _ _ _ (termValid _ _) (termValid _ _)
  | lt => exact validLt _ _ _ (termValid _ _) (termValid _ _)
  | mem t X =>
    apply validSubst _ _ _ _
    · rw [Equations.proj]; exact h
    · exact termValid _ _
  | imp _ _ ih jh => exact validImp _ _ _ ih jh
  | neg _ ih => exact validNeg _ _ ih
  | all0 _ _ ih => exact validAll _ _ _ ih
  | all1 _ _ ih => exact ih

theorem termRawVar (v : Fin 1→M) (x : Nat) :
    rawTerm v (.var x)=pairN Z (varName v x) := by
  change G (Aperture.PRA.eval (term (.var x)) v) = _
  rw [term,rawVar] <;> rfl
theorem termRawZero (v : Fin 1→M) : rawTerm v .zero=pairN (lit 1) Z := by
  change G (Aperture.PRA.eval (term .zero) v) = _
  rw [term,rawZero] <;> rfl
theorem termRawSucc (v : Fin 1→M) (t : NTerm) :
    rawTerm v (.succ t)=pairN (lit 2) (rawTerm v t) := by
  change G (Aperture.PRA.eval (term (.succ t)) v) = _
  rw [term,rawSucc] <;> rfl
theorem termRawAdd (v : Fin 1→M) (t u : NTerm) :
    rawTerm v (.add t u)=pairN (lit 3) (pairN (rawTerm v t) (rawTerm v u)) := by
  change G (Aperture.PRA.eval (term (.add t u)) v) = _
  rw [term,rawAdd] <;> rfl
theorem termRawMul (v : Fin 1→M) (t u : NTerm) :
    rawTerm v (.mul t u)=pairN (lit 4) (pairN (rawTerm v t) (rawTerm v u)) := by
  change G (Aperture.PRA.eval (term (.mul t u)) v) = _
  rw [term,rawMul] <;> rfl

theorem termLowFree (v : Fin 1→M) (t : NTerm) (y : M) (hy : y<ₚ cutName v) :
    at2 varPR (rawTerm v t) y=Z := by
  induction t with
  | var x =>
    rw [termRawVar,varVar,ite_eq_right (ltNe (leTrans hy (offsetLe v x)))]
  | zero => rw [termRawZero,varZero]
  | succ t ih => rw [termRawSucc,varSucc,ih]
  | add t u ih jh => rw [termRawAdd,varBinary 3 _ _ _ (Or.inl rfl),ih,jh,condZ]
  | mul t u ih jh => rw [termRawMul,varBinary 4 _ _ _ (Or.inr rfl),ih,jh,condZ]

theorem termFree (v : Fin 1→M) (t : NTerm) (x : Nat) (h : x∉t.vars) :
    at2 varPR (rawTerm v t) (varName v x)=Z := by
  induction t with
  | var y =>
    rw [termRawVar,varVar,ite_eq_right]
    intro e
    apply h
    simp [PALogic.Spec.PA.Term.vars,shiftedInjective v x y e]
  | zero => rw [termRawZero,varZero]
  | succ t ih => rw [termRawSucc,varSucc,ih h]
  | add t u ih jh =>
    rw [termRawAdd,varBinary 3 _ _ _ (Or.inl rfl),
      ih (fun e=>h (List.mem_append_left _ e)),jh (fun e=>h (List.mem_append_right _ e)),condZ]
  | mul t u ih jh =>
    rw [termRawMul,varBinary 4 _ _ _ (Or.inr rfl),
      ih (fun e=>h (List.mem_append_left _ e)),jh (fun e=>h (List.mem_append_right _ e)),condZ]

theorem termSubstitution (v : Fin 1→M) (t u : NTerm) (x : Nat) :
    at2 termSubPR (rawTerm v t) (pairN (varName v x) (rawTerm v u)) =
      rawTerm v (t.subst x u) := by
  induction t with
  | var y =>
    rw [termRawVar,subVar,PALogic.Spec.PA.Term.subst]
    by_cases e : y=x
    · subst y
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (fun h=>e (shiftedInjective v x y h).symm),ite_eq_right e,termRawVar]
  | zero => rw [termRawZero,PALogic.Spec.PA.NumericSyntax.Model.subZero]; exact (termRawZero v).symm
  | succ t ih => rw [termRawSucc,subSucc,ih]; exact (termRawSucc v _).symm
  | add t a ih jh => rw [termRawAdd,subBinary 3 _ _ _ (Or.inl rfl),ih,jh]; exact (termRawAdd v _ _).symm
  | mul t a ih jh => rw [termRawMul,subBinary 4 _ _ _ (Or.inr rfl),ih,jh]; exact (termRawMul v _ _).symm

theorem formRawEq (v : Fin 1→M) (t u : NTerm) :
    rawForm v (.eq t u)=pairN (lit 0) (pairN (rawTerm v t) (rawTerm v u)) := by
  change G (Aperture.PRA.eval (formula (.eq t u)) v) = _
  rw [formula,rawEq] <;> rfl
theorem formRawLt (v : Fin 1→M) (t u : NTerm) :
    rawForm v (.lt t u)=pairN (lit 1) (pairN (rawTerm v t) (rawTerm v u)) := by
  change G (Aperture.PRA.eval (formula (.lt t u)) v) = _
  rw [formula,rawLt] <;> rfl
theorem formRawImp (v : Fin 1→M) (p q : Form) :
    rawForm v (.imp p q)=pairN (lit 3) (pairN (rawForm v p) (rawForm v q)) := by
  change G (Aperture.PRA.eval (formula (.imp p q)) v) = _
  rw [formula,rawImp] <;> rfl
theorem formRawNeg (v : Fin 1→M) (p : Form) :
    rawForm v (.neg p)=pairN (lit 4) (rawForm v p) := by
  change G (Aperture.PRA.eval (formula (.neg p)) v) = _
  rw [formula,rawNeg] <;> rfl
theorem formRawAll (v : Fin 1→M) (x : Nat) (p : Form) :
    rawForm v (.all0 x p)=pairN (lit 5) (pairN (varName v x) (rawForm v p)) := by
  change G (Aperture.PRA.eval (formula (.all0 x p)) v) = _
  rw [formula,rawAll] <;> rfl
theorem formRawMem (v : Fin 1→M) (t : NTerm) (X : Nat) :
    rawForm v (.mem t X)=at2 formSubPR (G (v 0)) (pairN Z (rawTerm v t)) := by
  change G (Aperture.PRA.eval (formula (.mem t X)) v) = _
  rw [formula,rawSubst,Equations.proj,constE] <;> rfl

theorem formSubstitution (v : Fin 1→M) (h : VForm (v 0)) (p : Form) (x : Nat) (u : NTerm) :
    at2 formSubPR (rawForm v p) (pairN (varName v x) (rawTerm v u)) =
      rawForm v (p.subst0 x u) := by
  induction p with
  | eq t a =>
    rw [formRawEq,subAtom 0 _ _ _ (Or.inl rfl),termSubstitution,termSubstitution]
    exact (formRawEq v _ _).symm
  | lt t a =>
    rw [formRawLt,subAtom 1 _ _ _ (Or.inr rfl),termSubstitution,termSubstitution]
    exact (formRawLt v _ _).symm
  | mem t X =>
    rw [formRawMem,formComposeAbove Z (rawTerm v t) (varName v x) (rawTerm v u) _
      (lowLtShift v x) ((vFormIff _).mp h).2,termSubstitution]
    exact (formRawMem v _ _).symm
  | imp p q ih jh => rw [formRawImp,subImp,ih,jh]; exact (formRawImp v _ _).symm
  | neg p ih => rw [formRawNeg,subNeg,ih]; exact (formRawNeg v _).symm
  | all0 y p ih =>
    rw [formRawAll,subAll,L2Logic.L2.Form.subst0]
    by_cases e : y=x
    · subst y; rw [ite_eq_left rfl,ite_eq_left rfl,formRawAll]
    · rw [ite_eq_right (fun h=>e (shiftedInjective v x y h).symm),ite_eq_right e,ih,formRawAll]
  | all1 X p ih => exact ih

theorem formFree (v : Fin 1→M) (h : VForm (v 0)) (p : Form) (x : Nat)
    (hf : x∉p.freeNumVars) : at2 freePR (rawForm v p) (varName v x)=Z := by
  induction p with
  | eq t u =>
    rw [formRawEq,freeAtom 0 _ _ _ (Or.inl rfl),termFree v t x (fun e=>hf (List.mem_append_left _ e)),
      termFree v u x (fun e=>hf (List.mem_append_right _ e)),condZ]
  | lt t u =>
    rw [formRawLt,freeAtom 1 _ _ _ (Or.inr rfl),termFree v t x (fun e=>hf (List.mem_append_left _ e)),
      termFree v u x (fun e=>hf (List.mem_append_right _ e)),condZ]
  | mem t X =>
    rw [formRawMem]
    exact formFreeAfterSub Z (rawTerm v t) (varName v x) (termFree v t x hf) _
      (lowLtShift v x) ((vFormIff _).mp h).2
  | imp p q ih jh =>
    rw [formRawImp,freeImp,ih (fun e=>hf (List.mem_append_left _ e)),
      jh (fun e=>hf (List.mem_append_right _ e)),condZ]
  | neg p ih => rw [formRawNeg,freeNeg,ih hf]
  | all0 y p ih =>
    rw [formRawAll,freeAll]
    by_cases e : x=y
    · subst y; rw [ite_eq_left rfl]
    · rw [ite_eq_right (fun h=>e (shiftedInjective v x y h))]
      apply ih
      intro hp
      apply hf
      simp [L2Logic.L2.Form.freeNumVars,hp,e]
  | all1 X p ih => exact ih hf

theorem formSafe (v : Fin 1→M) (h : VForm (v 0)) (p : Form) (x : Nat) (u : NTerm)
    (hs : L2Logic.L2.SafeSubst0 x u p) :
    at2 safePR (rawForm v p) (pairN (varName v x) (rawTerm v u)) = O := by
  induction p with
  | eq t a => rw [formRawEq,safeAtom 0 _ _ _ (Or.inl rfl)];rfl
  | lt t a => rw [formRawLt,safeAtom 1 _ _ _ (Or.inr rfl)];rfl
  | mem t X =>
    rw [formRawMem]
    exact safeAfterSub (cutName v) Z (rawTerm v t) (varName v x) (rawTerm v u)
      (fun y hy=>termLowFree v u y hy) _ (lowLtOffset v) ((vFormIff _).mp h).2
  | imp p q ih jh =>
    rw [formRawImp,safeImp,ih hs.1,jh hs.2,condNZ (show O≠(Z:M) from Equations.nz _)]
  | neg p ih => rw [formRawNeg,safeNeg,ih hs]
  | all0 y p ih =>
    rw [formRawAll,safeAll]
    rcases hs with e | ⟨hn,hs⟩
    · subst y; rw [ite_eq_left rfl];rfl
    · by_cases e : x=y
      · subst y;rw [ite_eq_left rfl];rfl
      · rw [ite_eq_right (fun h=>e (shiftedInjective v x y h)),termFree v u y hn,condZ,condS,ih hs]
  | all1 X p ih => exact ih hs

/-- All set indices denote the same unary predicate; their substitution
does not change the instantiated numeric formula. -/
theorem setSubstitution (X Y : Nat) (p : Form) :
    formula (p.subst1 X Y) = formula p := by
  induction p with
  | eq | lt | mem => rfl
  | imp p q ih jh => simp [L2Logic.L2.Form.subst1,formula,ih,jh]
  | neg p ih => simp [L2Logic.L2.Form.subst1,formula,ih]
  | all0 x p ih => simp [L2Logic.L2.Form.subst1,formula,ih]
  | all1 z p ih =>
    by_cases e : z=X <;> simp [L2Logic.L2.Form.subst1,e,formula,ih]

#print axioms formulaValid
#print axioms termSubstitution
#print axioms formSubstitution
#print axioms formFree
#print axioms formSafe
#print axioms setSubstitution
end PALogic.Schematic.Numeric
