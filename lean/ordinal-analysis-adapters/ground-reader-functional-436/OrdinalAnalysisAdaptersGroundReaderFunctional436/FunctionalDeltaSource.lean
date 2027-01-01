import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaContext
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2

def deltaTheorem {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q) :
    SequentCode Γ [] (.imp (.all0 x (.iff p q)) (deltaGoal x X p)) :=
  let A:=Form.all0 x (.iff p q)
  let B:=deltaFor x q p
  let F:=deltaFor x p q
  let base:SequentCode Γ [] (.imp B (.imp F (deltaGoal x X p))) := (deltaContextCode e x X hp hq).impI.impI
  let base':SequentCode Γ [A] (.imp B (.imp F (deltaGoal x X p))) :=
    base.weaken e (fun _ h=>False.elim (List.not_mem_nil h))
  let b:SequentCode Γ [A] B:=allAndRightCode e x (.imp p q) (.imp q p)
  let a:SequentCode Γ [A] F:=allAndLeftCode e x (.imp p q) (.imp q p)
  (SequentCode.impE e (SequentCode.impE e base' b) a).impI

theorem deltaTheorem_valid {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q)
    (fp : X∉p.freeSetVars) (fq : X∉q.freeSetVars) :
    (deltaTheorem e x X hp hq).Valid e := by
  unfold deltaTheorem
  apply SequentCode.impI_valid
  apply SequentCode.impE_valid
  · apply SequentCode.impE_valid
    · apply SequentCode.weaken_valid
      apply SequentCode.impI_valid
      apply SequentCode.impI_valid
      exact deltaContextCode_valid e x X hp hq fp fq
    · exact allAndRightCode_valid e x (.imp p q) (.imp q p)
  · exact allAndLeftCode_valid e x (.imp p q) (.imp q p)

def deltaInfo (p : Form) (h : RCA0.DeltaAxiom p) : {d : RCA0.DeltaData // d.Valid ∧ d.formula=p} :=
  match hh:RCA0.readDelta p with
  | none=>False.elim (by
    obtain ⟨d,_,rfl⟩:=h
    rw [RCA0.readDeltaFormula] at hh
    cases hh)
  | some d=>⟨d,by
    obtain ⟨z,hz,rfl⟩:=h
    rw [RCA0.readDeltaFormula] at hh
    cases hh
    exact ⟨hz,rfl⟩⟩

def castSequent {Γ ps p q} (h : p=q) (t : SequentCode Γ ps p) : SequentCode Γ ps q := h ▸ t
theorem castSequent_valid {Γ ps p q} (h : p=q) (t : SequentCode Γ ps p) (e : Env Γ) :
    t.Valid e→(castSequent h t).Valid e := by cases h; exact id

def deltaCode {Γ} (e : Env Γ) (p : Form) (h : RCA0.DeltaAxiom p) : SequentCode Γ [] p :=
  let d:=deltaInfo p h
  castSequent d.property.2 (deltaTheorem e d.val.x d.val.X d.property.1.1.1.1 d.property.1.1.1.2)

theorem deltaCode_valid {Γ} (e : Env Γ) (p : Form) (h : RCA0.DeltaAxiom p) : (deltaCode e p h).Valid e := by
  let d:=deltaInfo p h
  have ok:=deltaTheorem_valid e d.val.x d.val.X d.property.1.1.1.1 d.property.1.1.1.2
    d.property.1.1.2 d.property.1.2
  exact castSequent_valid d.property.2 _ e ok

def actualRCAExtra : ExtraCompiler false := fun _ e p h=>deltaCode e p (h.resolve_right (by simp))
theorem actualRCAExtraSound : ExtraSound actualRCAExtra := fun _ e p h=>deltaCode_valid e p (h.resolve_right (by simp))

def actualRCALeaves := sourceLeaves false actualInductionCompiler actualRCAExtra
theorem actualRCALeavesSound : LeafSound actualRCALeaves :=
  sourceLeaves_sound false actualInductionCompiler actualRCAExtra actualInductionSound actualRCAExtraSound

def actualRCACode (c : ACA0.Certificate) (p : Form) (h : RCA0.check false c p=true)
    (Γ : List Ty) (e : Env Γ) : SequentCode Γ [] p :=
  checkedSource false actualRCALeaves c p h Γ e

theorem actualRCACode_valid (c : ACA0.Certificate) (p : Form) (h : RCA0.check false c p=true)
    (Γ : List Ty) (e : Env Γ) : (actualRCACode c p h Γ e).Valid e :=
  checkedSource_valid false actualRCALeaves actualRCALeavesSound c p h Γ e

#print axioms deltaCode_valid
#print axioms actualRCACode
#print axioms actualRCACode_valid
end Ground.Elementary.Functional
