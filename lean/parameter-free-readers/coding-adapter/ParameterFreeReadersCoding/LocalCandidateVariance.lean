import ParameterFreeReadersCoding.WitnessShapeNormal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def impliesTrans {A C D : Formula} (a : Derives B truth [A] C) (b : Derives B truth [C] D) :
    Derives B truth [A] D := useSequent [C] b (fun q h=>by
      have e:=List.mem_singleton.mp h; subst q; exact a)

def impliesContra {A C : Formula} (d : Derives B truth [A] C) :
    Derives B truth [C.neg] A.neg := by
  change StandardProof B truth [C,A.neg] at d
  change StandardProof B truth (A.neg::[C.neg].map Formula.neg)
  simp only [List.map_cons,List.map_nil,Formula.neg_neg]
  exact StandardProof.weaken (by intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢; exact h.symm) d

def InstImp (B : Bank) (truth : Nat→List Nat→Bool) (A C : Formula) : Type :=
  ∀ v ρ,Derives B truth [inst A v ρ] (inst C v ρ)

def instImpRefl (A : Formula) : InstImp B truth A A := fun _ _=>hyp List.mem_cons_self

def goodContra (s : RuntimeSymbols) {A C : Formula} (d : InstImp B truth A C) :
    InstImp B truth (good s C) (good s A) := by
  intro v ρ
  rw [instGood,instGood]
  apply mapAll
  apply mapDisjLeft
  exact impliesContra (d (.var 0) (shiftAssignment ρ))

def callCompMono (s : RuntimeSymbols) {A C : Formula} (d : InstImp B truth A C)
    (v a : NTerm) (ρ : Nat→NTerm) :
    Derives B truth [callComp s A v a ρ] (callComp s C v a ρ) := by
  unfold callComp
  apply mapAll
  apply mapDisjLeft
  exact impliesContra (goodContra s d (.var 0) (shiftAssignment ρ))

def arrowVariance (s : RuntimeSymbols) {A A' C C' : Formula}
    (hA : InstImp B truth A' A) (hC : InstImp B truth C C') :
    InstImp B truth (arrow s A C) (arrow s A' C') := by
  intro v ρ
  rw [instArrow,instArrow]
  apply mapConjRight
  apply mapAll
  apply impliesTrans
    (mapDisjLeft _ _ _ (impliesContra (hA (.var 0) (shiftAssignment ρ))))
  apply mapDisjRight
  exact callCompMono s hC _ _ _

/-- The specified type variable occurs only in the indicated
variance: true covariantly, false contravariantly. Other variables
and names are genuinely independent constants. -/
def localPolarity (i : Nat) (b : Bool) : NamedTy→Prop
  | .nat | .named _=>True
  | .var j=>j=i → b=true
  | .arr a c=>localPolarity i (!b) a ∧ localPolarity i b c
  | .all _=>False

noncomputable def localVariance (s : RuntimeSymbols) (names ρ τ : Nat→Formula) (i : Nat)
    (hc : ∀ j,j≠i→ρ j=τ j) (d : InstImp B truth (ρ i) (τ i)) (A : NamedTy)
    (b : Bool) (h : localPolarity i b A) :
    if b then InstImp B truth (localPred s names ρ A) (localPred s names τ A)
    else InstImp B truth (localPred s names τ A) (localPred s names ρ A) := by
  induction A generalizing b with
  | nat | named=>cases b <;> exact instImpRefl _
  | var j=>
    by_cases he : j=i
    · subst j
      have hb:=h rfl
      subst b; exact d
    · simp only [localPred,hc j he]
      cases b <;> exact instImpRefl _
  | arr A C ihA ihC=>
    have ha:=ihA (!b) h.1
    have hc:=ihC b h.2
    cases b <;> exact arrowVariance s ha hc
  | all C=>exact False.elim h

#print axioms arrowVariance
#print axioms localVariance
end ParameterFreeReaders.Buchholz.ID.Candidates
