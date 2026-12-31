import PRAL2BridgeMathlib436.LiteralSyntaxValidityModel
import L2LogicMathlib436.ModelSentence
import PRAL2Bridge.PRAProgramsModelTransfer

/-! Transfer actual arbitrary-model syntax equations to original graph
derivations using the established literal PRA interpretation. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open L2Logic.ACA0.Context L2Logic.CodedOmega.Literal
open L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem code1Model {k : Nat} (tag : Nat) (p : PR k) (xs : Fin k→M) :
    eval (code1 tag p) xs=codeOneM tag (eval p xs) := by
  unfold code1 codeOneM
  rw [pairE,constE]

theorem code2Model {k : Nat} (tag : Nat) (p q : PR k) (xs : Fin k→M) :
    eval (code2 tag p q) xs=codeTwoM tag (eval p xs) (eval q xs) := by
  unfold code2 codeTwoM
  rw [pairE,constE,pairE]

private theorem zeroLT_iff (x : M) : (Z:M)<ₚx ↔ x≠Z := by
  constructor
  · intro h e
    exact noSuccZ _ (e ▸ h)
  · intro h
    rw [← pos h]
    exact leSucc (leZ _)

def formValidProgram {k : Nat} (p : PR k) := ltIf .zero (one formHeightLiteral p) (constant 1) .zero
def termValidProgram {k : Nat} (p : PR k) := ltIf .zero (one termHeightLiteral p) (constant 1) .zero

theorem formValidModel {k : Nat} (p : PR k) (xs : Fin k→M) :
    eval (formValidProgram p) xs=O ↔ formHeightM (eval p xs)≠Z := by
  unfold formValidProgram
  by_cases h : formHeightM (eval p xs)≠Z
  · have lt : eval (.zero : PR k) xs <ₚ eval (one formHeightLiteral p) xs := by
      rw [Equations.zero,oneE]; exact (zeroLT_iff _).mpr h
    rw [ltIfYes _ _ _ _ _ lt,constE]
    exact ⟨fun _=>h,fun _=>rfl⟩
  · have he : formHeightM (eval p xs)=Z:=Classical.not_not.mp h
    have le : eval (one formHeightLiteral p) xs≤ₚeval (.zero : PR k) xs := by
      rw [Equations.zero,oneE]; change formHeightM (eval p xs)≤ₚZ; rw [he]; exact leR _
    rw [ltIfNo _ _ _ _ _ le,Equations.zero]
    exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun e=>False.elim (h e)⟩

theorem termValidModel {k : Nat} (p : PR k) (xs : Fin k→M) :
    eval (termValidProgram p) xs=O ↔ termHeightM (eval p xs)≠Z := by
  unfold termValidProgram
  by_cases h : termHeightM (eval p xs)≠Z
  · have lt : eval (.zero : PR k) xs <ₚ eval (one termHeightLiteral p) xs := by
      rw [Equations.zero,oneE]; exact (zeroLT_iff _).mpr h
    rw [ltIfYes _ _ _ _ _ lt,constE]
    exact ⟨fun _=>h,fun _=>rfl⟩
  · have he : termHeightM (eval p xs)=Z:=Classical.not_not.mp h
    have le : eval (one termHeightLiteral p) xs≤ₚeval (.zero : PR k) xs := by
      rw [Equations.zero,oneE]; change termHeightM (eval p xs)≤ₚZ; rw [he]; exact leR _
    rw [ltIfNo _ _ _ _ _ le,Equations.zero]
    exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun e=>False.elim (h e)⟩

section Object
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem modelFormImpValid {k : Nat} (p q : PR k) (ts : Fin k→Term)
    (hp : D T Γ ((formValid p).compile ts)) (hq : D T Γ ((formValid q).compile ts)) :
    D T Γ ((formValid (code2 3 p q)).compile ts) := by
  apply graphFromModelPredicateImp2 (formValidProgram p) (formValidProgram q)
    (formValidProgram (code2 3 p q)) _ ts hp hq
  intro N _ _ xs hp hq
  apply (formValidModel _ _).mpr
  rw [code2Model,formImpValid]
  exact ⟨(formValidModel p xs).mp hp,(formValidModel q xs).mp hq⟩

theorem modelFormNegValid {k : Nat} (p : PR k) (ts : Fin k→Term)
    (hp : D T Γ ((formValid p).compile ts)) :
    D T Γ ((formValid (code1 4 p)).compile ts) := by
  apply graphFromModelPredicateImp (formValidProgram p) (formValidProgram (code1 4 p)) _ ts hp
  intro N _ _ xs hp
  apply (formValidModel _ _).mpr
  rw [code1Model,formNegValid]
  exact (formValidModel p xs).mp hp

theorem modelFormAllValid {k : Nat} (tag : Nat) (ht : tag=5∨tag=6) (X p : PR k) (ts : Fin k→Term)
    (hp : D T Γ ((formValid p).compile ts)) :
    D T Γ ((formValid (code2 tag X p)).compile ts) := by
  apply graphFromModelPredicateImp (formValidProgram p) (formValidProgram (code2 tag X p)) _ ts hp
  intro N _ _ xs hp
  apply (formValidModel _ _).mpr
  rw [code2Model,formAllValid tag ht]
  exact (formValidModel p xs).mp hp

theorem modelFormAtomicValid {k : Nat} (tag : Nat) (ht : tag=0∨tag=1) (p q : PR k) (ts : Fin k→Term)
    (hp : D T Γ ((termValid p).compile ts)) (hq : D T Γ ((termValid q).compile ts)) :
    D T Γ ((formValid (code2 tag p q)).compile ts) := by
  apply graphFromModelPredicateImp2 (termValidProgram p) (termValidProgram q)
    (formValidProgram (code2 tag p q)) _ ts hp hq
  intro N _ _ xs hp hq
  apply (formValidModel _ _).mpr
  rw [code2Model,formAtomicValid tag ht]
  exact ⟨(termValidModel p xs).mp hp,(termValidModel q xs).mp hq⟩

theorem modelTermEvalSuccGraph {k : Nat} (a p : PR k) (ts : Fin k→Term) (out : Term) :
    D T Γ (graph (termEvalPR a (code1 2 p)) ts out) ↔
      D T Γ (graph (inc (termEvalPR a p)) ts out) := by
  apply graphFromModelEquality
  intro N _ _ xs
  rw [termEvalPR,termEvalPR,twoE,incE,twoE,code1Model]
  exact termEvalSucc _ _

theorem modelTermEvalAddGraph {k : Nat} (a p q : PR k) (ts : Fin k→Term) (out : Term) :
    D T Γ (graph (termEvalPR a (code2 3 p q)) ts out) ↔
      D T Γ (graph (add (termEvalPR a p) (termEvalPR a q)) ts out) := by
  apply graphFromModelEquality
  intro N _ _ xs
  simp only [termEvalPR,twoE,addE,code2Model]
  exact termEvalAdd _ _ _

theorem modelTermEvalMulGraph {k : Nat} (a p q : PR k) (ts : Fin k→Term) (out : Term) :
    D T Γ (graph (termEvalPR a (code2 4 p q)) ts out) ↔
      D T Γ (graph (two timesPR (termEvalPR a p) (termEvalPR a q)) ts out) := by
  apply graphFromModelEquality
  intro N _ _ xs
  simp only [termEvalPR,twoE,code2Model]
  exact termEvalMul _ _ _

end Object

#print axioms modelFormImpValid
#print axioms modelFormAllValid
#print axioms modelTermEvalSuccGraph
#print axioms modelTermEvalAddGraph
end L2Logic.Arithmetized
