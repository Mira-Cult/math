import PRAL2BridgeMathlib436.LiteralFormulaAgreement
import PRAL2BridgeMathlib436.LiteralSyntaxGraph

/-! Exact PR guard for the satisfaction-invariance induction, and its
local model laws. No syntactic AST decoding is used at nonstandard codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric L2Logic.Arithmetized
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def scopeGuard {k : Nat} (p a b c d : PR k) : PR k :=
  andPR (isEqPR (formValidProgram p) (constant 1))
    (andPR (isEqPR (three (agreeFormulaPR true) p a c) (constant 1))
      (isEqPR (three (agreeFormulaPR false) p b d) (constant 1)))

def scopedInputs (p a b c d : M) : Prop :=
  formHeightM p≠Z ∧ agreeFormula true p a c ∧ agreeFormula false p b d

theorem scopeGuardIff {k : Nat} (p a b c d : PR k) (xs : Fin k→M) :
    eval (scopeGuard p a b c d) xs=O ↔ scopedInputs (eval p xs) (eval a xs) (eval b xs) (eval c xs) (eval d xs) := by
  unfold scopeGuard scopedInputs
  simp only [andPRModel,isEqPRModel,threeEActual,constE]
  rw [←formValidModel p xs,←agreeFormulaIff,←agreeFormulaIff]
  change (if (if eval (formValidProgram p) xs=O then O else Z)=Z then Z else
      if (if at3 (agreeFormulaPR true) (eval p xs) (eval a xs) (eval c xs)=O then O else Z)=Z then Z else
        if at3 (agreeFormulaPR false) (eval p xs) (eval b xs) (eval d xs)=O then O else Z)=O ↔ _
  change (if (if eval (formValidProgram p) xs=S Z then S Z else Z)=Z then Z else
      if (if at3 (agreeFormulaPR true) (eval p xs) (eval a xs) (eval c xs)=S Z then S Z else Z)=Z then Z else
        if at3 (agreeFormulaPR false) (eval p xs) (eval b xs) (eval d xs)=S Z then S Z else Z)=S Z ↔
      eval (formValidProgram p) xs=S Z ∧ at3 (agreeFormulaPR true) (eval p xs) (eval a xs) (eval c xs)=S Z ∧ at3 (agreeFormulaPR false) (eval p xs) (eval b xs) (eval d xs)=S Z
  by_cases hv:eval (formValidProgram p) xs=S Z <;>
    by_cases ha:at3 (agreeFormulaPR true) (eval p xs) (eval a xs) (eval c xs)=S Z <;>
    by_cases hb:at3 (agreeFormulaPR false) (eval p xs) (eval b xs) (eval d xs)=S Z <;>
    simp [hv,ha,hb,Equations.nz,show (Z:M)≠S Z from fun h=>Equations.nz Z h.symm]

theorem scopeGuardBoolean {k : Nat} (p a b c d : PR k) (xs : Fin k→M) :
    eval (scopeGuard p a b c d) xs=Z∨eval (scopeGuard p a b c d) xs=O := by
  unfold scopeGuard
  rw [andPRModel,andPRModel]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rw [isEqPRModel]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

def formTagTest {k : Nat} (p : PR k) (t : Nat) := isEqPR (one first p) (constant t)
def formBody {k : Nat} (p : PR k) := one second p
def formLeft {k : Nat} (p : PR k) := one first (formBody p)
def formRight {k : Nat} (p : PR k) := one second (formBody p)

theorem formTagTestIff {k : Nat} (p : PR k) (t : Nat) (xs : Fin k→M) :
    eval (formTagTest p t) xs=O ↔ F (eval p xs)=lit t := by
  rw [formTagTest,isEqPRModel,oneE,constE]
  change (if F (eval p xs)=lit t then O else Z)=O ↔ _
  by_cases h:F (eval p xs)=lit t <;> simp [h,show (Z:M)≠O from fun h=>Equations.nz Z h.symm]

theorem validTagFinite (p : M) (h:formHeightM p≠Z) : ∃ t:Nat,t<7 ∧ F p=lit t := by
  rcases formulaCase p h with ⟨t,x,y,ht,rfl,_,_⟩|⟨x,X,rfl,_⟩|⟨x,y,rfl,_,_⟩|⟨x,rfl,_⟩|⟨t,X,q,ht,rfl,_⟩
  · exact ⟨t,by omega,fstPair _ _⟩
  · exact ⟨2,by decide,fstPair _ _⟩
  · exact ⟨3,by decide,fstPair _ _⟩
  · exact ⟨4,by decide,fstPair _ _⟩
  · exact ⟨t,by omega,fstPair _ _⟩

theorem scopeImpLeft (p a b c d : M) (h:scopedInputs p a b c d) (tag:F p=lit 3) :
    scopedInputs (F (G p)) a b c d := by
  have eq:p=codeTwoM 3 (F (G p)) (G (G p)):=by
    unfold codeTwoM;rw [decodePair,←tag,decodePair]
  have vp:formHeightM (F (G p))≠Z:=(formImpValid _ _).mp (eq ▸ h.1) |>.1
  refine ⟨vp,?_,?_⟩
  · exact agreeFormulaImpLeft true _ _ _ _ (eq ▸ h.2.1)
  · exact agreeFormulaImpLeft false _ _ _ _ (eq ▸ h.2.2)

theorem scopeImpRight (p a b c d : M) (h:scopedInputs p a b c d) (tag:F p=lit 3) :
    scopedInputs (G (G p)) a b c d := by
  have eq:p=codeTwoM 3 (F (G p)) (G (G p)):=by
    unfold codeTwoM;rw [decodePair,←tag,decodePair]
  have vp:formHeightM (G (G p))≠Z:=(formImpValid _ _).mp (eq ▸ h.1) |>.2
  refine ⟨vp,?_,?_⟩
  · exact agreeFormulaImpRight true _ _ _ _ (eq ▸ h.2.1)
  · exact agreeFormulaImpRight false _ _ _ _ (eq ▸ h.2.2)

theorem scopeNeg (p a b c d : M) (h:scopedInputs p a b c d) (tag:F p=lit 4) :
    scopedInputs (G p) a b c d := by
  have eq:p=codeOneM 4 (G p):=by unfold codeOneM;rw [←tag,decodePair]
  exact ⟨(formNegValid _).mp (eq ▸ h.1),agreeFormulaNeg true _ _ _ (eq ▸ h.2.1),agreeFormulaNeg false _ _ _ (eq ▸ h.2.2)⟩

theorem scopeAllNumber (p a b c d v : M) (h:scopedInputs p a b c d) (tag:F p=lit 5) :
    scopedInputs (G (G p)) (consN (pairN (F (G p)) v) a) b (consN (pairN (F (G p)) v) c) d := by
  have eq:p=codeTwoM 5 (F (G p)) (G (G p)):=by unfold codeTwoM;rw [decodePair,←tag,decodePair]
  exact ⟨(formAllValid 5 (Or.inl rfl) _ _).mp (eq ▸ h.1),
    agreeFormulaAllSame true 5 (Or.inl rfl) _ _ _ _ v (eq ▸ h.2.1),
    agreeFormulaAllOther false 5 (Or.inl rfl) _ _ _ _ (by decide) (eq ▸ h.2.2)⟩

theorem scopeAllSet (p a b c d v : M) (h:scopedInputs p a b c d) (tag:F p=lit 6) :
    scopedInputs (G (G p)) a (consN (pairN (F (G p)) v) b) c (consN (pairN (F (G p)) v) d) := by
  have eq:p=codeTwoM 6 (F (G p)) (G (G p)):=by unfold codeTwoM;rw [decodePair,←tag,decodePair]
  exact ⟨(formAllValid 6 (Or.inr rfl) _ _).mp (eq ▸ h.1),
    agreeFormulaAllOther true 6 (Or.inr rfl) _ _ _ _ (by decide) (eq ▸ h.2.1),
    agreeFormulaAllSame false 6 (Or.inr rfl) _ _ _ _ v (eq ▸ h.2.2)⟩

theorem scopeAtomic (tag : Nat) (ht:tag=0∨tag=1) (p a b c d : M) (h:scopedInputs p a b c d) (te:F p=lit tag) :
    termHeightM (F (G p))≠Z ∧ termHeightM (G (G p))≠Z ∧
      termEvalM a (F (G p))=termEvalM c (F (G p)) ∧
      termEvalM a (G (G p))=termEvalM c (G (G p)) := by
  have eq:p=codeTwoM tag (F (G p)) (G (G p)):=by unfold codeTwoM;rw [decodePair,←te,decodePair]
  obtain ⟨vl,vr⟩:=(formAtomicValid tag ht _ _).mp (eq ▸ h.1)
  exact ⟨vl,vr,termAgreementSound _ _ _ vl (agreeFormulaAtomicLeft tag ht _ _ _ _ (eq ▸ h.2.1)),
    termAgreementSound _ _ _ vr (agreeFormulaAtomicRight tag ht _ _ _ _ (eq ▸ h.2.1))⟩

theorem scopeMem (p a b c d : M) (h:scopedInputs p a b c d) (tag:F p=lit 2) :
    termHeightM (F (G p))≠Z ∧ termEvalM a (F (G p))=termEvalM c (F (G p)) ∧
      lookupM b (G (G p))=lookupM d (G (G p)) := by
  have eq:p=codeTwoM 2 (F (G p)) (G (G p)):=by unfold codeTwoM;rw [decodePair,←tag,decodePair]
  have vp:termHeightM (F (G p))≠Z:=(formMemValid _ _).mp (eq ▸ h.1)
  exact ⟨vp,termAgreementSound _ _ _ vp (agreeFormulaMemTerm _ _ _ _ (eq ▸ h.2.1)),
    agreeFormulaMemSet _ _ _ _ (eq ▸ h.2.2)⟩

#print axioms scopeGuardIff
#print axioms scopeAtomic
#print axioms scopeAllNumber
#print axioms scopeMem
end L2Logic.CodedOmega.Literal.ModelArithmetic
