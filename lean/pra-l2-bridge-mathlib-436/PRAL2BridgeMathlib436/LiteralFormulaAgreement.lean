import PRAL2BridgeMathlib436.LiteralFormulaOccurrenceModel
import PRAL2BridgeMathlib436.LiteralTermAgreement

/-! Primitive recursive bounded agreement on the original formula's
free variables in either sort. The local laws tolerate noncanonical
assignment words and nonstandard formula codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def formulaAgreePoint (number : Bool) : PR 2 :=
  chooseZero (two (freePR number) (.proj 0) envX) (constant 1)
    (isEqPR (two lookupLiteral envV (.proj 0)) (two lookupLiteral envA (.proj 0)))

def agreeFormulaPR (number : Bool) : PR 3 :=
  two (every (formulaAgreePoint number)) (inc (.proj 0))
    (Aperture.Code.pair (.proj 0) (Aperture.Code.pair (.proj 1) (.proj 2)))

def agreeFormula (number : Bool) (n a b : M) : Prop := ∀ i, i≤ₚn → freeM number i n≠Z → lookupM a i=lookupM b i

theorem formulaAgreePointIff (number : Bool) (i n a b : M) :
    at2 (formulaAgreePoint number) i (pairN n (pairN a b))=O ↔ (freeM number i n≠Z→lookupM a i=lookupM b i) := by
  unfold at2 formulaAgreePoint
  let C:=Aperture.PRA.push i (Aperture.PRA.push (pairN n (pairN a b)) Fin.elim0)
  change eval (chooseZero (two (freePR number) (.proj 0) envX) (constant 1)
    (isEqPR (two lookupLiteral envV (.proj 0)) (two lookupLiteral envA (.proj 0)))) C=O ↔ _
  have ex : eval envX C=n:=by rw [envX,oneE,Equations.proj];change F (pairN n (pairN a b))=n;rw [fstPair]
  have ev : eval envV C=a:=by rw [envV,oneE,oneE,Equations.proj];change F (G (pairN n (pairN a b)))=a;rw [sndPair,fstPair]
  have ea : eval envA C=b:=by rw [envA,oneE,oneE,Equations.proj];change G (G (pairN n (pairN a b)))=b;rw [sndPair,sndPair]
  simp only [chooseE,twoE,Equations.proj,ex,ev,ea,constE,condModel,isEqPRModel]
  change (if freeM number i n=Z then O else if lookupM a i=lookupM b i then O else Z)=O ↔ _
  by_cases ho:freeM number i n=Z <;> by_cases he:lookupM a i=lookupM b i <;> simp [ho,he,O];exact fun h=>Equations.nz Z h.symm

theorem agreeFormulaIff (number : Bool) (n a b : M) :
    at3 (agreeFormulaPR number) n a b=O ↔ agreeFormula number n a b := by
  unfold at3 agreeFormulaPR
  rw [twoE,incE,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  change at2 (every (formulaAgreePoint number)) (S n) (pairN n (pairN a b))=O ↔ _
  rw [everyIff]
  constructor
  · intro h i hi hc
    exact (formulaAgreePointIff number i n a b).mp (h i (leSucc hi)) hc
  · intro h i hi
    exact (formulaAgreePointIff number i n a b).mpr (h i (lePred hi))

theorem agreeFormulaImpLeft (number : Bool) (p q a b : M)
    (h:agreeFormula number (codeTwoM 3 p q) a b) : agreeFormula number p a b := by
  intro i hi hn
  apply h i (leTrans hi (leTrans (leStep _) (codeTwoLeftSmall 3 (by decide) p q)))
  rw [freeImp,ite_eq_right hn]
  exact Equations.nz _

theorem agreeFormulaImpRight (number : Bool) (p q a b : M)
    (h:agreeFormula number (codeTwoM 3 p q) a b) : agreeFormula number q a b := by
  intro i hi hn
  apply h i (leTrans hi (leTrans (leStep _) (codeTwoRightSmall 3 (by decide) p q)))
  rw [freeImp]
  by_cases hz:freeM number i p=Z
  · rw [ite_eq_left hz];exact hn
  · rw [ite_eq_right hz];exact Equations.nz _

theorem agreeFormulaNeg (number : Bool) (p a b : M)
    (h:agreeFormula number (codeOneM 4 p) a b) : agreeFormula number p a b := by
  intro i hi hn
  apply h i (leTrans hi (leTrans (leStep _) (codeOneSmall 4 (by decide) p)))
  rwa [freeNeg]

theorem agreeFormulaAllOther (number : Bool) (tag : Nat) (ht:tag=5∨tag=6) (X p a b : M)
    (other:¬(number=true∧tag=5∨number=false∧tag=6))
    (h:agreeFormula number (codeTwoM tag X p) a b) : agreeFormula number p a b := by
  intro i hi hn
  apply h i (leTrans hi (leTrans (leStep _) (codeTwoRightSmall tag (by omega) X p)))
  rw [freeAll number tag ht,ite_eq_right (fun h=>other h.1)]
  exact hn

theorem agreeFormulaAllSame (number : Bool) (tag : Nat) (ht:tag=5∨tag=6) (X p a b v : M)
    (h:agreeFormula number (codeTwoM tag X p) a b) :
    agreeFormula number p (consN (pairN X v) a) (consN (pairN X v) b) := by
  intro i hi hn
  rw [lookupPush,lookupPush]
  by_cases eq:X=i
  · rw [ite_eq_left eq,ite_eq_left eq]
  · rw [ite_eq_right eq,ite_eq_right eq]
    apply h i (leTrans hi (leTrans (leStep _) (codeTwoRightSmall tag (by omega) X p)))
    rw [freeAll number tag ht,ite_eq_right (fun h=>eq h.2.symm)]
    exact hn

theorem agreeFormulaAtomicLeft (tag : Nat) (ht:tag=0∨tag=1) (p q a b : M)
    (h:agreeFormula true (codeTwoM tag p q) a b) : agreeTerm p a b := by
  intro i hi hn
  have le : p≤ₚcodeTwoM tag p q:=leTrans (fstSmall _ _) (sndSmall _ _)
  apply h i (leTrans hi le)
  rw [freeAtomic true tag ht,ite_eq_left rfl,ite_eq_right hn]
  exact Equations.nz _

theorem agreeFormulaAtomicRight (tag : Nat) (ht:tag=0∨tag=1) (p q a b : M)
    (h:agreeFormula true (codeTwoM tag p q) a b) : agreeTerm q a b := by
  intro i hi hn
  have le : q≤ₚcodeTwoM tag p q:=leTrans (sndSmall _ _) (sndSmall _ _)
  apply h i (leTrans hi le)
  rw [freeAtomic true tag ht,ite_eq_left rfl]
  by_cases hz:occursM i p=Z
  · rw [ite_eq_left hz];exact hn
  · rw [ite_eq_right hz];exact Equations.nz _

theorem agreeFormulaMemTerm (p X a b : M) (h:agreeFormula true (codeTwoM 2 p X) a b) : agreeTerm p a b := by
  intro i hi hn
  have le : p≤ₚcodeTwoM 2 p X:=leTrans (fstSmall _ _) (sndSmall _ _)
  apply h i (leTrans hi le)
  rw [freeMem,ite_eq_left rfl,ite_eq_right hn]
  exact Equations.nz _

theorem agreeFormulaMemSet (p X a b : M) (h:agreeFormula false (codeTwoM 2 p X) a b) : lookupM a X=lookupM b X := by
  apply h X (leTrans (sndSmall _ _) (sndSmall _ _))
  rw [freeMem,ite_eq_right (by decide : false≠true),ite_eq_left rfl]
  exact Equations.nz _

theorem agreePushNonfree (number : Bool) (p x a v : M) (h:freeM number x p=Z) :
    agreeFormula number p a (consN (pairN x v) a) := by
  intro i hi hn
  rw [lookupPush]
  by_cases e:x=i
  · subst i;exact False.elim (hn h)
  · rw [ite_eq_right e]

#print axioms agreeFormulaIff
#print axioms agreeFormulaAllSame
#print axioms agreePushNonfree
end L2Logic.CodedOmega.Literal.ModelArithmetic
