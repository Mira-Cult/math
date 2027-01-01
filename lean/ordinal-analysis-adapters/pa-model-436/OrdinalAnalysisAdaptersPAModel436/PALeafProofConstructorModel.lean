import OrdinalAnalysisAdaptersPAModel436.PACertificateConstructorModel
import OrdinalAnalysisAdaptersPAModel436.PASubstitutionValidModel

/-! Primitive-recursive canonical proof printers for the seventeen
original PA axiom rules. Their model-validity proofs use the exact
constructor rows and actual capture/freshness guards. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}
attribute [local irreducible] formHeightPR termHeightPR formValidPR termValidPR

abbrev mkOr (p q : PR k) := mkImp (mkNeg p) q
abbrev mkAnd (p q : PR k) := mkNeg (mkImp p (mkNeg q))
abbrev mkIff (p q : PR k) := mkAnd (mkImp p q) (mkImp q p)

private theorem validOr (p q : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) (hq : VForm (Aperture.PRA.eval q v)) : VForm (Aperture.PRA.eval (mkOr p q) v) := validImp _ _ _ (validNeg _ _ hp) hq
private theorem validAnd (p q : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) (hq : VForm (Aperture.PRA.eval q v)) : VForm (Aperture.PRA.eval (mkAnd p q) v) := validNeg _ _ (validImp _ _ _ hp (validNeg _ _ hq))
private theorem validIff (p q : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) (hq : VForm (Aperture.PRA.eval q v)) : VForm (Aperture.PRA.eval (mkIff p q) v) := validAnd _ _ _ (validImp _ _ _ hp hq) (validImp _ _ _ hq hp)

@[local simp] theorem rawVar (x : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkVar x) v)=varN (Aperture.PRA.eval x v) := by rw [mkVar,canonTE,var,taggedModel,sndPair]
@[local simp] theorem rawZero (v : Fin k→M) : G (Aperture.PRA.eval mkZero v)=zeroN := by rw [mkZero,canonTE,zero,taggedModel,Equations.zero,sndPair]
@[local simp] theorem rawSucc (t : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkSucc t) v)=succN (G (Aperture.PRA.eval t v)) := by rw [mkSucc,canonTE,succ,taggedModel,rawModel,sndPair]
@[local simp] theorem rawAdd (t u : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkAdd t u) v)=addN (G (Aperture.PRA.eval t v)) (G (Aperture.PRA.eval u v)) := by rw [mkAdd,canonTE,binModel,rawModel,rawModel,sndPair]
@[local simp] theorem rawMul (t u : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkMul t u) v)=mulN (G (Aperture.PRA.eval t v)) (G (Aperture.PRA.eval u v)) := by rw [mkMul,canonTE,binModel,rawModel,rawModel,sndPair]
@[local simp] theorem rawEq (t u : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkEq t u) v)=eqN (G (Aperture.PRA.eval t v)) (G (Aperture.PRA.eval u v)) := by rw [mkEq,canonFE,eq,binModel,rawModel,rawModel,sndPair]
@[local simp] theorem rawLt (t u : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkLt t u) v)=ltN (G (Aperture.PRA.eval t v)) (G (Aperture.PRA.eval u v)) := by rw [mkLt,canonFE,lt,binModel,rawModel,rawModel,sndPair]
@[local simp] theorem rawImp (p q : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkImp p q) v)=impN (G (Aperture.PRA.eval p v)) (G (Aperture.PRA.eval q v)) := by rw [mkImp,canonFE,imp,binModel,rawModel,rawModel,sndPair]
@[local simp] theorem rawNeg (p : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkNeg p) v)=negN (G (Aperture.PRA.eval p v)) := by rw [mkNeg,canonFE,neg,taggedModel,rawModel,sndPair]
@[local simp] theorem rawAll (x p : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkAll x p) v)=allN (Aperture.PRA.eval x v) (G (Aperture.PRA.eval p v)) := by rw [mkAll,canonFE,all,binModel,rawModel,sndPair]
@[local simp] theorem rawSubst (p x t : PR k) (v : Fin k→M) : G (Aperture.PRA.eval (mkSubst p x t) v)=substN (G (Aperture.PRA.eval p v)) (Aperture.PRA.eval x v) (G (Aperture.PRA.eval t v)) := by rw [mkSubst,canonFE,subst,twoE,pairE,rawModel,rawModel,sndPair]

-- Proof construction is source-specific but all constructors are actual
-- primitive recursion terms and literal model-validity is compositional.



def k1Proof (p q : PR k) := proofNode 2 [p,q] (constant 1)
theorem k1ProofValid (p q : PR k) (v : Fin k→M) (h0: VForm (Aperture.PRA.eval p v)) (h1: VForm (Aperture.PRA.eval q v)) :
    VProof (Aperture.PRA.eval (k1Proof p q) v) (Aperture.PRA.eval (mkImp p (mkImp q p)) v) := by
  unfold k1Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [k1Row _ _ h0 h1]
    simp
    rfl
  · exact (validImp p (mkImp q p) v h0 (validImp q p v h1 h0))

def k2Proof (p q r : PR k) := proofNode 3 [p,q,r] (constant 1)
theorem k2ProofValid (p q r : PR k) (v : Fin k→M) (h0: VForm (Aperture.PRA.eval p v)) (h1: VForm (Aperture.PRA.eval q v)) (h2: VForm (Aperture.PRA.eval r v)) :
    VProof (Aperture.PRA.eval (k2Proof p q r) v) (Aperture.PRA.eval (mkImp (mkImp p (mkImp q r)) (mkImp (mkImp p q) (mkImp p r))) v) := by
  unfold k2Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [k2Row _ _ _ h0 h1 h2]
    simp
    rfl
  · exact (validImp (mkImp p (mkImp q r)) (mkImp (mkImp p q) (mkImp p r)) v (validImp p (mkImp q r) v h0 (validImp q r v h1 h2)) (validImp (mkImp p q) (mkImp p r) v (validImp p q v h0 h1) (validImp p r v h0 h2)))

def k3Proof (p q : PR k) := proofNode 4 [p,q] (constant 1)
theorem k3ProofValid (p q : PR k) (v : Fin k→M) (h0: VForm (Aperture.PRA.eval p v)) (h1: VForm (Aperture.PRA.eval q v)) :
    VProof (Aperture.PRA.eval (k3Proof p q) v) (Aperture.PRA.eval (mkImp (mkImp (mkNeg q) (mkNeg p)) (mkImp p q)) v) := by
  unfold k3Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [k3Row _ _ h0 h1]
    simp
    rfl
  · exact (validImp (mkImp (mkNeg q) (mkNeg p)) (mkImp p q) v (validImp (mkNeg q) (mkNeg p) v (validNeg q v h1) (validNeg p v h0)) (validImp p q v h0 h1))

def allDistProof (x p q : PR k) := proofNode 5 [x,p,q] (constant 1)
theorem allDistProofValid (x p q : PR k) (v : Fin k→M) (h0: VForm (Aperture.PRA.eval p v)) (h1: VForm (Aperture.PRA.eval q v)) :
    VProof (Aperture.PRA.eval (allDistProof x p q) v) (Aperture.PRA.eval (mkImp (mkAll x (mkImp p q)) (mkImp (mkAll x p) (mkAll x q))) v) := by
  unfold allDistProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [allDistRow _ _ _ h0 h1]
    simp
    rfl
  · exact (validImp (mkAll x (mkImp p q)) (mkImp (mkAll x p) (mkAll x q)) v (validAll x (mkImp p q) v (validImp p q v h0 h1)) (validImp (mkAll x p) (mkAll x q) v (validAll x p v h0) (validAll x q v h1)))

def allVacuousProof (x p : PR k) := proofNode 6 [x,p] (constant 1)
theorem allVacuousProofValid (x p : PR k) (v : Fin k→M) (h0: VForm (Aperture.PRA.eval p v)) (h1: at2 freePR (G (Aperture.PRA.eval p v)) (Aperture.PRA.eval x v)=Z) :
    VProof (Aperture.PRA.eval (allVacuousProof x p) v) (Aperture.PRA.eval (mkImp p (mkAll x p)) v) := by
  unfold allVacuousProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [allVacuousRow _ _ h0 h1]
    simp
    rfl
  · exact (validImp p (mkAll x p) v h0 (validAll x p v h0))

def allElimProof (x t p : PR k) := proofNode 7 [x,t,p] (constant 1)
theorem allElimProofValid (x t p : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) (h1: VForm (Aperture.PRA.eval p v)) (h2: at2 safePR (G (Aperture.PRA.eval p v)) (pairN (Aperture.PRA.eval x v) (G (Aperture.PRA.eval t v)))≠Z) :
    VProof (Aperture.PRA.eval (allElimProof x t p) v) (Aperture.PRA.eval (mkImp (mkAll x p) (mkSubst p x t)) v) := by
  unfold allElimProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [allElimRow _ _ _ h0 h1 h2]
    simp
    rfl
  · exact (validImp (mkAll x p) (mkSubst p x t) v (validAll x p v h1) (validSubst p x t v h1 h0))

def eqReflProof (t : PR k) := proofNode 8 [t] (constant 1)
theorem eqReflProofValid (t : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) :
    VProof (Aperture.PRA.eval (eqReflProof t) v) (Aperture.PRA.eval (mkEq t t) v) := by
  unfold eqReflProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [eqReflRow _ h0]
    simp
    rfl
  · exact (validEq t t v h0 h0)

def eqSubstProof (x t u p : PR k) := proofNode 9 [x,t,u,p] (constant 1)
theorem eqSubstProofValid (x t u p : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) (h1: VTerm (Aperture.PRA.eval u v)) (h2: VForm (Aperture.PRA.eval p v)) (h3: at2 safePR (G (Aperture.PRA.eval p v)) (pairN (Aperture.PRA.eval x v) (G (Aperture.PRA.eval t v)))≠Z) (h4: at2 safePR (G (Aperture.PRA.eval p v)) (pairN (Aperture.PRA.eval x v) (G (Aperture.PRA.eval u v)))≠Z) :
    VProof (Aperture.PRA.eval (eqSubstProof x t u p) v) (Aperture.PRA.eval (mkImp (mkEq t u) (mkImp (mkSubst p x t) (mkSubst p x u))) v) := by
  unfold eqSubstProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [eqSubstRow _ _ _ _ h0 h1 h2 h3 h4]
    simp
    rfl
  · exact (validImp (mkEq t u) (mkImp (mkSubst p x t) (mkSubst p x u)) v (validEq t u v h0 h1) (validImp (mkSubst p x t) (mkSubst p x u) v (validSubst p x t v h2 h0) (validSubst p x u v h2 h1)))

def pa1Proof (t : PR k) := proofNode 10 [t] (constant 1)
theorem pa1ProofValid (t : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) :
    VProof (Aperture.PRA.eval (pa1Proof t) v) (Aperture.PRA.eval (mkNeg (mkEq (mkSucc t) mkZero)) v) := by
  unfold pa1Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [pa1Row _ h0]
    simp
    rfl
  · exact (validNeg (mkEq (mkSucc t) mkZero) v (validEq (mkSucc t) mkZero v (validSucc t v h0) (validZero v)))

def pa2Proof (t u : PR k) := proofNode 11 [t,u] (constant 1)
theorem pa2ProofValid (t u : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) (h1: VTerm (Aperture.PRA.eval u v)) :
    VProof (Aperture.PRA.eval (pa2Proof t u) v) (Aperture.PRA.eval (mkImp (mkEq (mkSucc t) (mkSucc u)) (mkEq t u)) v) := by
  unfold pa2Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [pa2Row _ _ h0 h1]
    simp
    rfl
  · exact (validImp (mkEq (mkSucc t) (mkSucc u)) (mkEq t u) v (validEq (mkSucc t) (mkSucc u) v (validSucc t v h0) (validSucc u v h1)) (validEq t u v h0 h1))

def pa3Proof (t : PR k) := proofNode 12 [t] (constant 1)
theorem pa3ProofValid (t : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) :
    VProof (Aperture.PRA.eval (pa3Proof t) v) (Aperture.PRA.eval (mkEq (mkAdd t mkZero) t) v) := by
  unfold pa3Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [pa3Row _ h0]
    simp
    rfl
  · exact (validEq (mkAdd t mkZero) t v (validAdd t mkZero v h0 (validZero v)) h0)

def pa4Proof (t u : PR k) := proofNode 13 [t,u] (constant 1)
theorem pa4ProofValid (t u : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) (h1: VTerm (Aperture.PRA.eval u v)) :
    VProof (Aperture.PRA.eval (pa4Proof t u) v) (Aperture.PRA.eval (mkEq (mkAdd t (mkSucc u)) (mkSucc (mkAdd t u))) v) := by
  unfold pa4Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [pa4Row _ _ h0 h1]
    simp
    rfl
  · exact (validEq (mkAdd t (mkSucc u)) (mkSucc (mkAdd t u)) v (validAdd t (mkSucc u) v h0 (validSucc u v h1)) (validSucc (mkAdd t u) v (validAdd t u v h0 h1)))

def pa5Proof (t : PR k) := proofNode 14 [t] (constant 1)
theorem pa5ProofValid (t : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) :
    VProof (Aperture.PRA.eval (pa5Proof t) v) (Aperture.PRA.eval (mkEq (mkMul t mkZero) mkZero) v) := by
  unfold pa5Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [pa5Row _ h0]
    simp
    rfl
  · exact (validEq (mkMul t mkZero) mkZero v (validMul t mkZero v h0 (validZero v)) (validZero v))

def pa6Proof (t u : PR k) := proofNode 15 [t,u] (constant 1)
theorem pa6ProofValid (t u : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) (h1: VTerm (Aperture.PRA.eval u v)) :
    VProof (Aperture.PRA.eval (pa6Proof t u) v) (Aperture.PRA.eval (mkEq (mkMul t (mkSucc u)) (mkAdd (mkMul t u) t)) v) := by
  unfold pa6Proof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [pa6Row _ _ h0 h1]
    simp
    rfl
  · exact (validEq (mkMul t (mkSucc u)) (mkAdd (mkMul t u) t) v (validMul t (mkSucc u) v h0 (validSucc u v h1)) (validAdd (mkMul t u) t v (validMul t u v h0 h1) h0))

def ltZeroProof (t : PR k) := proofNode 16 [t] (constant 1)
theorem ltZeroProofValid (t : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) :
    VProof (Aperture.PRA.eval (ltZeroProof t) v) (Aperture.PRA.eval (mkNeg (mkLt t mkZero)) v) := by
  unfold ltZeroProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [ltZeroRow _ h0]
    simp
    rfl
  · exact (validNeg (mkLt t mkZero) v (validLt t mkZero v h0 (validZero v)))

def ltSuccProof (t u : PR k) := proofNode 17 [t,u] (constant 1)
theorem ltSuccProofValid (t u : PR k) (v : Fin k→M) (h0: VTerm (Aperture.PRA.eval t v)) (h1: VTerm (Aperture.PRA.eval u v)) :
    VProof (Aperture.PRA.eval (ltSuccProof t u) v) (Aperture.PRA.eval (mkIff (mkLt t (mkSucc u)) (mkOr (mkLt t u) (mkEq t u))) v) := by
  unfold ltSuccProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [ltSuccRow _ _ h0 h1]
    simp
    rfl
  · exact (validIff (mkLt t (mkSucc u)) (mkOr (mkLt t u) (mkEq t u)) v (validLt t (mkSucc u) v h0 (validSucc u v h1)) (validOr (mkLt t u) (mkEq t u) v (validLt t u v h0 h1) (validEq t u v h0 h1)))

def indProof (x p : PR k) := proofNode 18 [x,p] (constant 1)
theorem indProofValid (x p : PR k) (v : Fin k→M) (h0: VForm (Aperture.PRA.eval p v)) (h1: at2 safePR (G (Aperture.PRA.eval p v)) (pairN (Aperture.PRA.eval x v) zeroN)≠Z) (h2: at2 safePR (G (Aperture.PRA.eval p v)) (pairN (Aperture.PRA.eval x v) (succN (varN (Aperture.PRA.eval x v))))≠Z) :
    VProof (Aperture.PRA.eval (indProof x p) v) (Aperture.PRA.eval (mkImp (mkSubst p x mkZero) (mkImp (mkAll x (mkImp p (mkSubst p x (mkSucc (mkVar x))))) (mkAll x p))) v) := by
  unfold indProof
  rw [proofNodeEval,constE]
  simp only [List.map]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [indRow _ _ h0 h1 h2]
    simp
    rfl
  · exact (validImp (mkSubst p x mkZero) (mkImp (mkAll x (mkImp p (mkSubst p x (mkSucc (mkVar x))))) (mkAll x p)) v (validSubst p x mkZero v h0 (validZero v)) (validImp (mkAll x (mkImp p (mkSubst p x (mkSucc (mkVar x))))) (mkAll x p) v (validAll x (mkImp p (mkSubst p x (mkSucc (mkVar x)))) v (validImp p (mkSubst p x (mkSucc (mkVar x))) v h0 (validSubst p x (mkSucc (mkVar x)) v h0 (validSucc (mkVar x) v (validVar x v))))) (validAll x p v h0)))

#print axioms k1ProofValid
#print axioms indProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
