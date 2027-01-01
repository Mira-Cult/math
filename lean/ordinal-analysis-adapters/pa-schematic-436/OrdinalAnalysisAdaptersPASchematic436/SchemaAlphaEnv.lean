import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaRename
import OrdinalAnalysisAdaptersPAModel436.PAModelSubComposeFree
import OrdinalAnalysisAdaptersPASchematic436.SchemaNumericSyntax

/-! Canonical model-level interpretation of a fixed schematic source
formula, with an arbitrary raw numerical term environment. Logical
binder labels depend on the formula skeleton including its predicate
insertions, never on the term arguments. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

def termEnv (E : Nat→M) : NTerm→M
  | .var x => E x
  | .zero => pairN (lit 1) Z
  | .succ t => pairN (lit 2) (termEnv E t)
  | .add t u => pairN (lit 3) (pairN (termEnv E t) (termEnv E u))
  | .mul t u => pairN (lit 4) (pairN (termEnv E t) (termEnv E u))

def envSet (E : Nat→M) (x : Nat) (u : M) : Nat→M :=
  fun y => if y=x then u else E y

def schemaSize (a : M) : Form→M
  | .eq _ _ | .lt _ _ => O
  | .mem _ _ => at1 logicalSizePR a
  | .imp p q => S (schemaSize a p ⊕ₚ schemaSize a q)
  | .neg p | .all0 _ p => S (schemaSize a p)
  | .all1 _ p => schemaSize a p

def schemaNormEnv (a o : M) : Form→(Nat→M)→M
  | .eq t u,E => pairN (lit 0) (pairN (termEnv E t) (termEnv E u))
  | .lt t u,E => pairN (lit 1) (pairN (termEnv E t) (termEnv E u))
  | .mem t _,E => at2 formSubPR a (pairN Z (termEnv E t))
  | .imp p q,E => pairN (lit 3) (pairN (schemaNormEnv a o p E) (schemaNormEnv a o q E))
  | .neg p,E => pairN (lit 4) (schemaNormEnv a o p E)
  | .all0 x p,E =>
    let y := o⊕ₚ S (schemaSize a p)
    pairN (lit 5) (pairN y (schemaNormEnv a o p (envSet E x (pairN Z y))))
  | .all1 _ p,E => schemaNormEnv a o p E

theorem termEnvMap (E : Nat→M) (x u : M) (t : NTerm) :
    at2 termSubPR (termEnv E t) (pairN x u)=
      termEnv (fun i=>at2 termSubPR (E i) (pairN x u)) t := by
  induction t with
  | var=>rfl
  | zero=>rw [termEnv,termEnv,PALogic.Spec.PA.NumericSyntax.Model.subZero]
  | succ t ih=>rw [termEnv,termEnv,subSucc,ih]
  | add t u ih jh=>rw [termEnv,termEnv,subBinary 3 _ _ _ (Or.inl rfl),ih,jh]
  | mul t u ih jh=>rw [termEnv,termEnv,subBinary 4 _ _ _ (Or.inr rfl),ih,jh]

theorem termEnvInitial (v : Fin 1→M) (t : NTerm) :
    termEnv (fun i=>pairN Z (varName v i)) t=rawTerm v t := by
  induction t with
  | var=>rw [termEnv,termRawVar]
  | zero=>rw [termEnv,termRawZero]
  | succ t ih=>rw [termEnv,termRawSucc,ih]
  | add t u ih jh=>rw [termEnv,termRawAdd,ih,jh]
  | mul t u ih jh=>rw [termEnv,termRawMul,ih,jh]

theorem schemaNormSub (a o x u : M) (ha : at1 formHeightPR a≠Z)
    (hx : x≤ₚo) (hf : x=Z ∨ at2 freePR a x=Z)
    (hs : at2 safePR a (pairN Z (pairN Z x))≠Z) (p : Form) (E : Nat→M) :
    at2 formSubPR (schemaNormEnv a o p E) (pairN x u)=
      schemaNormEnv a o p (fun i=>at2 termSubPR (E i) (pairN x u)) := by
  induction p generalizing E with
  | eq t v=>rw [schemaNormEnv,schemaNormEnv,subAtom 0 _ _ _ (Or.inl rfl),termEnvMap,termEnvMap]
  | lt t v=>rw [schemaNormEnv,schemaNormEnv,subAtom 1 _ _ _ (Or.inr rfl),termEnvMap,termEnvMap]
  | mem t X=>
    rw [schemaNormEnv,schemaNormEnv,formComposeFree Z _ x u _ ha hf hs,termEnvMap]
  | imp p q ih jh=>rw [schemaNormEnv,schemaNormEnv,subImp,ih,jh]
  | neg p ih=>rw [schemaNormEnv,schemaNormEnv,subNeg,ih]
  | all0 b p ih=>
    let y := o⊕ₚ S (schemaSize a p)
    have hy : x≠y := ltNe (ltOfLELT hx (nameAbove o _ (Equations.nz _)))
    rw [schemaNormEnv,schemaNormEnv]
    change at2 formSubPR (pairN (lit 5) (pairN y (schemaNormEnv a o p (envSet E b (pairN Z y))))) (pairN x u) =
      pairN (lit 5) (pairN y (schemaNormEnv a o p (envSet (fun i=>at2 termSubPR (E i) (pairN x u)) b (pairN Z y))))
    rw [subAll,ite_eq_right hy,ih]
    congr 2
    apply congrArg (schemaNormEnv a o p)
    funext i
    unfold envSet
    by_cases e : i=b
    · rw [ite_eq_left e,ite_eq_left e,subVar,ite_eq_right hy]
    · rw [ite_eq_right e,ite_eq_right e]
  | all1 X p ih=>exact ih E

theorem schemaSizeActual (v : Fin 1→M) (h : VForm (v 0)) (p : Form) :
    at1 logicalSizePR (rawForm v p)=schemaSize (G (v 0)) p := by
  induction p with
  | eq t u=>rw [formRawEq,logicalSizeAtom 0 _ _ (Or.inl rfl),schemaSize]
  | lt t u=>rw [formRawLt,logicalSizeAtom 1 _ _ (Or.inr rfl),schemaSize]
  | mem t X=>rw [formRawMem,logicalSizeSub Z _ _ ((vFormIff _).mp h).2,schemaSize]
  | imp p q ih jh=>rw [formRawImp,logicalSizeImp,schemaSize,ih,jh]
  | neg p ih=>rw [formRawNeg,logicalSizeNeg,schemaSize,ih]
  | all0 x p ih=>rw [formRawAll,logicalSizeAll,schemaSize,ih]
  | all1 X p ih=>exact ih

omit [Aperture.PRA.Model M] in theorem schemaSizeCongr (a b : M) (h : at1 logicalSizePR a=at1 logicalSizePR b) (p : Form) :
    schemaSize a p=schemaSize b p := by
  induction p with
  | eq=>rfl
  | lt=>rfl
  | mem=>exact h
  | imp p q ih jh=>rw [schemaSize,schemaSize,ih,jh]
  | neg p ih=>rw [schemaSize,schemaSize,ih]
  | all0 x p ih=>rw [schemaSize,schemaSize,ih]
  | all1 X p ih=>exact ih

#print axioms schemaNormSub
#print axioms schemaSizeActual
end PALogic.Schematic.Numeric
