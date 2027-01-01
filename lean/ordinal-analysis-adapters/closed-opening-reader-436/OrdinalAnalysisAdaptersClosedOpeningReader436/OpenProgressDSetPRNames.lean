import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetForward
import ArithmeticHenkin.DefinableNumericGraph

/-! The PA graph semantics in the original definable-set arithmetic
model agrees with the actual ordinary-ID model evaluator, including
nonstandard primitive-recursion indices. The proof uses definable
induction in the given source model. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.ACA0.DefinableSets
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressDSetPRNames : Ops M := modelOps parity s
local instance instModelOpenProgressDSetPRNames : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s
local notation "H" => modelPAWithPredicates parity s

private def nameCode : NTerm→Nat
  | .var i=>Aperture.Batch.encode 0 i
  | .num n=>Aperture.Batch.encode 1 n
  | .shifted i k=>Aperture.Batch.encode 2 (Aperture.Batch.encode i k)

private def nameDecode (a : Nat) : NTerm :=
  match Aperture.Batch.decode a with
  | (0,i)=>.var i
  | (1,n)=>.num n
  | (2,v)=>.shifted (Aperture.Batch.decode v).1 (Aperture.Batch.decode v).2
  | _=>.num 0

private theorem decodeName (t : NTerm) : nameDecode (nameCode t)=t := by
  cases t <;> simp [nameDecode,nameCode]

def modelNames (i : Nat) : M :=
  s.mkTerm ES HE (nameDecode (Aperture.Batch.decode i).1)

theorem modelNamesRepeated (v : M) (F : List Nat) :
    ∃ i,i∉F ∧ modelNames parity s i=v := by
  let t := s.representative ES HE v
  let k := PALogic.PAControls.freshVar F
  refine ⟨Aperture.Batch.encode (nameCode t) k,?_,?_⟩
  · intro h
    have he := PALogic.PAControls.le_maxVar h
    unfold k PALogic.PAControls.freshVar Aperture.Batch.encode at he
    omega
  · unfold modelNames
    rw [Aperture.Batch.decoded,decodeName]
    exact s.representativeExact ES HE v

def emptySetEnv : SEnv A P Q := fun _=>
  ⟨fun _=>False,by
    have h : Def A P Q 1 (fun xs=>(Expr.zero : Expr M 1).eval A xs=Expr.zero.eval A xs) := Def.eq Expr.zero Expr.zero
    have e : (fun xs : Fin 1→M=>¬(Expr.zero : Expr M 1).eval A xs=Expr.zero.eval A xs)=fun _=>False := by
      funext xs;apply propext; simp
    exact e ▸ Def.neg h⟩

local notation "NA" => modelNames parity s
local notation "NS" => emptySetEnv parity s
local notation "NR" => modelNamesRepeated parity s

def paEval {k : Nat} (p : PR k) (xs : Fin k→M) : M :=
  numericEval H NA NS NR p xs

theorem paEvalGraphDef {k : Nat} (p : PR k) : Nonempty (modelGraphDef parity s (paEval parity s p)) :=
  dsetSource parity s (numericEvalDef H NA NS NR p)

theorem paEvalZero {k : Nat} (xs : Fin k→M) : paEval parity s (.zero : PR k) xs=Z :=
  numericZero H NA NS NR xs

theorem paEvalSucc (x : M) : paEval parity s .succ (push x Fin.elim0)=S x :=
  numericSucc H NA NS NR x

theorem paEvalProj {k : Nat} (i : Fin k) (xs : Fin k→M) :
    paEval parity s (.proj i) xs=xs i := numericProj H NA NS NR i xs

theorem paEvalComp {k l : Nat} (f : PR l) (gs : Fin l→PR k) (xs : Fin k→M) :
    paEval parity s (.comp f gs) xs=paEval parity s f (fun i=>paEval parity s (gs i) xs) :=
  numericComp H NA NS NR f gs xs

theorem paEvalRecZ {k : Nat} (b : PR k) (p : PR (k+2)) (tail : Fin k→M) :
    paEval parity s (.recN b p) (push Z tail)=paEval parity s b tail :=
  numericRecZ H NA NS NR b p tail

theorem paEvalRecS {k : Nat} (b : PR k) (p : PR (k+2)) (tail : Fin k→M) (a : M) :
    paEval parity s (.recN b p) (push (S a) tail)=
      paEval parity s p (push (paEval parity s (.recN b p) (push a tail)) (push a tail)) :=
  numericRecS H NA NS NR b p tail a

#print axioms paEvalRecS
#print axioms paEvalGraphDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
