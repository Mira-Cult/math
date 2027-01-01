import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleCell
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskLocal
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProof
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof (D S)
variable {B : Bank} {Γ : Sequent} {history : PR 2} {op : PR 3}
noncomputable def taskCellSpecR (parity : GraphParity (runtimeTruth history op))
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (oracle : Nat) (W F C : Formula) (root k z e : NTerm) (tag : Nat) (ρ : Nat→NTerm)
    (h : (tag,C)∈oracleTasks 1 F)
    (hC : ReadyProof.D B history op Γ (entryCorrect ltSymbol eqSymbol (analyticEntryTemplate eqSymbol oracle W F) root k z ρ))
    (hG : ReadyProof.D B history op Γ (keyGraph tag e k)) :
    ReadyProof.D B history op Γ (taskSpec eqSymbol oracle (W.subst (subLift ρ)) C e z) :=
  ⟨taskCellSpec parity ltSymbol eqSymbol oracle hLt hEq W F C root k z e tag ρ h hC.val hG.val,
   by apply taskCellSpec_ready <;> first | exact hC.property | exact hG.property⟩
noncomputable def bitCellSpecR (parity : GraphParity (runtimeTruth history op))
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (oracle : Nat) (W F : Formula) (root k z e : NTerm) (ρ : Nat→NTerm)
    (hC : ReadyProof.D B history op Γ (entryCorrect ltSymbol eqSymbol (analyticEntryTemplate eqSymbol oracle W F) root k z ρ))
    (hG : ReadyProof.D B history op Γ (keyGraph 0 e k)) :
    ReadyProof.D B history op Γ (bitSpec eqSymbol (W.subst (subLift ρ)) e z) :=
  ⟨bitCellSpec parity ltSymbol eqSymbol oracle hLt hEq W F root k z e ρ hC.val hG.val,
   by apply bitCellSpec_ready <;> first | exact hC.property | exact hG.property⟩
def useTwoR {A C E : Formula} (d : ReadyProof.D B history op [A,C] E)
    (ha : ReadyProof.D B history op Γ A) (hc : ReadyProof.D B history op Γ C) : ReadyProof.D B history op Γ E :=
  ⟨useTwo d.val ha.val hc.val,by apply useTwo_ready <;> first | exact d.property | exact ha.property | exact hc.property⟩

def taskTruthR (oracle : Nat) (W F : Formula) (e z : NTerm)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (hS : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W F e z))
    (hA : ReadyProof.D B history op Γ (active ltSymbol z)) :
    ReadyProof.D B history op Γ (envEvalOracle F oracle W e) :=
  ⟨taskTruth ltSymbol eqSymbol oracle W F e z hLt hEq hS.val hA.val,
    by apply taskTruth_ready <;> first | exact hS.property | exact hA.property⟩

def taskActivityR (oracle : Nat) (W F : Formula) (e z : NTerm)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (hS : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W F e z))
    (hA : ReadyProof.D B history op Γ (envEvalOracle F oracle W e)) :
    ReadyProof.D B history op Γ (active ltSymbol z) :=
  ⟨taskActivity ltSymbol eqSymbol oracle W F e z hLt hEq hS.val hA.val,
    by apply taskActivity_ready <;> first | exact hS.property | exact hA.property⟩

def taskConjLeftR (oracle : Nat) (W A C : Formula) (e x y : NTerm)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (hS : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W (.conj A C) e x))
    (hA : ReadyProof.D B history op Γ (active ltSymbol x))
    (hC : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W A e y)) :
    ReadyProof.D B history op Γ (active ltSymbol y) :=
  ⟨taskConjLeft ltSymbol eqSymbol oracle W A C e x y hLt hEq hS.val hA.val hC.val,
    by apply taskConjLeft_ready <;> first | exact hS.property | exact hA.property | exact hC.property⟩

def taskConjRightR (oracle : Nat) (W A C : Formula) (e x y : NTerm)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (hS : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W (.conj A C) e x))
    (hA : ReadyProof.D B history op Γ (active ltSymbol x))
    (hC : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W C e y)) :
    ReadyProof.D B history op Γ (active ltSymbol y) :=
  ⟨taskConjRight ltSymbol eqSymbol oracle W A C e x y hLt hEq hS.val hA.val hC.val,
    by apply taskConjRight_ready <;> first | exact hS.property | exact hA.property | exact hC.property⟩

def taskAllChildR (oracle : Nat) (W C : Formula) (e a e' x y : NTerm)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (hS : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W (.all C) e x))
    (hA : ReadyProof.D B history op Γ (active ltSymbol x))
    (hG : ReadyProof.D B history op Γ (graphAtom envConsPR [a,e] e'))
    (hC : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W C e' y)) :
    ReadyProof.D B history op Γ (active ltSymbol y) :=
  ⟨taskAllChild ltSymbol eqSymbol oracle W C e a e' x y hLt hEq hS.val hA.val hG.val hC.val,
    by apply taskAllChild_ready <;> first | exact hS.property | exact hA.property | exact hG.property | exact hC.property⟩

def taskOracleLiteralR (parity : GraphParity (runtimeTruth history op)) (oracle : Nat) (W : Formula) (t e a x y : NTerm) (b : Bool)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (hS : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle W (.row oracle t b) e x))
    (hA : ReadyProof.D B history op Γ (active ltSymbol x))
    (hG : ReadyProof.D B history op Γ (graphAtom (envTermPR t) [e] a))
    (hC : ReadyProof.D B history op Γ (bitSpec eqSymbol W a y)) :
    ReadyProof.D B history op Γ (if b then active ltSymbol y else .arith eqSymbol [y,.num 0] true) :=
  ⟨taskOracleLiteral parity ltSymbol eqSymbol oracle W t e a x y b hLt hEq hS.val hA.val hG.val hC.val,
    by apply taskOracleLiteral_ready <;> first | exact hS.property | exact hA.property | exact hG.property | exact hC.property⟩

end ParameterFreeReaders.Buchholz.ID.ND
