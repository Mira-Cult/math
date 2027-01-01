import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem compose7E {k:Nat}(f:PR 7)(a b c d e h i:PR k)(v:Fin k→M):
    eval (compose7 f a b c d e h i) v=
      eval f (push (eval a v) (push (eval b v) (push (eval c v) (push (eval d v)
        (push (eval e v) (push (eval h v) (push (eval i v) Fin.elim0))))))) := by
  unfold compose7
  rw [Equations.comp]
  congr 1
  funext x
  exact Fin.cases rfl (fun a=>Fin.cases rfl (fun b=>Fin.cases rfl (fun c=>Fin.cases rfl
    (fun d=>Fin.cases rfl (fun e=>Fin.cases rfl (fun h=>Fin.cases rfl (fun i=>i.elim0) h) e) d) c) b) a) x

def cellTuple (q table N j w:M):Fin 3→M:=push (pairN q (pairN table N)) (push j (push w Fin.elim0))

theorem tableReadUnfold (w n i:M):tableRead w n i=
    Aperture.PRA.Packed.head (Aperture.PRA.Packed.run tails (P n⊖ₚi) w) := by
  unfold tableRead tableReadPR at3
  rw [Aperture.PRA.Packed.Course.lookupExact,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem dispatchOldExact (p i:PR 3)(q table N j w:M):
    eval (dispatchOld p i) (cellTuple q table N j w)=
      tableRead (tableRead table q (eval p (cellTuple q table N j w))) (S N)
        (eval i (cellTuple q table N j w)) := by
  unfold dispatchOld
  dsimp only
  simp only [Aperture.PRA.Packed.Course.lookupExact,incE,oneE,Equations.proj]
  have e:cellTuple q table N j w 0=pairN q (pairN table N):=rfl
  rw [e]
  simp only [fE,gE,fstPair,sndPair,tableReadUnfold]

def resultM (r n s:M):M:=pairN r (pairN n s)
def getRule (r:M):M:=F r
def getNext (r:M):M:=F (G r)
def getReceipt (r:M):M:=G (G r)

theorem resultFields (r n s:M):getRule (resultM r n s)=r∧getNext (resultM r n s)=n∧getReceipt (resultM r n s)=s := by
  simp [resultM,getRule,getNext,getReceipt,fstPair,sndPair]
theorem evalGetRule {k:Nat}(p:PR k)(v:Fin k→M):eval (one resultRule p) v=getRule (eval p v) := by
  rw [oneE];rfl
theorem evalGetNext {k:Nat}(p:PR k)(v:Fin k→M):eval (one resultNext p) v=getNext (eval p v) := by
  rw [oneE];unfold resultNext at1;rw [oneE,fE];rfl
theorem evalGetReceipt {k:Nat}(p:PR k)(v:Fin k→M):eval (one resultReceipt p) v=getReceipt (eval p v) := by
  rw [oneE];unfold resultReceipt at1;rw [oneE,gE];rfl
theorem evalCoreResult {k:Nat}(r n s:PR k)(v:Fin k→M):
    eval (coreResult r n s) v=resultM (eval r v) (eval n v) (eval s v) := by
  unfold coreResult resultM
  rw [pairE,pairE]
#print axioms dispatchOldExact
#print axioms evalCoreResult
end PALogic.Spec.PA.Signed.Preproof
