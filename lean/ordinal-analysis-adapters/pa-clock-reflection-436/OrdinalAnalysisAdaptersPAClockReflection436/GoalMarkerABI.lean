import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptGoalEntry
import OrdinalAnalysisAdaptersPAClockReflection436.MarkerEnvGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] verifyPR
attribute [local instance] Classical.propDecidable

/-- The first four marker tags retain the formula code, required input,
and selected witness independently of the proof. Tag 4 is the ordinary
finite occurrence-table marker. No truth test of an unbounded existential
is performed; its actual selected proof witness is checked. -/
def entryData (f n z:M):M:=pairN f (pairN n z)
def entryMark (tag:Nat)(f n z:M):M:=pairN (lit tag) (entryData f n z)
def graphMark (m:M):M:=pairN (lit 4) m
def entryDataPR {k:Nat}(f n z:PR k):PR k:=pair f (pair n z)
def entryEnv0PR {k:Nat}(f:PR k):PR k:=putPR 0 f .zero
def entryEnvNPR {k:Nat}(f n:PR k):PR k:=putPR goalN n (entryEnv0PR f)
def entryEnvZPR {k:Nat}(f n z:PR k):PR k:=putPR goalZ z (entryEnvNPR f n)
def entryF : PR 1:=first
def entryN : PR 1:=one first second
def entryZ : PR 1:=one second second

def entryLiteral (tag:Nat):PR 1:=
  match tag with
  |0=>positivePR (one second (one templateCodePR entryF))
  |1=>one (signedGroundPR true (.ex goalZ goalGraph)) (entryEnvNPR entryF entryN)
  |2=>one (signedGroundPR false (.all goalZ (.neg goalGraph))) (entryEnvNPR entryF entryN)
  |3=>one (signedGroundPR false (.neg goalGraph)) (entryEnvZPR entryF entryN entryZ)
  |_=>.zero
def goalMarkLiteralPR : PR 1:=
  let tag:=first
  let d:=second
  eqIf tag (constant 0) (one (entryLiteral 0) d)
    (eqIf tag (constant 1) (one (entryLiteral 1) d)
      (eqIf tag (constant 2) (one (entryLiteral 2) d)
        (eqIf tag (constant 3) (one (entryLiteral 3) d)
          (eqIf tag (constant 4) (one (markLiteralPR goalRows) d) .zero))))
theorem entryEnv0Exact {k:Nat}(f:PR k)(a:Fin k→M):
    eval (entryEnv0PR f) a=put 0 (eval f a) Z:=by unfold entryEnv0PR;rw [putExact,Equations.zero]
theorem entryEnvNExact {k:Nat}(f n:PR k)(a:Fin k→M):
    eval (entryEnvNPR f n) a=put goalN (eval n a) (put 0 (eval f a) Z):=by
  unfold entryEnvNPR;rw [putExact,entryEnv0Exact]
theorem entryEnvZExact {k:Nat}(f n z:PR k)(a:Fin k→M):
    eval (entryEnvZPR f n z) a=goalEnv (eval f a) (eval n a) (eval z a):=by
  unfold entryEnvZPR goalEnv;rw [putExact,entryEnvNExact]
theorem entryFields (f n z:M):
    at1 entryF (entryData f n z)=f∧at1 entryN (entryData f n z)=n∧at1 entryZ (entryData f n z)=z:=by
  constructor
  · unfold entryF entryData;rw [fE,fstPair]
  · constructor
    · unfold entryN entryData at1;rw [oneE];change F (G (pairN f (pairN n z)))=n;rw [sndPair,fstPair]
    · unfold entryZ entryData at1;rw [oneE];change G (G (pairN f (pairN n z)))=z;rw [sndPair,sndPair]
theorem entryLiteral0 (f n z:M):at1 (entryLiteral 0) (entryData f n z)=goalStart f:=by
  simp only [entryLiteral,goalStart,at1]
  unfold positivePR
  rw [pairE,Equations.zero,oneE,oneE]
  change pairN Z (G (at1 templateCodePR (at1 entryF (entryData f n z))))=_
  rw [(entryFields f n z).1];rfl
theorem entryLiteral1 (f n z:M):at1 (entryLiteral 1) (entryData f n z)=goalAfterN f n:=by
  simp only [entryLiteral,at1]
  rw [oneE,entryEnvNExact]
  change at1 (signedGroundPR true (.ex goalZ goalGraph)) (put goalN (at1 entryN (entryData f n z)) (put 0 (at1 entryF (entryData f n z)) Z))=_
  rw [(entryFields f n z).1,(entryFields f n z).2.1,signedGroundExact];rfl
theorem entryLiteral2 (f n z:M):at1 (entryLiteral 2) (entryData f n z)=goalBeforeZ f n:=by
  simp only [entryLiteral,at1]
  rw [oneE,entryEnvNExact]
  change at1 (signedGroundPR false (.all goalZ (.neg goalGraph))) (put goalN (at1 entryN (entryData f n z)) (put 0 (at1 entryF (entryData f n z)) Z))=_
  rw [(entryFields f n z).1,(entryFields f n z).2.1,signedGroundExact];rfl
theorem entryLiteral3 (f n z:M):at1 (entryLiteral 3) (entryData f n z)=goalAfterZ f n z:=by
  simp only [entryLiteral,at1]
  rw [oneE,entryEnvZExact]
  change at1 (signedGroundPR false (.neg goalGraph)) (goalEnv (at1 entryF (entryData f n z)) (at1 entryN (entryData f n z)) (at1 entryZ (entryData f n z)))=_
  rw [(entryFields f n z).1,(entryFields f n z).2.1,(entryFields f n z).2.2,signedGroundExact];rfl

#print axioms entryLiteral0
#print axioms entryLiteral3
end PALogic.Spec.PA.Signed.FalsePlan
