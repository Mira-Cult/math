import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseComposition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PRRepresentation
open PALogic.PRRepresentation.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def valueArgsPR {n:Nat}(p:PR n)(ts:Fin n→Term):PR 1:=.comp p (fun i=>termPR (ts i))
theorem valueArgsExact {n:Nat}(p:PR n)(ts:Fin n→Term)(e:M):
    at1 (valueArgsPR p ts) e=eval p (fun i=>val (ts i) e):=by
  unfold valueArgsPR at1;rw [Equations.comp];rfl
def neqBit {k:Nat}(a b:PR k):PR k:=eqIf a b .zero (constant 1)
theorem neqBitExact {k:Nat}(a b:PR k)(v:Fin k→M):
    eval (neqBit a b) v=O↔eval a v≠eval b v:=by
  unfold neqBit;rw [eqIfE',Equations.zero,constE]
  change (if eval a v=eval b v then Z else (O:M))=O↔_
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]

def initBadPR {n:Nat}(base:PR n)(ts:Fin n→Term)(b c:Term):PR 1:=
  neqBit (betaReadPR (termPR b) (termPR c) .zero) (valueArgsPR base ts)
theorem initBadExact {n:Nat}(base:PR n)(ts:Fin n→Term)(b c:Term)(e:M):
    at1 (initBadPR base ts b c) e=O↔betaReadM (val b e) (val c e) Z≠eval base (fun i=>val (ts i) e):=by
  unfold initBadPR at1
  rw [neqBitExact,betaReadExact,Equations.zero]
  change betaReadM (val b e) (val c e) Z≠at1 (valueArgsPR base ts) e↔_
  rw [valueArgsExact]

def badStepPR {n:Nat}(step:PR (n+2))(ts:Fin n→Term)(b c:Term):PR 2:=
  let i:=PR.proj (0:Fin 2)
  let e:=PR.proj (1:Fin 2)
  let B:=one (termPR b) e
  let C:=one (termPR c) e
  let u:=betaReadPR B C i
  let v:=betaReadPR B C (inc i)
  neqBit (.comp step (Fin.cases u (Fin.cases i (fun j=>one (termPR (ts j)) e)))) v
theorem badStepExact {n:Nat}(step:PR (n+2))(ts:Fin n→Term)(b c:Term)(i e:M):
    at2 (badStepPR step ts b c) i e=O↔
      eval step (push (betaReadM (val b e) (val c e) i) (push i (fun j=>val (ts j) e)))≠betaReadM (val b e) (val c e) (S i) := by
  unfold badStepPR at2
  rw [neqBitExact,Equations.comp,betaReadExact,oneE,oneE,Equations.proj,incE,Equations.proj]
  have eq:(fun j:Fin (n+2) =>
      eval (Fin.cases
        (betaReadPR (one (termPR b) (PR.proj (1:Fin 2))) (one (termPR c) (.proj 1)) (.proj 0))
        (Fin.cases (.proj 0) (fun j=>one (termPR (ts j)) (.proj 1))) j) (push i (push e Fin.elim0)))=
      push (betaReadM (val b e) (val c e) i) (push i (fun j=>val (ts j) e)):=by
    funext j
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>?_) j) j
    · simp only [Fin.cases_zero,betaReadExact,oneE,Equations.proj];rfl
    · simp only [Fin.cases_succ,Fin.cases_zero,Equations.proj];rfl
    · simp only [Fin.cases_succ,oneE,Equations.proj];rfl
  rw [eq]
  rfl

def badIndexPR {n:Nat}(step:PR (n+2))(ts:Fin n→Term)(b c N:Term):PR 1:=
  two (selectWithin (badStepPR step ts b c)) (termPR N) (.proj 0)
theorem badIndexExact {n:Nat}(step:PR (n+2))(ts:Fin n→Term)(b c N:Term)(e:M)
    (h:∃ i:M,i<ₚval N e∧at2 (badStepPR step ts b c) i e=O):
    let j:=at1 (badIndexPR step ts b c N) e
    j<ₚval N e∧at2 (badStepPR step ts b c) j e=O := by
  dsimp only
  obtain ⟨i,hi,ok⟩:=h
  let p:=badStepPR step ts b c
  let t:=val N e
  let j:=at1 (badIndexPR step ts b c N) e
  have law:j=P (selectedM p (S t) e):=by
    change at1 (two (selectWithin p) (termPR N) (.proj 0)) e=P (selectedM p (S t) e)
    unfold at1
    rw [twoE,Equations.proj]
    change at2 (selectWithin p) t e=P (selectedM p (S t) e)
    unfold at2 selectWithin selectedM
    rw [oneE,twoE,incE,Equations.proj,Equations.proj]
    rfl
  have nz:selectedM p (S t) e≠Z:=by
    intro z
    have no:= (selectedInvariant p e (S t)).1 z
    exact earlierRejects _ _ _ _ ok (leTrans hi (leStep _)) no
  have sel:at2 (leastAccept p) j e=O:=by rw [law];exact (selectedInvariant _ _ _).2.2 nz
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  have le:j≤ₚi:=(leOrLt _ _).resolve_right (fun lt=>earlierRejects _ _ _ _ ok lt early)
  exact ⟨leTrans (leSucc le) hi,good⟩
def stepGuardPR {n:Nat}(step:PR (n+2))(ts:Fin n→Term)(b c:Term)(I:Nat):PR 1:=
  two (badStepPR step ts b c) (termPR (.var I)) (.proj 0)
theorem stepGuardExact {n:Nat}(step:PR (n+2))(ts:Fin n→Term)(b c:Term)(I:Nat)(e:M):
    at1 (stepGuardPR step ts b c I) e=O↔
      eval step (push (betaReadM (val b e) (val c e) (val (.var I) e)) (push (val (.var I) e) (fun j=>val (ts j) e)))≠
      betaReadM (val b e) (val c e) (S (val (.var I) e)) := by
  unfold stepGuardPR at1
  rw [twoE,Equations.proj]
  exact badStepExact _ _ _ _ _ _
def lastBadPR (b c N out:Term):PR 1:=
  neqBit (betaReadPR (termPR b) (termPR c) (termPR N)) (termPR out)
theorem lastBadExact (b c N out:Term)(e:M):at1 (lastBadPR b c N out) e=O↔betaReadM (val b e) (val c e) (val N e)≠val out e:=by
  unfold lastBadPR at1
  rw [neqBitExact,betaReadExact]
  rfl
/-- Failure of actual recursion graph with wrong output and arbitrary
proposed beta trace. Either first cell is wrong, some bounded consecutive
transition is wrong (literal least PR selector), or final cell differs. -/
theorem recMismatch {n:Nat}(base:PR n)(step:PR (n+2))(ts:Fin n→Term)(b c N out:Term)(e:M)
    (h:eval (.recN base step) (push (val N e) (fun i=>val (ts i) e))≠val out e):
    at1 (initBadPR base ts b c) e=O∨
    (∃i:M,i<ₚval N e∧at2 (badStepPR step ts b c) i e=O)∨at1 (lastBadPR b c N out) e=O := by
  by_contra no
  push Not at no
  have i0:betaReadM (val b e) (val c e) Z=eval base (fun j=>val (ts j) e):=by
    by_contra hn;exact no.1 ((initBadExact _ _ _ _ _).mpr hn)
  have st:∀ i:M,i<ₚval N e→∃u v:M,betaReadM (val b e) (val c e) i=u∧
      betaReadM (val b e) (val c e) (S i)=v∧eval step (push u (push i (fun j=>val (ts j) e)))=v:=by
    intro i hi
    have ee:eval step (push (betaReadM (val b e) (val c e) i) (push i (fun j=>val (ts j) e)))=betaReadM (val b e) (val c e) (S i):=by
      by_contra hn;exact no.2.1 i hi ((badStepExact _ _ _ _ _ _).mpr hn)
    exact ⟨_,_,rfl,rfl,ee⟩
  have last:betaReadM (val b e) (val c e) (val N e)=val out e:=by
    by_contra hn;exact no.2.2 ((lastBadExact _ _ _ _ _).mpr hn)
  exact h (betaRecSound _ _ _ _ _ _ _ i0 st last)
#print axioms badIndexExact
#print axioms recMismatch
end PALogic.Spec.PA.Signed.FalsePlan
