import GradedClocks.SourceAdmission
import ArithmeticCalculus.Elaboration

namespace GradedClocks.Tests.SourceAdmission
open ArithmeticCalculus GradedClocks.Source

-- The ordinary zero comparison has no edges. Its literal WO proof is
-- built with the existing untrusted LK source builder and then checked.
namespace Zero
open Aperture.LK

def pairCode (i x : N) : N :=
  fun g => .add (.mul (.add (i g) (x g)) (.add (i g) (x g))) (i g)
def value (g : R) (i x : N) := mem (pairCode i x) g
def total (g : R) := allN fun i => someN (value g i)
def unique (g : R) := allN fun i => allN fun x => allN fun y =>
  thenF (both (value g i x) (value g i y)) (eq x y)
def bad (g : R) (i x y : N) :=
  both (value g i x) (both (value g (s i) y) (no (eq (s z) z)))
def proofBuilder : D :=
  realI fun g => given (both (total g) (unique g)) fun h =>
    save (fst h) fun t =>
      exE (atN t z) fun x hx =>
        exE (atN t (s z)) fun y hy =>
          exI (fun i => someN fun u => someN fun v => bad g i u v) z
            (exI (fun u => someN fun v => bad g z u v) x
              (exI (bad g z x) y (pair hx (pair hy (atN (pa .succNeZero) z)))))

def code : Aperture.Bridge.PR 2 := .zero
def goal := Aperture.Bridge.WO (Aperture.Formula.formula code)
def proof : Pf := closed proofBuilder

theorem checked : infer (Ctx.empty 2) proof = some ⟨[], [goal]⟩ := by decide

def admitted : ClosedDerivation 2 goal := ⟨proof, checked⟩
def actualInput := inputOfClosed code admitted

theorem retains : actualInput.proof = proof := rfl

theorem accepted : Aperture.Tier.Source.Target.budget? 2 code proof =
    some (Aperture.Tier.Source.Target.budget actualInput) :=
  Aperture.Tier.Source.Target.accepted actualInput

theorem first : Aperture.Failure.Exact (Aperture.Bridge.test code)
    (Aperture.Tier.Source.Target.tree actualInput false) :=
  Aperture.Tier.Source.Target.first actualInput

open Aperture
open Aperture.Tier.Source.Target

theorem exactlyTwoReads (g : Descent.Stream) :
    Descent.reads (tree actualInput false) g = 2 := by
  obtain ⟨m, bad, count⟩ := first g
  have atZero : Failure.Bad (Bridge.test code) g 0 := by
    constructor
    · intro i hi
      omega
    · simp [code, Bridge.test, Bridge.PR.eval]
  simpa [bad.unique atZero] using count

theorem funded :
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program actualInput) (fits actualInput))) Graded.start ∧
    Failure.Exact (Bridge.test code) (tree actualInput false) ∧
    ∀ pulse, Tree.Below (tree actualInput pulse) (Graded.cap (budget actualInput).1 (budget actualInput).2 pulse) :=
  Aperture.Tier.Source.Target.funded actualInput

theorem delivered (g : Descent.Stream) :
    let k := Tier.Factor.used (typed actualInput).proof
    let d := (budget actualInput).2
    let body := Graded.Raw.annotate (program actualInput) (fits actualInput)
    ∃ (m : Nat) (x : Graded.Raw.Value k d) (es xs : List Event),
      Failure.Bad (Bridge.test code) g m ∧ Descent.reads (tree actualInput false) g = m + 2 ∧
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock (budget actualInput).1 d) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (m+2) g ∧
      xs.flatMap Event.answers = Graded.prefixOf (m+2) g :=
  Aperture.Tier.Source.Target.delivered actualInput g

#print axioms checked
#print axioms accepted
#print axioms first
#print axioms exactlyTwoReads
#check funded
#check delivered
#print axioms funded
#print axioms delivered
end Zero

end GradedClocks.Tests.SourceAdmission
