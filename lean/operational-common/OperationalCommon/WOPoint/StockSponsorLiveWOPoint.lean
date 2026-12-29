import OperationalCommon.WOPrune.StockSponsorLiveWOPrune
import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureKBAdapter
import GradedClocks.Internal.ApertureKB
import GradedClocks.Internal.ApertureAddressed


/-!
**Search terms** · exact addressed dialogue thresholds for one sequent.
The only label supplied at a leaf encodes the three numerals, and
the projection keeps repeated and backward reads.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Dialogue

open Model (holds add substFm term)
open Batch (Oracle)
open Names (numeral)

variable {k : Nat} {p : PR 2} {t u : Tree Nat} {D : Ctx} {q : Z3Source.Seq}
  {a : Fm} {U V : Rounds.InputSet}


open Addressed (Query project task)
open Batch (decode encode decoded)

def Answers (p : PR 2) (g : Oracle) (w : Nat) :=
  let (n,v) := decode w
  let (x,y) := decode v
  g n = x ∧ g (n+1) = y ∧ test p y x ≠ 1

def Correct (p : PR 2) (U : Rounds.InputSet) (q : Query) :=
  ∀ g, U g → Answers p g (task q g)

theorem out (e : Reads p U t) : ∃ q, Correct p U q ∧ project q = t := by
  induction t generalizing U with
  | leaf =>
    obtain ⟨n,x,y,h⟩ := e
    refine ⟨.answer (encode n (encode x y)),?_,rfl⟩
    intro g a
    simpa only [task,Answers,decoded] using h g a
  | node f ih =>
    obtain ⟨j,h⟩ := e
    let next := fun x => Classical.choose (ih x (h x))
    have a (x) : Correct p (cell U j x) (next x) ∧ project (next x) = f x :=
      Classical.choose_spec (ih x (h x))
    refine ⟨.read j next,fun g u => (a (g j)).1 g ⟨u,rfl⟩,?_⟩
    exact congrArg Tree.node (funext fun x => (a x).2)

theorem back {q : Query} (e : Correct p U q) : Reads p U (project q) := by
  induction q generalizing U with
  | answer w =>
    let z := decode w
    exact ⟨z.1,(decode z.2).1,(decode z.2).2,e⟩
  | read n f ih =>
    refine ⟨n,fun x => ih x ?_⟩
    intro g h
    have v := e g h.1
    rwa [task,h.2] at v

theorem exact (p : PR 2) (U : Rounds.InputSet) (t : Tree Nat) :
    Reads p U t ↔ ∃ q, Correct p U q ∧ project q = t :=
  ⟨out,by rintro ⟨q,e,rfl⟩; exact back e⟩

theorem threshold (h : 2 ≤ k) (p : PR 2) (t : Tree Nat) :
    (∃ u, Normal k (Ctx.empty k) ⟨[],[sentence p]⟩ u ∧ u ≼ t) ↔
      ∃ q, Correct p all q ∧ project q ≼ t := by
  rw [sentencePoint h]
  constructor
  · rintro ⟨u,d,a⟩
    obtain ⟨q,e,rfl⟩ := out d
    exact ⟨q,e,a⟩
  · rintro ⟨q,d,a⟩
    exact ⟨_,back d,a⟩

#print axioms threshold

end Dialogue

end StockSponsor.Live.WOEditor
