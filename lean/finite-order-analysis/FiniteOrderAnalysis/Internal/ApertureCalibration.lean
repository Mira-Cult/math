import FiniteOrderAnalysis.Internal.ApertureTransition
import FiniteOrderAnalysis.Internal.ApertureReceipt
import FiniteOrderAnalysis.Internal.ApertureScope

/-! Concrete arithmetic instances of the full clock history order.
The checker, the closed formula and its external truth are unconditional.
A Z₃ derivation of that formula is a separate, per-width input. -/
namespace Aperture.Code
open Bridge KB Batch Descent Tree Formula

def program (d : Nat) : PR 2 := checkerCode transition d

theorem programExact (d y x : Nat) : test (program d) y x = checker d y x :=
  checkerCodeExact transition d y x

noncomputable def historyOrder (d : Nat) := order (Q true d)

theorem decides (d y x : Nat) : test (program d) y x =
    if (historyOrder d).lt y x then 1 else 0 :=
  (programExact d y x).trans (checkerExact d y x)

def sentence (d : Nat) := WO (formula (program d))

theorem closed (d : Nat) : (sentence d).wf Z3Source.Ctx.z3 = true := closedWO _

theorem externalTruth (d : Nat) (v : Val) (S : Sets) : holds v S (sentence d) := by
  apply (wellOrderFormula _ _ _).mpr
  intro g
  obtain ⟨m,_,fail⟩ := Addressed.hasFailure (historyOrder d) g
  exact ⟨m,by rw [decides,ite_eq_right fail]; decide⟩

-- No source certificate or translation is required for the lower bound
-- as an external statement about this specific PR strict well-order.
theorem historyStrict (d : Nat) :
    Q true d ≼ descent (historyOrder d) ∧ Earlier (Q true d) (descent (historyOrder d)) := by
  have sub := compareRanks (historyOrder d) (labelBound (labels (Q true d)))
    (checkCovers (historyOrder d) (label []))
  exact ⟨Tree.trans sub (child _ _),fun rev =>
    strict (check (historyOrder d)) (label []) (Tree.trans rev sub)⟩

theorem historyTasks (d : Nat) :
    let t := descent (historyOrder d)
    Earlier (Q true d) t ∧ Strategy.Exact (path diagonal (receipt diagonal) t 0 0) t ∧
    Strategy.Exact (path diagonal (Batch.bit diagonal) t 0 0) t :=
  ⟨(historyStrict d).2, Strategy.exactService (receiptSep _) _,
    Strategy.exactService (bitSep _) _⟩

def Proved (d : Nat) (p : Z3Source.Pf) :=
  Z3Source.infer Z3Source.Ctx.z3 p = some ⟨[],[sentence d]⟩

def input (d : Nat) (p : Z3Source.Pf) (h : Proved d p) : Input formula :=
  ⟨program d,p,h⟩

noncomputable def exampleAt (d : Nat) (p : Z3Source.Pf) (h : Proved d p) : Example formula :=
  ⟨input d p h,historyOrder d,decides d⟩

theorem instanceBound (s : Stages formula) (d : Nat) (p : Z3Source.Pf) (h : Proved d p) :
    let i := input d p h
    let t := descent (historyOrder d)
    Raw.runTree (s.program i) (s.fitsIndex i) false = t ∧
    Earlier (Q true d) t ∧ t ≼ cap (s.index i) false :=
  ⟨transfer s (exampleAt d p h),(historyStrict d).2,cofinal s (exampleAt d p h)⟩

def EachProof := ∀ d, ∃ p, Proved d p

theorem generated (cert : EachProof) : KB.Generated formula := by
  intro d
  obtain ⟨p,h⟩ := cert d
  exact ⟨input d p h,programExact d⟩

theorem ceiling (s : Stages formula) (cert : EachProof) (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u :=
  sameCeiling s (generated cert) full u

#print axioms programExact
#print axioms externalTruth
#print axioms historyTasks
#print axioms instanceBound
#print axioms ceiling

-- Cofinality in the width index suffices. This weaker premise need
-- not supply a certificate for every history order.
def CofinalProofs := ∀ n, ∃ d ≥ n, ∃ p, Proved d p

theorem cofinalOfEach (h : EachProof) : CofinalProofs :=
  fun n => ⟨n,Nat.le_refl _,h n⟩

theorem grows {n d : Nat} (le : n ≤ d) (full : Bool) :
    Q full n ≼ Q true d := by
  have own : Q full n ≼ Q true n := by
    cases full
    · clear le
      induction n with
      | zero => exact fullBound _
      | succ n ih =>
        intro i
        refine ⟨i,?_⟩
        by_cases e : i = 0
        · simp only [e,ite_true]; exact ih
        · simp only [ite_eq_right e]; exact fullBound _
    · exact Tree.refl _
  induction le with
  | refl => exact own
  | step le ih => exact Tree.trans ih (increasing _ true).1

theorem historyCeiling (s : Stages formula) (cert : CofinalProofs)
    (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ d p, Proved d p → descent (historyOrder d) ≼ u := by
  rw [limitSpec]
  constructor
  · intro bound d p h
    have le := (instanceBound s d p h).2.2
    cases full with
    | false => exact Tree.trans le (Tree.trans (capQ _ _) (bound _))
    | true => exact Tree.trans le (Tree.trans (fullBound _) (Tree.trans (capQ _ _) (bound _)))
  · intro bound n
    obtain ⟨d,le,p,h⟩ := cert n
    exact Tree.trans (grows le full) (Tree.trans (historyStrict d).1 (bound d p h))

theorem cofinalTask (s : Stages formula) (cert : CofinalProofs)
    (full : Bool) (n : Nat) :
    ∃ d ≥ n, ∃ p, ∃ h : Proved d p,
      let i := input d p h
      let t := descent (historyOrder d)
      Earlier (Q full n) t ∧ t ≼ cap (s.index i) false ∧
      Raw.runTree (s.program i) (s.fitsIndex i) false = t ∧
      Strategy.Exact (path diagonal (Batch.bit diagonal) t 0 0) t ∧
      Strategy.Exact (path diagonal (receipt diagonal) t 0 0) t := by
  obtain ⟨d,le,p,h⟩ := cert n
  obtain ⟨eq,lt,bound⟩ := instanceBound s d p h
  exact ⟨d,le,p,h,fun rev => lt (Tree.trans rev (grows le full)),bound,eq,
    (historyTasks d).2.2,(historyTasks d).2.1⟩

theorem cofinalCeiling (s : Stages formula) (cert : CofinalProofs)
    (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u := by
  rw [← strictInputs]
  constructor
  · intro hi e
    have bound := (limitSpec full u).mp hi (s.index e.toInput)
    have le := cofinal s e
    cases full with
    | false => exact Tree.trans le (Tree.trans (capQ _ _) bound)
    | true => exact Tree.trans le (Tree.trans (fullBound _) (Tree.trans (capQ _ _) bound))
  · intro bound
    exact (historyCeiling s cert full u).mpr fun d p h => bound (exampleAt d p h)

#print axioms cofinalCeiling
#print axioms historyCeiling
#print axioms cofinalTask
end Aperture.Code
