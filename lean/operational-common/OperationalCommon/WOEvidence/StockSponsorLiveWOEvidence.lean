import OperationalCommon.WOCells.StockSponsorLiveWOCells
import OperationalCommon.WOValidity.StockSponsorLiveWOValidity
import OperationalCommon.WOQueries.StockSponsorLiveWOQueries
import OperationalCommon.WOPoint.StockSponsorLiveWOPoint

/-!
**Search terms** · a literal pair of recorded graph facts at every leaf.
Repeated addresses can receive inconsistent replies. Interpret only
recorded cells by a possibly nonfunctional relation.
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
open Batch (encode decode decoded)

variable {L K : History} {r : Query}

def Attested (p : PR 2) (L : History) : Query → Prop
  | .answer w =>
    let (n,v) := decode w
    let (x,y) := decode v
    (n,x) ∈ L ∧ (n+1,y) ∈ L ∧ test p y x ≠ 1
  | .read n f => ∀ x, Attested p ((n,x)::L) (f x)

theorem Attested.answers (h : Attested p L r) : Correct p (Matches L) r := by
  induction r generalizing L with
  | answer w =>
    intro g e
    let z := decode w
    let v := decode z.2
    exact ⟨e (z.1,v.1) h.1,e (z.1+1,v.2) h.2.1,h.2.2⟩
  | read n f ih =>
    intro g e
    apply ih (g n) (h _)
    intro z a
    rcases List.mem_cons.mp a with rfl|v
    · rfl
    · exact e z v

theorem Attested.correct (h : Attested p [] r) : Correct p all r :=
  fun g _ => h.answers g (by simp [Matches])

def listed (L : History) (z : Nat) := ∃ u ∈ L, z = Formula.pair u.1 u.2
def snapshot (L : History) := Model.bind Model.initial .real (listed L)

theorem onList (L : History) (n x : Nat) : listed L (Formula.pair n x) ↔ (n,x) ∈ L := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨⟨i,j⟩,h,e⟩
  change Formula.pair n x = Formula.pair i j at e
  obtain ⟨rfl,rfl⟩ := Formula.pairInj e
  exact h

def instanceBody (w : NumTm) :=
  (Bridge.graph (.var 1) (.var 0)).subst .nat 1 (.num (w.lift 0))

theorem shownAt (L : History) (w : NumTm) (x : Nat) :
    holds (snapshot L) ((instanceBody w).subst .nat 0 (.num (numeral x))) ↔ (address w,x) ∈ L := by
  let ρ := Model.bind (snapshot L) .nat x
  rw [atNumber,instanceBody,substFm ρ .nat 1 _ (.num (w.lift 0)) rfl]
  change listed L (Formula.pair (Formula.num (ρ .nat) (w.lift 0)) x) ↔ _
  rw [show Formula.num (ρ .nat) (w.lift 0) = address w from Model.numLift _ _ _ _]
  exact onList L _ _

theorem extracted (L : History) (p : PR 2) (n x y : Nat)
    (h : holds (Model.bind (Model.bind (Model.bind (snapshot L) .nat n) .nat x) .nat y) (matrix p)) :
    Attested p L (.answer (encode n (encode x y))) := by
  let ρ := Model.bind (Model.bind (Model.bind (snapshot L) .nat n) .nat x) .nat y
  change listed L (Formula.pair n x) ∧ listed L (Formula.pair (n+1) y) ∧
    ¬holds ρ (Formula.formula p) at h
  simp only [Attested,decoded]
  refine ⟨(onList _ _ _).mp h.1,(onList _ _ _).mp h.2.1,?_⟩
  have a : Model.Agree (Formula.formula p) := Model.represent _ _ _
  exact fun b => h.2.2 ((a ρ).mpr ((Formula.formulaSpec p _ _).mpr b))

end Dialogue

end StockSponsor.Live.WOEditor
