import OperationalController.Physical.AutoPhysicalCount
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source RichGentzen Signed
open RichGentzen.Internal (CutTree)
open WOEditor.Dialogue (History Facts)
open StockLogicalBase (embed)
open Use (label readCell decoded)

namespace Observed
variable {k j x : Nat} {c : Ctx} {a : Fm} {t : CutTree} {H L : History}

theorem subset (e : L ⊆ H) : goal c L a ⊆ goal c H a := by
  intro b m
  rcases occurs.mp m with w | ⟨z,d,v⟩
  · exact occurs.mpr (.inl w)
  · exact occurs.mpr (.inr ⟨z,e d,v⟩)

theorem over (h : t.audit k (goal c H a) = true) : cells t ⊆ H := by
  intro z m
  obtain ⟨b,f,w⟩ := List.mem_filterMap.mp m
  have l := InternalSupport.required (t:=t) ((Bool.and_eq_true _ _ |>.mp h).2) f
  rcases occurs.mp l with (g|rfl) | ⟨u,v,rfl⟩
  · rw [guard g] at w; contradiction
  · contradiction
  · exact Option.some.inj ((decoded u).symm.trans w) ▸ v

theorem reduced (h : t.audit k (goal c H a) = true) :
    t.audit k (goal c (cells t) a) = true := by
  apply (InternalSupport.audit h (subset (over h))).mpr
  intro b e
  have l := InternalSupport.required (t:=t) ((Bool.and_eq_true _ _ |>.mp h).2) e
  rcases occurs.mp l with g | ⟨u,_,rfl⟩
  · exact occurs.mpr (.inl g)
  · exact occurs.mpr (.inr ⟨u,List.mem_filterMap.mpr ⟨_,e,decoded u⟩,rfl⟩)

#print axioms Input.internal
#print axioms internalized
#print axioms over
#print axioms reduced
end Observed
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Package
open Z3Source RichGentzen
open RichGentzen.Internal (CutTree)
open WOEditor (entry)
open WOEditor.Dialogue (History Facts snapshot onList atNumber)
open WOEditor.Fibres.Motor.Pilot (factsTrue)
open Aperture.Model (holds)
open Observed (goal cells)
variable {k j x : Nat} {i : Input k} {t : CutTree} {H : History}

theorem instanceAt : holds (snapshot H) (claim i j) ↔
    ∃ y, (j,y) ∈ H ∧ holds (snapshot H) (atReply i j y) := by
  rw [claim,holds]
  apply exists_congr
  intro y
  rw [question,holds,← atNumber,← atNumber,WOEditor.Cursor.instantiateAt]
  refine and_congr ?_ Iff.rfl
  change WOEditor.Dialogue.listed H (Aperture.Formula.pair
    (Aperture.Formula.num ((snapshot H) .nat) (Aperture.Names.numeral j))
    (Aperture.Formula.num ((snapshot H) .nat) (Aperture.Names.numeral y))) ↔ _
  rw [Tight.num,Tight.num,onList]

theorem wf (i : Input k) (j : Nat) (H : History) :
    (Z3Source.Seq.mk (Facts H) [claim i j]).wf (scope i) = true := by
  have w := (WOEditor.Fibres.Motor.Pilot.Display.facts H).proper i.level
  simp only [Z3Source.Seq.wf,List.all_cons,List.all_nil,demand,Bool.and_self,
    Bool.and_true,List.all_eq_true]
  exact fun a h => WOEditor.Room.formula (embedding i) (w a h)

theorem requiresCell (h : t.audit k (goal (scope i) H (claim i j)) = true) :
    ∃ y, (j,y) ∈ cells t ∧ holds (snapshot (cells t)) (atReply i j y) := by
  apply instanceAt.mp
  apply Classical.byContradiction
  intro a
  apply InternalSupport.valid (wf i j _) (Observed.reduced h) _ (factsTrue _)
  simp [Aperture.Model.side,a]

def read (t : CutTree) := (cells t).head?

theorem read_eq (h : t.audit k (respond i j x).goal = true) :
    read t = some (j,x) := by
  change t.audit k (goal (scope i) [(j,x)] (claim i j)) = true at h
  obtain ⟨y,m,_⟩ := requiresCell h
  have v := Observed.over h
  rw [read]
  cases e : cells t with
  | nil => rw [e] at m; contradiction
  | cons z l =>
    rw [e] at v
    exact congrArg some (List.mem_singleton.mp (v List.mem_cons_self))

theorem audited {u : Tree} (h : u.audit k (respond i j x).goal = true) :
    read (StockLogicalBase.embed u) = some (j,x) := read_eq (internalized h)

theorem output (i : Input k) (j x : Nat) :
    ((Support.needs (respond i j x).result).filterMap Use.readCell).head? = some (j,x) := by
  have h := audited (respond i j x).audited
  rwa [read,cells,InternalSupport.agrees] at h

#print axioms instanceAt
#print axioms requiresCell
#print axioms read_eq
#print axioms audited
#print axioms output
end StockSponsor.Live.Gentzen.Package
