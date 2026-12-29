import OperationalCommon.WOEvidence.StockSponsorLiveWOEvidence

set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.Live.WOEditor.Fibres
namespace Motor.Pilot
open Aperture
open Bridge (PR test)
open Batch (encode decode decoded)
open Z3Source (Pf Ctx Fm infer)
open Names (numeral)
open Dialogue (Attested History Facts snapshot onList extracted num)
open Model (holds add)
variable {p : PR 2} {H : History} {Q : Pf}

def Failure (p : PR 2) (H : History) :=
  ∃ n x y, (n,x) ∈ H ∧ (n+1,y) ∈ H ∧ test p y x ≠ 1

/-- Drop totality. The finite snapshot can have missing addresses and
even conflicting entries. Its graph is exactly the given relation. -/
theorem factsTrue (H : History) : Model.side (holds (snapshot H)) (Facts H) := by
  intro f e
  obtain ⟨⟨i,x⟩,h,rfl⟩ := List.mem_map.mp e
  change Dialogue.listed H (Formula.pair (Formula.num ((snapshot H) .nat) (numeral i))
    (Formula.num ((snapshot H) .nat) (numeral x)))
  rw [num,num]
  exact (onList _ _ _).mpr h

theorem findFailure (e : holds (snapshot H) (output p)) : Failure p H := by
  obtain ⟨i,x,y,b⟩ := e
  have c := extracted H p i x y b
  simp only [Attested,decoded] at c
  exact ⟨i,x,y,c⟩

/-- No restriction on cuts, rule heads, proof depth or proof width. -/
theorem mustFail {c : Ctx} (e : infer c Q = some ⟨Facts H,[output p]⟩) :
    Failure p H := by
  apply findFailure
  apply Classical.byContradiction
  intro b
  exact Model.sound e (snapshot H) (factsTrue H) (add.mpr ⟨b,by simp [Model.side]⟩)

#print axioms mustFail
end Motor.Pilot
end StockSponsor.Live.WOEditor.Fibres
