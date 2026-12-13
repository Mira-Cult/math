import Z2DirectStockConditionalEpoch
import Z2CreditNine98Shift
namespace Z2DirectStockConditionalFinal
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockCanonical Z2DirectStockConditionalEpoch
open Z2CreditNine98Shift (shift shiftLeg)
open Z2ExactPackedGrowth Z2PackedRestart NearWarmLink
local notation "raw17" => Z2DirectStockCold.raw

private def oldSeam := C 19 9 (install 2)

theorem bootEq : C 11 9 seedTape = pc oldSeam := by
  congr 1
  funext x
  change seedTape x=paint (install 2) x
  have h : Z2DirectStockInstall.restarted 0 = paint (install 2) := restartPaint 0
  rw [←h,Z2DirectStockInstall.restartWord]
  simp only [Int.ofNat_zero,zero_add,Int.mul_zero]
  unfold seedTape
  split_ifs <;> omega

theorem traces (grow : Grow) (k : Nat) :
    ∃ n d, k≤n ∧ Leg raw17 (Config.blank 0) n d (List.replicate (k+1) 0) ∧ d.status=.running := by
  have oldGraph : Graph 2 (restart 2) oldSeam := graphInstalled 2 (by decide)
  obtain ⟨n,d,hn,e,g⟩ := epochs grow 2 k (by decide) oldGraph
  have run := (bootEq ▸ exactBoot).comp e
  refine ⟨135+n,pc d,by omega,?_,rfl⟩
  simpa [List.replicate_succ] using run

abbrev target := system raw17 0

private theorem basesAgree (c : Config) (n : Nat) :
    (system raw17 22).advance c n=target.advance c n ∧
    (system raw17 22).wordFrom c n=target.wordFrom c n := by
  let M := system raw17 22
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · change M.advance c (n+1)=target.advance c (n+1)
      rw [M.advance_add,target.advance_add,ih.1]
      rfl
    · change M.wordFrom c (n+1)=target.wordFrom c (n+1)
      rw [M.wordFrom_add,target.wordFrom_add,ih.1,ih.2]
      rfl

theorem recurrenceAndPaid (grow : Grow) : PRE0Recurs target ∧ ∀ i, Paid raw17 (target.run i) := by
  constructor
  · intro k
    obtain ⟨n,d,_,leg,_⟩ := traces grow k
    refine ⟨List.replicate k 0,by simp,n,[],?_⟩
    change target.wordFrom (Config.blank 0) n = _
    have eq : List.replicate (k+1) 0=List.replicate k 0++[0] := by rw [List.replicate_add]; rfl
    rw [←(basesAgree (Config.blank 0) n).2]
    simpa [eq] using leg.2
  · have live : LiveOnBlank raw17 0 := by
      intro j
      obtain ⟨n,d,b,leg,run⟩ := traces grow j
      have rn : (target.run n).status=.running := by
        have h : target.run n=d := ((basesAgree (Config.blank 0) n).1).symm.trans leg.1
        rw [h]
        exact run
      exact run_live_of_later raw17 0 b rn
    exact paidOnBlank_of_liveOnBlank raw17 0 live
end Z2DirectStockConditionalFinal
#print axioms Z2DirectStockConditionalFinal.recurrenceAndPaid
