import StockModelIndexedAudit
import StockModelCompilerMenu
import StockModelCompilerAtlasBounds

/-! Forward quantifier-free audit of the actual historical compiler atlas.
Every reached cell has a truly parsed original subproof and enough room
for every real next child in the reverse heap. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerAtlasValid
open Bridge Code
open StockModelSourceGrammar (Parsed)
open StockSponsorSourceWordCheck (parsePR)
open StockModelCompilerAtlas (scopeStep atlasPR askAt)
open StockModelCompilerMenu (Packet packet)
open StockModelCompilerAtlasBounds (dn spread child_fits address_fits mono_rank spread_zero)
open StockModelReverseHeap (child)
open StockModelIndexedAudit (localScore every_row)
open StockModelInferTableAt (result)
variable {M : Type} [Ops M] [Model M]

def spreadPR : PR 2 := iterate dn
def capPR : PR 1 := two spreadPR (one first (.proj 0)) (inc (inc .zero))

def score : PR 3 :=
  let j := PR.proj 0
  let v := PR.proj 1
  let root := PR.proj 2
  let p := one first (one pred v)
  let n := two spreadPR p (inc j)
  let b := one capPR root
  chooseZero v .zero
    (eqIf (one (parsePR .proof) p) (inc .zero)
      (chooseZero (sub n b) .zero (inc .zero)) (inc .zero))

theorem cap_eval (x : M) : at1 capPR x = StockModelCompilerAtlasBounds.cap (F x) := by
  unfold at1 capPR
  rw [twoE,oneE,incE,incE,Equations.zero,Equations.proj,fE]
  rfl

theorem score_exact (r i w : M) :
    at3 score i w r = Z ↔ (w ≠ Z → Parsed .proof (F (P w)) ∧ spread (F (P w)) (S i) ≤ₚ StockModelCompilerAtlasBounds.cap (F r)) := by
  let v := push i (push w (push r Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = w := rfl
  have v2 : v 2 = r := rfl
  change eval score v = Z ↔ _
  unfold score
  rw [chooseE,Equations.proj,v1]
  by_cases q : w = Z
  · rw [q,condZ,Equations.zero]
    exact ⟨fun _ h => False.elim (h rfl),fun _ => rfl⟩
  · rw [condNZ q]
    have check : eval (one (parsePR .proof) (one first (one pred (.proj 1)))) v =
      at1 (parsePR .proof) (F (P w)) := by
      rw [oneE,oneE,oneE,Equations.proj,v1,fE,predE]
    have o : eval (inc (.zero : PR 3)) v = O := by rw [incE,Equations.zero]; rfl
    by_cases h : Parsed .proof (F (P w))
    · rw [eqIfSame _ _ _ _ _ (by rw [check,o]; exact h),chooseE,subE,twoE,oneE,oneE,
        Equations.proj,v1,fE,predE,incE,Equations.proj,v0,oneE,Equations.proj,v2,cap_eval,Equations.zero,o]
      change cond (spread (F (P w)) (S i) ⊖ₚ StockModelCompilerAtlasBounds.cap (F r)) Z O = Z ↔ _
      by_cases f : spread (F (P w)) (S i) ≤ₚ StockModelCompilerAtlasBounds.cap (F r)
      · rw [show spread (F (P w)) (S i) ⊖ₚ StockModelCompilerAtlasBounds.cap (F r) = Z from f,condZ]
        exact ⟨fun _ _ => ⟨h,f⟩,fun _ => rfl⟩
      · rw [condNZ f]
        exact ⟨fun bad => False.elim (StockSponsor.PRA.oneNeZero bad),fun e => False.elim (f (e q).2)⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [check,o]; exact h),o]
      exact ⟨fun bad => False.elim (StockSponsor.PRA.oneNeZero bad),fun e => False.elim (h (e q).1)⟩

theorem catalogue (w : M) (h : Parsed .proof (F w)) : Packet w := by
  have e : pairN (F w) (pairN (F (G w)) (G (G w))) = w := by rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  exact e ▸ packet (F w) (F (G w)) (G (G w)) h

theorem sound (r i : M) (parsed : Parsed .proof (F r)) :
    let hit := at2 atlasPR i r
    hit ≠ Z → Parsed .proof (F (P hit)) ∧ spread (F (P hit)) (S i) ≤ₚ StockModelCompilerAtlasBounds.cap (F r) := by
  apply (score_exact r i _).mp
  change localScore scopeStep score r i = Z
  apply every_row
  intro j prev
  apply (score_exact r j _).mpr
  change at2 atlasPR j r ≠ Z → _
  intro live
  change Parsed .proof (F (P (at2 atlasPR j r))) ∧
    spread (F (P (at2 atlasPR j r))) (S j) ≤ₚ StockModelCompilerAtlasBounds.cap (F r)
  by_cases z : j = Z
  · rw [z,StockModelCompilerAtlas.at_zero] at live
    exact False.elim (live rfl)
  by_cases o : j = O
  · rw [o,StockModelCompilerAtlas.root,predS]
    exact ⟨parsed,leR _⟩
  obtain ⟨pa,bit,jEq⟩ := StockModelCompilerAtlasBounds.parent j z o
  let pp := F (at1 StockIndexedSourcePRHeap.halves j)
  let aa := G (at1 StockIndexedSourcePRHeap.halves j)
  change j = child pp aa at jEq
  have lt : S pp ≤ₚ j := by rw [jEq]; exact StockModelReverseHeap.child_later_address _ _ pa
  have hpa := (score_exact r pp _).mp (prev pp lt)
  have e : at2 atlasPR j r =
      cond (at2 atlasPR pp r) Z (at2 askAt (P (at2 atlasPR pp r)) aa) :=
    calc
      _ = at2 atlasPR (child pp aa) r := congrArg (fun n => at2 atlasPR n r) jEq
      _ = _ := StockModelCompilerAtlas.at_child r pp aa bit pa
  have active : at2 atlasPR pp r ≠ Z := by
    intro bad
    rw [bad,condZ] at e
    exact live e
  rw [condNZ active] at e
  have good := hpa active
  have out : at2 askAt (P (at2 atlasPR pp r)) aa = S (P (at2 atlasPR j r)) :=
    e.symm.trans (pos live).symm
  have ready := (catalogue _ good.1).advance aa _ bit out
  refine ⟨ready.2,?_⟩
  have good' := child_fits _ _ _ _ _ bit good.2 ready.1
  rw [← jEq] at good'
  exact good'

#print axioms cap_eval
#print axioms sound
end Aperture.PRA.StockModelCompilerAtlasValid
