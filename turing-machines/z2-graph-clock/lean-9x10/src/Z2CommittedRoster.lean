import Z2CommittedAddress
import Z2DonorLaterShape
namespace Z2CommittedRoster
open Z2CommittedAddress Z2DonorFold93 Z2DonorCommittedWord
open Z2DonorCreditOrdinal Z2DonorLaterShape Z2DonorSchedule93Exact

def cloneRows (b j : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | w::ws => (2::emit b (paint j w)) :: cloneRows b (j+1) ws

theorem cloneLen (b j : Nat) (ws : List (List Nat)) : (cloneRows b j ws).length=ws.length := by
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih => simp [cloneRows,ih]

theorem cloneAt (b j : Nat) (ws : List (List Nat)) (i : Nat) (hi : i<ws.length) :
    (cloneRows b j ws)[i]'(by rwa [cloneLen]) = 2::emit b (paint (j+i) ws[i]) := by
  induction ws generalizing j i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [cloneRows]
    | succ i =>
      have ti : i<ws.length := by simpa using hi
      have eq : j+1+i=j+(i+1) := by omega
      simpa only [cloneRows,List.getElem_cons_succ,eq] using ih (j+1) i ti

theorem mapPlain {w : List Nat} (ok : PlainBody w) : w.map canonicalize=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have aw := ok a (by simp)
    have tail : PlainBody w := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases aw with rfl|rfl <;> simp [canonicalize,ih tail]

theorem emittedPlain (b j : Nat) {w : List Nat} (ok : PlainBody w) :
    PlainBody (emit b (paint j w)) := by
  rcases laterTail j b ok with ⟨_,e⟩ | ⟨p,q,e,_,em⟩
  · rwa [e]
  · rw [em]
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with (hp|hx)|rfl|hq
    · exact ok x (by rw [e]; simp [hp])
    · exact Or.inl (List.eq_of_mem_replicate hx)
    · exact Or.inl rfl
    · exact ok x (by rw [e]; simp [hq])

theorem exactCells (B j : Nat) (ws : List (List Nat)) (ok : ∀ w∈ws, PlainBody w) :
    (authored j B ws).map canonicalize=cells (cloneRows (B+1) j ws) := by
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih =>
    have plain := emittedPlain (B+1) j (ok w (by simp))
    have rest : ∀ a∈ws, PlainBody a := fun a ha => ok a (List.mem_cons_of_mem w ha)
    simp [authored,cloneRows,cells,canonicalize,mapPlain plain,ih (j+1) rest]

theorem paidSuffix {t z : Int→Nat} {h u c E U : Int} {B : Nat} {ws : List (List Nat)}
    (out : ExactWord t z h u c E U B ws) (ok : ∀ w∈ws, PlainBody w) :
    let S := E+((Z2DonorPivotWord.payload (Z2HeadingCount93Exact.window t h (u-h).toNat)).length:Int)
    let rows := cloneRows (B+1) 0 ws
    U=addr S rows rows.length ∧ Z2HeaderWave93Exact.Reads z S (cells rows) := by
  dsimp
  have r := out.copy
  rw [List.map_append,exactCells B 0 ws ok] at r
  have rs := (readsSplit r).2
  rw [List.length_map] at rs
  refine ⟨?_,rs⟩
  rw [addr_eof,out.endEq,List.length_append,Int.natCast_add]
  have e := congrArg List.length (exactCells B 0 ws ok)
  rw [List.length_map] at e
  omega

theorem paidClone {t z : Int→Nat} {h u c E U : Int} {B : Nat} {ws : List (List Nat)}
    (out : ExactWord t z h u c E U B ws) (ok : ∀ w∈ws, PlainBody w)
    (j : Nat) (jlt : j<ws.length) :
    let S := E+((Z2DonorPivotWord.payload (Z2HeadingCount93Exact.window t h (u-h).toNat)).length:Int)
    let rows := cloneRows (B+1) 0 ws
    let lo := addr S rows j
    let hi := addr S rows (j+1)
    z lo=6 ∧ interval z lo hi=2::emit (B+1) (paint j ws[j]) := by
  dsimp
  let S := E+((Z2DonorPivotWord.payload (Z2HeadingCount93Exact.window t h (u-h).toNat)).length:Int)
  let rows := cloneRows (B+1) 0 ws
  have len : j<rows.length := by simpa [rows,cloneLen] using jlt
  have rs : Z2HeaderWave93Exact.Reads z S (cells rows) := (paidSuffix out ok).2
  refine ⟨paid_copy_heading z S rows rs j len,?_⟩
  rw [exactInterval (addr_step S rows j len) (paid_copy_row z S rows rs j len)]
  simpa only [rows,Nat.zero_add] using cloneAt (B+1) 0 ws j jlt

end Z2CommittedRoster
#print axioms Z2CommittedRoster.paidClone
