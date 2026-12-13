import Z2DirectStockCold
namespace Z2DirectStockStockEntry
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
local notation "raw17" => Z2DirectStockCold.raw
private theorem tick {q q' a b : Nat} {h h' : Int} {t : Int→Nat} {d : Direction}
    (rd : t h=a) (row : raw17 q a=some ⟨b,d,.work q',none⟩) (mv : d.move h=h') :
    Trace (C q h t) 1 (C q' h' (patch t h b)) [] := by
  rw [←mv]
  exact one rd row

theorem stockEntry (t : Int→Nat) (c x : Int) (ord : c < x)
    (cut : t c=7) (prev : t (c-1)=1 ∨ t (c-1)=3)
    (leading : ∀ z, c < z → z < x → t z=3) :
    Trace (C 111 c t) (3+(x-(c+1)).toNat) (C 13 x t) [] := by
  let u := patch t c 11
  have a : Trace (C 111 c t) 1 (C 18 (c-1) u) [] :=
    tick (d:=.left) cut (by decide) rfl
  have before : u (c-1) = t (c-1) := by
    simp [u,patch,show c-1 ≠ c by omega]
  have b : Trace (C 18 (c-1) u) 1 (C 9 c u) [] := by
    have row : raw17 18 (u (c-1))=some ⟨u (c-1),.right,.work 9,none⟩ := by
      rw [before]
      rcases prev with e|e <;> rw [e] <;> decide
    have z := tick (d:=.right) (h':=c) rfl row (by simp [Direction.move])
    rwa [patch_self] at z
  have d : Trace (C 9 c u) 1 (C 13 (c+1) t) [] := by
    have z := tick (d:=.right) (a:=11) (t:=u) (h':=c+1)
      (by simp [u,patch]) (show raw17 9 11=some ⟨7,.right,.work 13,none⟩ by decide) rfl
    have eq : patch u c 7=t := by
      funext p
      by_cases e : p=c <;> simp [u,patch,e,cut]
    rwa [eq] at z
  have hcast : ((x-(c+1)).toNat : Int)=x-(c+1) := Int.toNat_of_nonneg (by omega)
  have e := Z2WarmExact.scan raw17 13 (c+1) t .right (x-(c+1)).toNat (by
    intro i hi
    have eq : atHead .right (c+1) i=(c+1)+(i:Int) := rfl
    rw [eq,leading ((c+1)+(i:Int)) (by omega) (by omega)]
    decide)
  rw [show atHead .right (c+1) (x-(c+1)).toNat=x by change c+1+((x-(c+1)).toNat:Int)=x; omega] at e
  exact ((a.comp b).comp d).comp e
end Z2DirectStockStockEntry
#print axioms Z2DirectStockStockEntry.stockEntry
