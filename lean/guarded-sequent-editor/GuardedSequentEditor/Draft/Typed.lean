import GuardedSequentEditor.Draft.Indexed
set_option autoImplicit false
namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
variable {k : Nat} {F : Frame} {a : E} {r : Role}
theorem typed_pos (h : OK k [] a .fm) (f : typed k (bracket F)) :
    typed k (bracket (⟨r,pos a⟩::F)) := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl|later
  · exact h
  · exact f _ later

theorem typed_neg (h : OK k [] a .fm) (f : typed k (bracket F)) :
    typed k (bracket (⟨r,neg a⟩::F)) := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl|later
  · exact h
  · exact f _ later


end StockSponsor
