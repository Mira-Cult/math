import SourceProofTransport.Source.StockNatCovAtomicFrame

/-! Ordered non-Nat guard payload conservation, independent of
the number line or of any evaluator operation. -/
namespace StockNatCovGuardFrame
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov StockNatCovNumFrame

structure GuardOK (H : Frame) (C : Br) (s : SortTy) (i : Nat) (x : E) : Prop where
  cell : ∃ g, g ∈ H.guards ∧ g.sort = s ∧ g.index = i ∧ g.tag = x ∧
    0 < g.fromTail ∧ g.fromTail ≤ C.length ∧
    C[C.length-g.fromTail]? = some (pos (.guard s x))

theorem test {H : Frame} {C : Br} {s : SortTy} {i : Nat} {x : E} :
    GuardOK H C s i x ↔ H.guardAt s i C x = true := by
  constructor
  · rintro ⟨g,mem,ss,ii,tag,nonzero,upper,hit⟩
    apply List.any_eq_true.mpr
    exact ⟨g,mem,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨ss,ii,tag,nonzero,upper⟩,decide_eq_true hit⟩⟩
  · intro gate
    obtain ⟨g,e,H⟩ := List.any_eq_true.mp gate
    obtain ⟨pre,at'⟩ := Bool.and_eq_true_iff.mp H
    obtain ⟨ss,ii,tag,nonzero,upper⟩ := of_decide_eq_true pre
    exact ⟨g,e,ss,ii,tag,nonzero,upper,of_decide_eq_true at'⟩

theorem passPrefix {H : Frame} {C : Br} {s : SortTy} {i : Nat} {x : E}
    (h : GuardOK H C s i x) (P : Br) : GuardOK H (P++C) s i x := by
  obtain ⟨g,mem,ss,ii,tag,nonzero,upper,hit⟩ := h.cell
  refine ⟨g,mem,ss,ii,tag,nonzero,?_,(indexCarry P C upper).trans hit⟩
  simp only [List.length_append]
  omega

theorem flip {H : Frame} {C : Br} {s : SortTy} {i : Nat} {x : E}
    (h : GuardOK H C s i x) : GuardOK H.rev C s i x := ⟨h.cell⟩

theorem born {H : Frame} {C : Br} {s : SortTy} {g : Nat} {w : E}
    (fit : g < C.length) (q : C[g]? = some (pos (.guard s w))) :
    GuardOK (H.enter s w C g) C s 0 w := by
  have loc : C.length-(C.length-g) = g := by omega
  have lo : 0 < C.length-g := by omega
  have hi : C.length-g ≤ C.length := Nat.sub_le _ _
  exact ⟨⟨s,0,w,C.length-g⟩,List.Mem.head _,rfl,rfl,rfl,lo,hi,by simpa only [loc] using q⟩

theorem older {H : Frame} {C : Br} {s t : SortTy} {w x : E} {i g : Nat}
    (h : GuardOK H C t i x) :
    GuardOK (H.enter s w C g) C t (Z3Source.under s t i) x := by
  obtain ⟨old,mem,ss,ii,tag,nonzero,upper,hit⟩ := h.cell
  let F : GuardCell → GuardCell := fun q =>
    if q.sort = s then {q with index := q.index+1} else q
  have in' : F old ∈ (H.enter s w C g).guards := List.Mem.tail _ (List.mem_map.mpr ⟨old,mem,rfl⟩)
  by_cases same : t = s
  · have branch : old.sort = s := ss.trans same
    have mapped : F old = {old with index := old.index+1} := ite_eq_left branch
    rw [mapped] at in'
    refine ⟨_,in',ss,?_,tag,nonzero,upper,hit⟩
    change old.index+1 = _
    simp only [ii,Z3Source.under,same.symm,ite_true]
  · have branch : old.sort ≠ s := fun h' => same (ss.symm.trans h')
    have mapped : F old = old := ite_eq_right branch
    rw [mapped] at in'
    refine ⟨old,in',ss,?_,tag,nonzero,upper,hit⟩
    simpa only [Z3Source.under,Ne.symm same,ite_false] using ii

end StockNatCovGuardFrame
