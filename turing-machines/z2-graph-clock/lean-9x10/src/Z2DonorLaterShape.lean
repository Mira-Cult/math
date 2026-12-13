import Z2DonorCreditOrdinal
import Z2DonorFold93
import Z2DonorMaskWord

namespace Z2DonorLaterShape
open Z2DonorCreditOrdinal
open Z2DonorSchedule93Exact

theorem laterTail (j b : Nat) {w : List Nat} (ok : PlainBody w) :
    (w.count 2 ≤ j ∧ emit b (paint j w)=w) ∨
      ∃ p q, w=p++2::q ∧ p.count 2=j ∧
        emit b (paint j w)=p++List.replicate b 2++2::q := by
  induction w generalizing j with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons a w ih =>
    have rest : PlainBody w := fun x h => ok x (List.mem_cons_of_mem a h)
    rcases ok a (by simp) with rfl | rfl
    · cases j with
      | zero =>
        refine Or.inr ⟨[],w,rfl,rfl,?_⟩
        change List.replicate (b+1) 2 ++ emit b w = List.replicate b 2 ++ 2::w
        rw [emitPlain rest, ← repsAppend b 1, List.append_assoc]
        rfl
      | succ n =>
        rcases ih n rest with ⟨le,eq⟩ | ⟨p,q,eq,cnt,em⟩
        · exact Or.inl ⟨by simpa using Nat.succ_le_succ le, by simp [paint,emit,eq]⟩
        · refine Or.inr ⟨2::p,q,?_,?_,?_⟩
          · simp [eq]
          · simp [cnt]
          · simp [paint,emit,em]
    · rcases ih j rest with ⟨le,eq⟩ | ⟨p,q,eq,cnt,em⟩
      · exact Or.inl ⟨by simpa using le, by simp [paint,emit,eq]⟩
      · exact Or.inr ⟨3::p,q,by simp [eq],by simp [cnt],by simp [paint,emit,em]⟩

theorem laterCount (j b : Nat) {w : List Nat} (ok : PlainBody w) :
    (2::emit b (paint j w)).count 2 ≤ (2::w).count 2+b := by
  rcases laterTail j b ok with ⟨_,eq⟩ | ⟨p,q,eq,_,em⟩
  · rw [eq]; omega
  · rw [em,eq]
    simp [List.count_append]
    omega


def interval (t : Int→Nat) (h k : Int) : List Nat :=
  (List.range (k-(h+1)).toNat).map (fun j : Nat => t (h+1+j))

theorem exactInterval {t : Int→Nat} {h k : Int} {w : List Nat}
    (len : k=h+1+(w.length:Int)) (r : Z2HeaderWave93Exact.Reads t h (6::w)) :
    interval t h k=w := by
  have d : (k-(h+1)).toNat=w.length := by omega
  unfold interval
  rw [d]
  apply List.ext_getElem?
  intro i
  by_cases p : i<w.length
  · have mk : i<((List.range w.length).map (fun j : Nat => t (h+1+j))).length := by simpa using p
    rw [List.getElem?_eq_getElem mk,List.getElem?_eq_getElem p,List.getElem_map,List.getElem_range]
    have q := r (i+1) (by simp; omega)
    change t (h+((i+1:Nat):Int))=w[i] at q
    simpa [Int.add_assoc,Int.add_comm 1 (i:Int)] using q
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt p),
        List.getElem?_eq_none (Nat.le_of_not_gt p)]

theorem boundedClone {t : Int→Nat} {h k : Int} {w : List Nat} {j b i : Nat}
    (ok : PlainBody w) (slots : (2::w).count 2≤i)
    (len : k=h+1+((2::emit b (paint j w)).length:Int))
    (r : Z2HeaderWave93Exact.Reads t h (6::2::emit b (paint j w))) :
    interval t h k=2::emit b (paint j w) ∧ (interval t h k).count 2≤i+b := by
  have e := exactInterval len r
  refine ⟨e,?_⟩
  rw [e]
  have c := laterCount j b ok
  omega

theorem trailingSlots (w : List Nat) (k i : Nat) (bound : (w++List.replicate k 2).count 2≤i) :
    w.count 2+k≤i := by simpa [List.count_append] using bound

theorem clipSlots (m : Nat) (w : List Nat) :
    (Z2DonorMaskWord.clip m w).count 2=w.count 2 := by
  induction w generalizing m with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x=3 ∧ 0<m
    · obtain ⟨rfl,hm⟩ := e
      simpa [Z2DonorMaskWord.clip,hm] using ih (m-1)
    · simp only [Z2DonorMaskWord.clip,e,if_false]
      by_cases hx : x=2 <;> simp [hx,ih m]

theorem boundedFirst {t : Int→Nat} {h k : Int} {pre pivot : List Nat} {m b i : Nat}
    (left : pre.count 2=b) (old : pivot.count 2≤i)
    (len : k=h+1+((pre++Z2DonorMaskWord.clip m pivot).length:Int))
    (r : Z2HeaderWave93Exact.Reads t h (6::(pre++Z2DonorMaskWord.clip m pivot))) :
    interval t h k=pre++Z2DonorMaskWord.clip m pivot ∧ (interval t h k).count 2≤i+b := by
  have e := exactInterval len r
  refine ⟨e,?_⟩
  rw [e,List.count_append,left,clipSlots]
  omega

end Z2DonorLaterShape
#print axioms Z2DonorLaterShape.boundedClone
#print axioms Z2DonorLaterShape.trailingSlots

#print axioms Z2DonorLaterShape.boundedFirst
