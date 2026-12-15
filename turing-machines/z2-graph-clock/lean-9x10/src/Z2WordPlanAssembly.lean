import NearXRCommitted
import Z2DonorLaterShape

namespace Z2WordPlanAssembly
open NearXRCommitted Z2DonorLaterShape Z2DonorCreditOrdinal Z2DonorSchedule93Exact
open YesMetaZFC.BMS (ExpansionContext ValidArray)

theorem clipEq (m : Nat) (w : List Nat) : Z2DonorMaskWord.clip m w=suppressFirst m w := by
  induction w generalizing m with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a=3 ∧ 0<m <;> simp [Z2DonorMaskWord.clip,suppressFirst,e,ih]

theorem plan {A : ValidArray} (C : ExpansionContext A) {W V : Nat → List Nat}
    {pre : List Nat}
    (oldLast : ∃ k, W C.lastIndex=pre++3::List.replicate k 2)
    (retain : ∀ i<C.lastIndex, V i=W i)
    (first : V C.lastIndex=pre++Z2DonorMaskWord.clip C.maximalRow (W C.parentColumn))
    (slots : ∀ i<A.raw.length, (W i).count 2≤ i)
    (ordered : ∀ l, 0 < l → l < C.blockLength → ∃ w, PlainBody w ∧
      W (C.parentColumn+l)=2::w ∧
      V (C.lastIndex+l)=2::emit C.blockLength (paint (l-1) w)) :
    WordPlan C W V pre := by
  refine ⟨oldLast,fun i hi=>⟨0,0,by rw [retain i hi]⟩,⟨0,0,?_⟩,slots,?_⟩
  · rw [first,clipEq]
  · intro l pos hi
    obtain ⟨w,pl,eqW,eqV⟩ := ordered l pos hi
    rw [eqW,eqV]
    have e : l-1+1=l := by omega
    rcases laterTail (l-1) C.blockLength pl with ⟨le,eq⟩ | ⟨p,q,eq,cnt,em⟩
    · exact Or.inl ⟨by simp; omega,⟨0,0,by rw [eq]⟩⟩
    · refine Or.inr ⟨2::p,q,?_,?_,⟨0,0,?_⟩⟩
      · simp [eq]
      · simp [cnt,e]
      · simp [em]

end Z2WordPlanAssembly
#print axioms Z2WordPlanAssembly.plan
