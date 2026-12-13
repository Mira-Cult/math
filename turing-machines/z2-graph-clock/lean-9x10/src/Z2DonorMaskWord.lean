import Z2DonorCommittedWord

namespace Z2DonorMaskWord
open Z2DonorPivotWord

def rods : List Nat → Nat
  | [] => 0
  | a::as => (if a=3 then 1 else 0)+rods as

def clip (k : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if x=3 ∧ 0<k then clip (k-1) xs else x::clip k xs

def maskWord (k : Nat) : List Nat → List Nat
  | [] => []
  | x::xs =>
    if x=3 ∧ 0<k then 31::maskWord (k-1) xs else x::maskWord k xs

theorem maskLength (k : Nat) (w : List Nat) : (maskWord k w).length=w.length := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih => by_cases c : a=3 ∧ 0<k <;> simp [maskWord,c,ih]

theorem payloadMask (k : Nat) (w : List Nat) (ok : Z2DonorSchedule93Exact.PlainBody w) :
    payload (maskWord k w)=clip k w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    have tail : Z2DonorSchedule93Exact.PlainBody w := fun x hx=>ok x (List.mem_cons_of_mem a hx)
    rcases ok a (by simp) with rfl|rfl
    · simp [maskWord,clip,payload,atom,show (List.flatMap atom (maskWord k w))=clip k w from ih k tail]
    · by_cases b : 0<k
      · simp [maskWord,clip,payload,atom,b,
          show (List.flatMap atom (maskWord (k-1) w))=clip (k-1) w from ih (k-1) tail]
      · simp [maskWord,clip,payload,atom,b,
          show (List.flatMap atom (maskWord k w))=clip k w from ih k tail]

theorem maskAt (k : Nat) (w : List Nat) (i : Nat) (hi : i<w.length) :
    (maskWord k w)[i]'(by rwa [maskLength]) =
      if w[i]=3 ∧ rods (w.take i)<k then 31 else w[i] := by
  induction w generalizing k i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp [maskWord,rods]; split <;> simp_all
    | succ i =>
      have ti : i<w.length := by simpa using hi
      by_cases a3 : a=3
      · subst a
        by_cases k0 : 0<k
        · simp only [maskWord,true_and,k0,if_true,List.getElem_cons_succ,
            List.take_succ_cons,rods]
          rw [ih (k-1) i ti]
          have cmp : rods (List.take i w)<k-1 ↔ 1+rods (List.take i w)<k := by omega
          simp [cmp]
        · have eq : k=0 := by omega
          subst k
          simpa [maskWord] using ih 0 i ti
      · simp only [maskWord,a3,false_and,if_false,List.getElem_cons_succ,
          List.take_succ_cons,rods,Nat.zero_add]
        exact ih k i ti

theorem clipSaturated (k : Nat) (w : List Nat) :
    clip (min k (rods w)) w=clip k w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    by_cases a3 : a=3
    · subst a
      cases k with
      | zero => simp
      | succ k =>
        have cmp : min (k+1) (1+rods w)=min k (rods w)+1 := by omega
        simp only [rods,if_true,cmp,clip]
        simp [ih]
    · simp [rods,a3,clip,ih]

#print axioms payloadMask
#print axioms maskAt
#print axioms clipSaturated
end Z2DonorMaskWord
