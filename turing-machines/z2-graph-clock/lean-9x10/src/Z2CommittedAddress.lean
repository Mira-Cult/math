import Z2DonorFold93

namespace Z2CommittedAddress

def addr (s : Int) : List (List Nat) → Nat → Int
  | [], _ => s
  | _::_, 0 => s
  | w::ws, k+1 => addr (s+1+(w.length:Int)) ws k

theorem addr_zero (s : Int) (ws : List (List Nat)) : addr s ws 0=s := by
  cases ws <;> rfl

theorem addr_step (s : Int) (ws : List (List Nat)) (k : Nat) (hk : k<ws.length) :
    addr s ws (k+1)=addr s ws k+1+(ws[k].length:Int) := by
  induction ws generalizing s k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => simp [addr,addr_zero]
    | succ k =>
      have hp : k<ws.length := by simpa using hk
      simpa [addr] using ih (s+1+(w.length:Int)) k hp

theorem addr_order (s : Int) (ws : List (List Nat)) (i j : Nat) (ij : i<j)
    (jh : j≤ws.length) : addr s ws i<addr s ws j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have q := addr_step s ws j (by omega)
    by_cases e : i=j
    · subst i; omega
    · have v := ih (by omega) (by omega)
      omega

def join (old : Nat→Int) (k : Nat) (s : Int) (ws : List (List Nat)) (i : Nat) : Int :=
  if i≤k then old i else addr s ws (i-(k+1))

theorem join_order {old : Nat→Int} {k : Nat} {s : Int} {ws : List (List Nat)}
    (ord : ∀ i j, i<j→j≤k→old i<old j)
    (bridge : old k<s) (i j : Nat) (ij : i<j) (endj : j≤k+1+ws.length) :
    join old k s ws i<join old k s ws j := by
  by_cases hj : j≤k
  · simpa [join, hj,show i≤k by omega] using ord i j ij hj
  · by_cases hi : i≤k
    · have oi : old i≤old k := by
        by_cases e : i=k
        · rw [e]; exact Int.le_refl _
        · exact Int.le_of_lt (ord i k (by omega) (by omega))
      have sj : s≤addr s ws (j-(k+1)) := by
        by_cases z : j-(k+1)=0
        · rw [z,addr_zero]; exact Int.le_refl _
        · have h := addr_order s ws 0 (j-(k+1)) (by omega) (by omega)
          rw [addr_zero] at h
          exact Int.le_of_lt h
      simp only [join, if_pos hi, if_neg hj]
      omega
    · simp only [join, if_neg hi, if_neg hj]
      exact addr_order s ws _ _ (by omega) (by omega)

theorem join_start {old : Nat→Int} {k : Nat} {s : Int} {ws : List (List Nat)} :
    join old k s ws (k+1)=s := by simp [join,show ¬ k+1≤k by omega,addr_zero]

theorem join_end (old : Nat→Int) (k : Nat) (s : Int) (ws : List (List Nat)) :
    join old k s ws (k+1+ws.length)=addr s ws ws.length := by
  simp only [join,if_neg (show ¬ k+1+ws.length≤k by omega),
    show k+1+ws.length-(k+1)=ws.length by omega]

theorem join_root {a : Nat→Int} {t out : Int→Nat} {k : Nat} {h s : Int}
    {ws : List (List Nat)}
    (a0 : a 0 = -1) (a1 : a 1=0) (k1 : 1≤k) (hpos : 0<h)
    (rootInk : t (a 0)=6) (firstInk : t (a 1)=6)
    (preserve : ∀ x, x<h→out x=t x) :
    join a k s ws 0= -1 ∧ join a k s ws 1=0 ∧
    out (join a k s ws 0)=6 ∧ out (join a k s ws 1)=6 := by
  have a0' : join a k s ws 0=a 0 := by simp [join]
  have a1' : join a k s ws 1=a 1 := by simp [join,k1]
  exact ⟨a0'.trans a0,a1'.trans a1,
    a0' ▸ (preserve (a 0) (by omega)).trans rootInk,
    a1' ▸ (preserve (a 1) (by omega)).trans firstInk⟩

def cells : List (List Nat) → List Nat
  | [] => []
  | w::ws => (6::w) ++ cells ws

theorem addr_eof (s : Int) (ws : List (List Nat)) :
    addr s ws ws.length=s+((cells ws).length:Int) := by
  induction ws generalizing s with
  | nil => simp [addr,cells]
  | cons w ws ih =>
    simp only [List.length_cons,addr,ih,cells,List.length_append,Int.natCast_add]
    omega

theorem paid_copy_row (t : Int→Nat) (s : Int) (ws : List (List Nat))
    (r : Z2HeaderWave93Exact.Reads t s (cells ws)) (k : Nat) (kl : k<ws.length) :
    Z2HeaderWave93Exact.Reads t (addr s ws k) (6::ws[k]) := by
  induction ws generalizing s k with
  | nil => simp at kl
  | cons w ws ih =>
    change Z2HeaderWave93Exact.Reads t s ((6::w) ++ cells ws) at r
    have split := Z2DonorFold93.readsSplit r
    cases k with
    | zero => exact split.1
    | succ k =>
      have lk : k<ws.length := by simpa using kl
      have h : s+(((6::w).length):Int)=s+1+(w.length:Int) := by simp; omega
      rw [h] at split
      exact ih _ split.2 _ lk

theorem paid_copy_heading (t : Int→Nat) (s : Int) (ws : List (List Nat))
    (r : Z2HeaderWave93Exact.Reads t s (cells ws)) (k : Nat) (kl : k<ws.length) :
    t (addr s ws k)=6 := by
  have q := paid_copy_row t s ws r k kl 0 (by simp)
  change t (addr s ws k + 0)=6 at q
  simpa only [Int.add_zero] using q

end Z2CommittedAddress
#print axioms Z2CommittedAddress.join_order
#print axioms Z2CommittedAddress.join_root
#print axioms Z2CommittedAddress.paid_copy_heading
