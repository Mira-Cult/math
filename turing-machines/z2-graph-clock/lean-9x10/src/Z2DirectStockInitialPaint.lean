import Z2DirectStockIngress
import Z2DirectStockDonorPaint
import Z2DonorPredecessor93
namespace Z2DirectStockInitialPaint
open TMLib.Sparse Z2WarmExact Z2CanonicalCut Z2RefundLink
open Z2Prelude93DonorAdmission
open Z2DonorPredecessor93
open Z2DonorSchedule93Exact Z2DonorReach93Exact
open Z2HeaderCaller93Exact Z2HeaderWave93Exact
open Z2DirectStockDonorPaint (encode)
open Z2DirectStockRefundCaller (outPaint)

theorem data {t : Tape} {a : Nat→Int} {w : Nat} (g : Canonical t a w) (x : Int) :
    t x∈[0,2,3,6] := by
  by_cases l:x< -1
  · simp [g.farLeft x l]
  by_cases r:a w≤x
  · simp [g.eof x r]
  rcases g.cover x (by rw [g.root]; omega) (by omega) with ⟨i,hi,atI⟩|e|e
  · rw [←atI]; simp [g.heading i hi]
  · simp [e]
  · simp [e]

private theorem clean {p : Nat} {w : List Nat} (g : NoHeaderRod p w)
    {t : Tape} {h : Int} (read : Reads t h w) (before : t (h-1)=p)
    (x : Int) (lo : h≤x) (hi : x<h+(w.length:Int)) (r : t x=3) : t (x-1)≠1 := by
  induction w generalizing h p with
  | nil => simp at hi; omega
  | cons v vs ih =>
    have left : t h=v := headRead read
    change (p≠1 ∨ v≠3) ∧ NoHeaderRod v vs at g
    by_cases here:x=h
    · subst x
      rw [before]
      exact g.1.resolve_right (fun bad=>bad (left.symm.trans r))
    · have e : t (h+1-1)=v := by simpa using left
      exact ih g.2 (tailRead read) e (by omega) (by simp at hi; omega)

private theorem freshAlphabet {W : List Nat} (fresh : FreshRoster W) :
    ∀ z∈W,z=1 ∨ z=2 ∨ z=3 := by
  induction fresh with
  | last b =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|r
    · simp
    · exact Or.inr (b z r)
  | more b _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|r
    · simp
    · rcases List.mem_append.mp r with r|r
      · exact Or.inr (b z r)
      · rcases List.mem_cons.mp r with rfl|r
        · simp
        · exact ih z r

theorem ingressPaint {t : Tape} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let c := a i
    let v := donorTape t a i d
    outPaint v c=encode v := by
  dsimp only
  let c := a i
  let j := i-(offsets t c d).length
  let p := a j
  let u := a (j+1)
  let v := donorTape t a i d
  have e := exactEntry g
  have entry := Z2Prelude93DonorAdapter.adapt g.layout g.index g.above g.below e
  change Z2DonorSchedule93Exact.Entry v (p+1) u c d at entry
  have own := initialOwned g
  change Owned c (p+1) d v at own
  have below (x : Int) (lt : x<p) : v x∈[0,2,3,6] := by
    rw [show v x=t x from e.protectsPrefix x lt]
    exact data g.layout x
  have body (x : Int) (lo : c<x) (hi : x<d) : v x=2 ∨ v x=3 := by
    rw [show v x=t x from e.lastBody x lo hi]
    exact g.layout.body i g.index x lo (by have := g.below; omega)
  funext x
  by_cases atC:x=c
  · subst x
    change outPaint v c c=encode v c
    have k : v c=5 := e.lastHeading
    simp [outPaint,patch,encode,k]
  have goal (notLast : v x≠5) (notINS : v x≠14)
      (no : v x=3 → v (x-1)≠1) : outPaint v c x=encode v x := by
    have k : ¬(v x=3 ∧ v (x-1)=1) := fun z=>no z.1 z.2
    simp [outPaint,patch,atC,encode,k,notLast,notINS,Z2DirectStockStock.paint]
  by_cases lt:x<p
  · have b := below x lt
    apply goal
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at b
      rcases b with q|q|q|q <;> simp [q]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at b
      rcases b with q|q|q|q <;> simp [q]
    · intro _
      have d := below (x-1) (by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at d
      rcases d with q|q|q|q <;> simp [q]
  by_cases atP:x=p
  · subst x
    have h : v p=6 := e.pivotHeader
    exact goal (by simp [h]) (by simp [h]) (by simp [h])
  by_cases beforeU:x<u
  · have b := entry.pivot x (by omega) beforeU
    apply goal
    · rcases b with q|q|q <;> simp [q]
    · rcases b with q|q|q <;> simp [q]
    · intro _
      by_cases isP:x-1=p
      · rw [isP,show v p=6 from e.pivotHeader]; decide
      · have b := entry.pivot (x-1) (by omega) (by omega)
        rcases b with q|q|q <;> simp [q]
  by_cases between:x<c
  · rcases entry.strict with none|⟨W,fresh,read,len⟩
    · omega
    · have remains : v x∈1::W := readIndex read (by omega)
      have legal : v x=1 ∨ v x=2 ∨ v x=3 := by
        rcases List.mem_cons.mp remains with q|q
        · exact Or.inl q
        · exact freshAlphabet fresh _ q
      apply goal
      · rcases legal with q|q|q <;> simp [q]
      · rcases legal with q|q|q <;> simp [q]
      · intro rod
        exact clean (p:=v (u-1)) (w:=1::W)
          ⟨Or.inr (by decide),freshPredecessor fresh⟩ read rfl x
          (by omega) (by omega) rod
  by_cases tail:x<d
  · have b := body x (by omega) tail
    apply goal
    · rcases b with q|q <;> simp [q]
    · rcases b with q|q <;> simp [q]
    · exact own.rods x (by omega) tail
  · have e := entry.blank x (by omega)
    exact goal (by simp [e]) (by simp [e]) (by simp [e])

end Z2DirectStockInitialPaint
#print axioms Z2DirectStockInitialPaint.ingressPaint
