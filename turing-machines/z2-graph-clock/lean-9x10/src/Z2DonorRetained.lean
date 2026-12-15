import Z2DonorOriginAdapter

namespace Z2DonorRetained
open Z2DonorOriginRows Z2DonorOriginAdapter Z2Prelude93DonorAdapter
open Z2DonorCommittedWord Z2DonorFold93 Z2CanonicalCut Z2HeaderWave93Exact
open Z2DonorCreditOrdinal Z2DonorPivotWord

private theorem mapPlain' {w : List Nat} (p : Z2DonorSchedule93Exact.PlainBody w) :
    w.map canonicalize=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have pa := p a (by simp)
    have pw : Z2DonorSchedule93Exact.PlainBody w := fun x h=>p x (List.mem_cons_of_mem a h)
    rcases pa with rfl|rfl <;> simp [canonicalize,ih pw]

theorem restoredMap (ws : List (List Nat)) (ok : ∀ w∈ws, Z2DonorSchedule93Exact.PlainBody w) :
    restored ws=(chunks (ws.map (2::·))).map canonicalize := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have p := ok w (by simp)
    have rest : ∀ v∈ws, Z2DonorSchedule93Exact.PlainBody v := fun v h=>ok v (List.mem_cons_of_mem w h)
    simp [restored,chunks,canonicalize,mapPlain' p,ih rest]

theorem strictPreserved {t pre q z : Int→Nat} {a : Nat→Int} {j i w B : Nat}
    {d o U : Int} {ws : List (List Nat)}
    (g : Canonical t a w) (iw : i<w)
    (e : Z2Prelude93DonorAdmission.Entry t pre q a j i d o)
    (out : ExactWord q z (a j+1) (a (j+1)) (a i) d U B ws)
    (ok : ∀ v∈ws, Z2DonorSchedule93Exact.PlainBody v) :
    ∀ x, a (j+1)≤x→ x<a i → z x=t x := by
  intro x lo hi
  let u := a (j+1)
  have en := out.inputEnd
  rw [freshIsChunks] at en
  let k := (x-u).toNat
  have qk : u+(k:Int)=x := by dsimp [k,u]; omega
  have kb : k<(chunks (ws.map (2::·))).length := by omega
  have got := out.original
  rw [restoredMap ws ok] at got
  have kb2 : k<((chunks (ws.map (2::·))).map canonicalize).length := by simpa using kb
  have rr := got k kb2
  rw [List.getElem_map] at rr
  have qi := out.input
  rw [freshIsChunks] at qi
  have r := qi k kb
  change z (u+(k:Int))=_ at rr
  change q (u+(k:Int))=_ at r
  rw [qk] at rr r
  rw [rr,←r]
  obtain ⟨aidx,aw,al,ah⟩ := Z2CanonicalCut.locate a i x
    (fun s t st ti=>g.order s t st (by omega))
    (by
      have ji := e.pivotIndex
      have v := g.order 0 (j+1) (by omega) (by omega)
      change a (j+1)≤x at lo
      omega) hi
  have left : j<aidx := by
    by_cases bad : aidx≤j
    · have le : a (aidx+1)≤a (j+1) := by
        by_cases v : aidx=j
        · simp [v]
        · exact Int.le_of_lt (g.order _ _ (by omega) (by have := e.pivotIndex; omega))
      omega
    · omega
  by_cases head : a aidx=x
  · rw [←head,e.strictHeading aidx left aw,g.heading aidx (by omega)]
    rfl
  · rw [e.strictBody aidx left aw _ (by omega) ah]
    rcases g.body aidx (by omega) x (by omega) ah with b|b <;> simp [b,canonicalize]

theorem retained {t pre q z : Int→Nat} {a : Nat→Int} {j i w B : Nat}
    {d o U : Int} {ws : List (List Nat)}
    (g : Canonical t a w) (iw : i<w)
    (e : Z2Prelude93DonorAdmission.Entry t pre q a j i d o)
    (out : ExactWord q z (a j+1) (a (j+1)) (a i) d U B ws)
    (ok : ∀ v∈ws, Z2DonorSchedule93Exact.PlainBody v) :
    ∀ x, x<a i → z x=t x := by
  intro x xh
  by_cases bef : x<a j
  · rw [out.beforePivot _ (by omega),e.protectsPrefix _ bef]
  by_cases pivotHead : x=a j
  · subst x
    rw [out.beforePivot _ (by omega),e.pivotHeader,g.heading j (by have := e.pivotIndex; omega)]
  by_cases piv : x<a (j+1)
  · rw [out.pivot _ (by omega) piv,e.pivot _ (by omega) piv]
    rcases g.body j (by have := e.pivotIndex; omega) x (by omega) piv with r|r
    · simp [r,restore]
    · simp [r,restore]
  exact strictPreserved g iw e out ok x (by omega) xh

end Z2DonorRetained
#print axioms Z2DonorRetained.retained
#print axioms Z2DonorRetained.strictPreserved
