import SourceProofTransport.Source.StockLegacyAscending

/-! This theorem invokes the actual older singleton dispatcher, at its
actual r.level+1 slots, rather than transporting an equation from the
different term-bucket arithmetic base. -/
namespace StockLegacyReadTotal
open StockRelationBuckets StockLegacyBucketOps StockLegacyPhase StockLegacyDescending
open StockLegacyBucketShape StockLegacyReadClosure StockLegacyAscending
open StockSealedRelation (Request)
open Z3Source RichGentzen

theorem oneRoot {k : Nat} {r : Request} (hk : 1 < k) (fit : r.sort.level < k) (h : Read k r) :
    ∃ p, solveOneRoot k r = some p ∧ p.audit k r.roof = true := by
  let n := r.sort.level+1
  let j : Job := ⟨0,r⟩
  have lower : r.sort.level < n := Nat.lt_succ_self _
  have ready := closed hk lower fit h
  have roster : ∀ q ∈ [r], q.sort.level < n ∧ Ready k q := by
    intro q m
    have eq := List.mem_singleton.mp m
    subst q
    exact ⟨lower,ready⟩
  obtain ⟨B,book,start,owners⟩ := init (fun q m => (roster q m).2) (fun q m => (roster q m).1)
  obtain ⟨F,down,final,kept⟩ := sweep start (Nat.le_refl _)
  obtain ⟨D,up,count,audited⟩ := original final
  have live : j ∈ allOwners F [] := kept (owners.mem_iff.mpr (List.Mem.head _))
  obtain ⟨p,check,proof⟩ := audited j live
  have empty := allEmpty (pendingEmpty final)
  have dispatched : dispatch k n [r] = some (D,[j]) := by
    unfold dispatch
    change (allocAll ⟨0,List.replicate n [],List.replicate n []⟩ [r]).bind _ = _
    rw [book]
    change (descending k n B).bind _ = _
    rw [down]
    change (if !F.pending.all List.isEmpty then none else _) = _
    rw [empty]
    change (rising k F.sealed 0 []).bind _ = _
    rw [up]
    change (if D.length = F.next then some (D,[j]) else none) = _
    rw [ite_eq_left count]
  refine ⟨p,?_,proof⟩
  unfold solveOneRoot
  change (dispatch k n [r]).bind _ = _
  rw [dispatched]
  change (lookup j.id D).bind _ = _
  rw [check]
  rfl

end StockLegacyReadTotal
