import OrdinalAnalysis.ProofOutput
import OrdinalAnalysis.FinitePosition
import OrdinalAnalysis.SingleUpper
import OrdinalAnalysis.Chronological

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace OrdinalAnalysis.ReadingCertificates
open ReadingAdversary

def recorded (t : List (Batch×List Nat)) (i x : Nat) : Prop :=
  ∃ qr∈t, ∃ k : Nat, qr.1.val[k]?=some i ∧ qr.2[k]?=some x

theorem record_old {t u : List (Batch×List Nat)}
    {i x : Nat} (h : recorded t i x) : recorded (t++u) i x := by
  obtain ⟨qr,hm,k,ha,hv⟩ := h
  exact ⟨qr,List.mem_append_left _ hm,k,ha,hv⟩

theorem record_new (t : List (Batch×List Nat))
    (f : Nat→Nat) (q : Batch) {i : Nat} (h : i∈q.val) :
    recorded ((show List (Batch×List Nat) from t)++[(show Batch from q,q.val.map f)]) i (f i) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp h
  have hq : q.val[k]?=some i := by rw [List.getElem?_eq_getElem hk,eq]
  exact ⟨(q,q.val.map f),by simp,k,hq,by rw [List.getElem?_map,hq];rfl⟩

theorem batchRecords {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] (D : BatchedUpper.BlockCopy A blt lt) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (ht : (batchProblem lt).Reachable (BatchedUpper.strategy D) f t) :
    ∀ i<BatchedUpper.gather lt t |>.length, recorded t i (f i) := by
  induction ht with
  | initial => intro i hi; simp [BatchedUpper.gather] at hi
  | @query t q hr hq ih =>
    intro i hi
    change i < (BatchedUpper.gather lt ((show List (Batch×List Nat) from t)++[(show Batch from q,q.val.map f)])).length at hi
    rw [BatchedUpper.gather_append] at hi
    simp only [List.length_append,List.length_map] at hi
    by_cases old : i<(BatchedUpper.gather lt t).length
    · exact record_old (ih i old)
    · apply record_new
      rcases BatchedUpper.request_shape D t hq with ⟨e,rfl⟩|⟨e,_,rfl⟩
      · simp [BatchedUpper.batch,e] at hi
        exact List.mem_range'.mpr ⟨i,hi,by omega⟩
      · change i ∈ List.range' (BatchedUpper.gather lt t).length
          (D.coord ((BatchedUpper.gather lt t).getLast?.getD 0)+1)
        apply List.mem_range'.mpr
        refine ⟨i-(BatchedUpper.gather lt t).length,?_,?_⟩
        · simp only [BatchedUpper.batch,List.length_range'] at hi
          omega
        · omega

theorem batchEndpoints {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] (D : BatchedUpper.BlockCopy A blt lt) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (i : Nat)
    (ht : (batchProblem lt).Reachable (BatchedUpper.strategy D) f t)
    (ha : BatchedUpper.strategy D t=.answer i) :
    recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
  have eq : BatchedUpper.firstFail lt (BatchedUpper.gather lt t)=some i := by
    simp only [BatchedUpper.strategy] at ha
    split at ha
    · cases ha
    · split at ha
      · next j h => exact h.trans (congrArg some (ReadingProblem.Action.answer.inj ha))
      · cases ha
  rw [BatchedUpper.firstFail,List.find?_eq_some_iff_getElem] at eq
  obtain ⟨_,j,hj,eq,_⟩ := eq
  have e : j=i := by simpa using eq
  subst j
  simp only [List.length_range] at hj
  exact ⟨batchRecords D f t ht i (by omega),batchRecords D f t ht (i+1) (by omega)⟩

def readInvariant {lt : Nat→Nat→Prop} (f : Nat→Nat) (t : (batchProblem lt).Transcript) :
    SingleUpper.State→Prop
  | .scan _ i _ => ∀ j<i, recorded t j (f j)
  | .done i => ∀ j≤i+1, recorded t j (f j)
  | _ => True

theorem singleRecords {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt] (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b→blt b c→blt a c) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript)
    (ht : (batchProblem lt).Reachable (SingleUpper.strategy D) f t) :
    readInvariant f t (SingleUpper.control D t) := by
  induction ht with
  | initial => trivial
  | @query t q hr hq ih =>
    have inv := SingleUpper.reached_invariant D tr f t hr
    have qeq := SingleUpper.live_of_request D t hq
    have step := SingleUpper.next_control D t hq f
    rw [step]
    have qe := qeq.2
    subst q
    cases e : SingleUpper.control D t with
    | start =>
      rcases SingleUpper.start_cases D (f D.n) with h|⟨b,_,_,h⟩
      · rw [SingleUpper.address,h]
        intro j hj
        omega
      · rw [SingleUpper.address,h]
        trivial
    | jump i x =>
      rw [e] at inv
      obtain ⟨_,b,hb,_⟩ := inv
      rcases SingleUpper.jump_cases D i x (f (SingleUpper.address D (.jump i x))) b hb with h|⟨a,_,_,h⟩
      · rw [h]
        intro j hj
        omega
      · rw [h]
        trivial
    | scan cap i prev =>
      rw [e] at inv ih
      have new : recorded ((show List (Batch×List Nat) from t)++[(SingleUpper.one i,[f i])]) i (f i) :=
        record_new t f (SingleUpper.one i) (by simp [SingleUpper.one])
      have all : ∀ j<i+1, recorded ((show List (Batch×List Nat) from t)++[(SingleUpper.one i,[f i])]) j (f j) := by
        intro j hj
        rcases (show j<i ∨ j=i by omega) with lt|rfl
        · exact record_old (ih j lt)
        · exact new
      rcases SingleUpper.scan_cases D cap i prev (f i) with ⟨j,h⟩|h
      · have pos : 0<i := by
          apply Classical.byContradiction
          intro hn
          have iz : i=0 := by omega
          have pz : prev=none := by simpa [iz] using inv.2.2.2
          simp [pz,SingleUpper.update] at h
        have je : j=i-1 := by
          cases prev with
          | none => simp [SingleUpper.update] at h
          | some p =>
            by_cases z : lt (f i) p
            · simp [SingleUpper.update,z] at h
            · exact (SingleUpper.State.done.inj (by simpa [SingleUpper.update,z] using h)).symm
        rw [SingleUpper.address,h,je]
        intro k hk
        exact all k (by omega)
      · rw [SingleUpper.address,h]
        exact all
    | done i =>
      rw [e] at qeq
      exact False.elim qeq.1

theorem singleEndpoints {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt] (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b→blt b c→blt a c) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (i : Nat)
    (ht : (batchProblem lt).Reachable (SingleUpper.strategy D) f t)
    (ha : SingleUpper.strategy D t=.answer i) :
    recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
  have e : SingleUpper.control D t=.done i := by
    unfold SingleUpper.strategy at ha
    cases e : SingleUpper.control D t <;> simp_all
  have h := singleRecords D tr f t ht
  rw [e] at h
  exact ⟨h i (by omega),h (i+1) (by omega)⟩

theorem chronologicalRecords (f : Nat→Nat) :
    ∀ n i, i<n → recorded (Chronological.transcript f n) i (f i) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    rw [Chronological.transcript]
    rcases (show i<n ∨ i=n by omega) with lt|eq
    · exact record_old (ih i lt)
    · subst i
      exact record_new _ f (Chronological.one n) (by simp [Chronological.one])

theorem chronologicalEndpoints {lt : Nat→Nat→Prop} [DecidableRel lt] (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (i : Nat)
    (ht : (batchProblem lt).Reachable (Chronological.strategy lt) f t)
    (ha : Chronological.strategy lt t=.answer i) :
    recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
  have e := Chronological.reachable_canonical lt ht
  rw [e] at ha ⊢
  generalize t.length = n at ha ⊢
  rcases n with _|_|n
  · rw [Chronological.start] at ha; cases ha
  · rw [Chronological.first] at ha; cases ha
  · rw [Chronological.later] at ha
    split at ha
    · cases ha
    · have eq := (ReadingProblem.Action.answer.inj ha).symm
      subst i
      exact ⟨chronologicalRecords f _ _ (by omega),chronologicalRecords f _ _ (by omega)⟩

#print axioms batchEndpoints
#print axioms singleEndpoints
#print axioms chronologicalEndpoints
end OrdinalAnalysis.ReadingCertificates
