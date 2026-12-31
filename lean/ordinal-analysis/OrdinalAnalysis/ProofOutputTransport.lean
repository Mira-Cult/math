import OrdinalAnalysis.ReadingCertificates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace OrdinalAnalysis.ProofOutput
open ReadingAdversary ReadingCertificates

universe u
variable {lt : Nat→Nat→Prop} (C : CellCalculus.{u} lt)

/-- A certificate includes its finite list and a proof from those cells
alone. Since this is the unrestricted strategy problem, no effective
proof selection is assumed. An object calculus whose derives predicate
means existence of an accepted proof may retain that proof as payload. -/
abbrev Certificate := {H : List (Nat×Nat) // C.derives (cells C H) (answer C)}

def certificateProblem : ReadingProblem where
  Oracle := Nat→Nat
  Request := Batch
  Reply := List Nat
  Answer := Certificate C
  respond := fun f q=>q.val.map f
  correct := fun f H=>∀ i x, (i,x)∈H.val → f i=x

noncomputable def chooseIndex (H : Certificate C) : Nat :=
  Classical.choose ((finiteSupport C H.val).mp H.property)

theorem chooseIndexCorrect (H : Certificate C) (f : Nat→Nat)
    (h : ∀ i x, (i,x)∈H.val → f i=x) :
    ¬lt (f (chooseIndex C H+1)) (f (chooseIndex C H)) := by
  obtain ⟨x,y,hx,hy,bad⟩ := Classical.choose_spec ((finiteSupport C H.val).mp H.property)
  unfold chooseIndex
  rw [h _ _ hx,h _ _ hy]
  exact bad

noncomputable def toIndex (S : (certificateProblem C).Strategy) : (batchProblem lt).Strategy :=
  fun t=>match S t with
  | .request q => .request q
  | .answer H => .answer (chooseIndex C H)

theorem toIndexRequest (S : (certificateProblem C).Strategy)
    (t : (batchProblem lt).Transcript) (q : Batch) :
    toIndex C S t=.request q ↔ S t=.request q := by
  unfold toIndex
  cases h : S t <;> simp

theorem toIndexReachable (S : (certificateProblem C).Strategy) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) :
    (batchProblem lt).Reachable (toIndex C S) f t ↔ (certificateProblem C).Reachable S f t := by
  constructor
  · intro h
    induction h with
    | initial => exact .initial
    | @query t q hr hq ih => exact .query ih ((toIndexRequest C S t q).mp hq)
  · intro h
    refine @ReadingProblem.Reachable.rec (certificateProblem C) S f
      (fun t _ => (batchProblem lt).Reachable (toIndex C S) f t) .initial ?_ t h
    intro t q hr hq ih
    exact .query ih ((toIndexRequest C S t q).mpr hq)

theorem toIndexStep (S : (certificateProblem C).Strategy) :
    (batchProblem lt).step (toIndex C S)=(certificateProblem C).step S := by
  funext child parent
  apply propext
  unfold ReadingProblem.step
  exact ⟨fun ⟨f,q,h,ha,e⟩=>⟨f,q,(toIndexReachable C S f parent).mp h,
    (toIndexRequest C S parent q).mp ha,e⟩,
    fun ⟨f,q,h,ha,e⟩=>⟨f,q,(toIndexReachable C S f parent).mpr h,
      (toIndexRequest C S parent q).mpr ha,e⟩⟩

theorem toIndexCorrect (S : (certificateProblem C).Strategy)
    (H : (certificateProblem C).Correct S) : (batchProblem lt).Correct (toIndex C S) := by
  intro f
  obtain ⟨⟨t,A,ht,ha⟩,sound⟩ := H f
  constructor
  · refine ⟨t,chooseIndex C A,(toIndexReachable C S f t).mpr ht,?_⟩
    simp [toIndex,ha]
  · intro t i ht hi
    cases h : S t with
    | request q =>
      simp [toIndex,h] at hi
    | answer A =>
      have eq : chooseIndex C A=i := by simpa [toIndex,h] using hi
      rw [←eq]
      exact chooseIndexCorrect C A f (sound t A ((toIndexReachable C S f t).mp ht) h)

theorem toIndexSingle (S : (certificateProblem C).Strategy)
    (h : ∀ t q, S t=.request q → ∃ i, q.val=[i]) :
    SingleAdversary.Single (toIndex C S) :=
  fun t q hq=>h t q ((toIndexRequest C S t q).mp hq)

theorem recorded_true (S : (batchProblem lt).Strategy) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (h : (batchProblem lt).Reachable S f t) :
    ∀ i x, recorded t i x→f i=x := by
  induction h with
  | initial =>
    intro i x h
    obtain ⟨qr,hm,_,_⟩ := h
    cases hm
  | @query t q hr hq ih =>
    intro i x h
    obtain ⟨qr,hm,k,addr,v⟩ := h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with old|rfl
    · exact ih i x ⟨qr,old,k,addr,v⟩
    · change (show List Nat from q.val.map f)[k]?=some x at v
      rw [List.getElem?_map,addr] at v
      exact Option.some.inj v

theorem witnessFromEndpoints (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat), (batchProblem lt).Reachable S f t → S t=.answer i →
      recorded t i (f i) ∧ recorded t (i+1) (f (i+1))) :
    ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat), (batchProblem lt).Reachable S f t → S t=.answer i →
      ∃ x y, recorded t i x ∧ recorded t (i+1) y ∧ ¬lt y x := by
  intro f t i ht ha
  exact ⟨f i,f (i+1),(endpoints f t i ht ha).1,(endpoints f t i ht ha).2,(H f).2 t i ht ha⟩

def pairCells (i x y : Nat) : List (Nat×Nat) := [(i,x),(i+1,y)]

def pairCertificate (i x y : Nat) (h : ¬lt y x) : Certificate C :=
  ⟨pairCells i x y,(finiteSupport C _).mpr ⟨i,x,y,by simp [pairCells],by simp [pairCells],h⟩⟩

noncomputable def selectCertificate (dummy : Certificate C) (t : (batchProblem lt).Transcript)
    (i : Nat) : Certificate C := by
  classical
  exact if h : ∃ x y, recorded t i x ∧ recorded t (i+1) y ∧ ¬lt y x then
    let x := Classical.choose h
    let y := Classical.choose (Classical.choose_spec h)
    pairCertificate C i x y (Classical.choose_spec (Classical.choose_spec h)).2.2
  else dummy

theorem selectCertificate_true (dummy : Certificate C) (S : (batchProblem lt).Strategy)
    (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat)
    (hr : (batchProblem lt).Reachable S f t)
    (h : ∃ x y, recorded t i x ∧ recorded t (i+1) y ∧ ¬lt y x) :
    ∀ j x, (j,x)∈(selectCertificate C dummy t i).val → f j=x := by
  intro j x hm
  rw [selectCertificate,dite_eq_left h] at hm
  have hx := Classical.choose_spec (Classical.choose_spec h)
  change (j,x)∈pairCells i (Classical.choose h) (Classical.choose (Classical.choose_spec h)) at hm
  simp only [pairCells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact recorded_true S f t hr _ _ hx.1
  · exact recorded_true S f t hr _ _ hx.2.1

noncomputable def toProof (dummy : Certificate C) (S : (batchProblem lt).Strategy) :
    (certificateProblem C).Strategy :=
  fun t=>match S t with
  | .request q=>.request q
  | .answer i=>.answer (selectCertificate C dummy t i)

theorem toProofRequest (dummy : Certificate C) (S : (batchProblem lt).Strategy)
    (t : (batchProblem lt).Transcript) (q : Batch) :
    toProof C dummy S t=.request q ↔ S t=.request q := by
  unfold toProof
  cases h : S t <;> simp

theorem toProofReachable (dummy : Certificate C) (S : (batchProblem lt).Strategy) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) :
    (certificateProblem C).Reachable (toProof C dummy S) f t ↔ (batchProblem lt).Reachable S f t := by
  constructor
  · intro h
    refine @ReadingProblem.Reachable.rec (certificateProblem C) (toProof C dummy S) f
      (fun t _ => (batchProblem lt).Reachable S f t) .initial ?_ t h
    intro t q hr hq ih
    exact .query ih ((toProofRequest C dummy S t q).mp hq)
  · intro h
    induction h with
    | initial => exact .initial
    | @query t q hr hq ih => exact .query ih ((toProofRequest C dummy S t q).mpr hq)

theorem toProofStep (dummy : Certificate C) (S : (batchProblem lt).Strategy) :
    (certificateProblem C).step (toProof C dummy S)=(batchProblem lt).step S := by
  funext child parent
  apply propext
  unfold ReadingProblem.step
  exact ⟨fun ⟨f,q,h,ha,e⟩=>⟨f,q,(toProofReachable C dummy S f parent).mp h,
    (toProofRequest C dummy S parent q).mp ha,e⟩,
    fun ⟨f,q,h,ha,e⟩=>⟨f,q,(toProofReachable C dummy S f parent).mpr h,
      (toProofRequest C dummy S parent q).mpr ha,e⟩⟩

theorem toProofCorrect (dummy : Certificate C) (S : (batchProblem lt).Strategy)
    (H : (batchProblem lt).Correct S)
    (endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat), (batchProblem lt).Reachable S f t → S t=.answer i →
      recorded t i (f i) ∧ recorded t (i+1) (f (i+1))) :
    (certificateProblem C).Correct (toProof C dummy S) := by
  intro f
  obtain ⟨⟨t,i,ht,ha⟩,_⟩ := H f
  constructor
  · refine ⟨t,selectCertificate C dummy t i,(toProofReachable C dummy S f t).mpr ht,?_⟩
    simp [toProof,ha]
  · intro t A ht ha
    have hr := (toProofReachable C dummy S f t).mp ht
    cases h : S t with
    | request q => simp [toProof,h] at ha
    | answer i =>
      have eq : selectCertificate C dummy t i=A := by simpa [toProof,h] using ha
      subst A
      exact selectCertificate_true C dummy S f t i hr (witnessFromEndpoints S H endpoints f t i hr h)

theorem toProofSingle (dummy : Certificate C) (S : (batchProblem lt).Strategy)
    (h : SingleAdversary.Single S) :
    ∀ t q, toProof C dummy S t=.request q → ∃ i, q.val=[i] :=
  fun t q hq=>h t q ((toProofRequest C dummy S t q).mp hq)

/-- Every cell in the selected proof output is literally in the
recorded transcript. This is stronger than correctness of its answer. -/
theorem toProofRecorded (dummy : Certificate C) (S : (batchProblem lt).Strategy)
    (H : (batchProblem lt).Correct S)
    (endpoints : ∀ (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat),
      (batchProblem lt).Reachable S f t → S t=.answer i →
        recorded t i (f i) ∧ recorded t (i+1) (f (i+1)))
    (f : Nat→Nat) (t : (batchProblem lt).Transcript) (A : Certificate C)
    (hr : (certificateProblem C).Reachable (toProof C dummy S) f t)
    (ha : toProof C dummy S t=.answer A) :
    ∀ j x, (j,x)∈A.val→recorded t j x := by
  have ht := (toProofReachable C dummy S f t).mp hr
  cases h : S t with
  | request q => simp [toProof,h] at ha
  | answer i =>
    have eq : selectCertificate C dummy t i=A := by simpa [toProof,h] using ha
    subst A
    have ex := witnessFromEndpoints S H endpoints f t i ht h
    intro j x hm
    rw [selectCertificate,dite_eq_left ex] at hm
    have hx := Classical.choose_spec (Classical.choose_spec ex)
    simp only [pairCertificate,pairCells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx.1
    · exact hx.2.1

#print axioms toProofRecorded
#print axioms toIndexStep
#print axioms toIndexCorrect
#print axioms toProofStep
#print axioms toProofCorrect
end OrdinalAnalysis.ProofOutput
