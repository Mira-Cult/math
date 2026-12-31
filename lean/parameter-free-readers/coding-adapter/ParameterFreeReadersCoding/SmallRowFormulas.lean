import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.FinalCutProgram

namespace ParameterFreeReaders.ObjectID

theorem Formula.renameOnVars (p : Formula) (r s : Nat → Nat)
    (h : ∀ i∈p.vars,r i=s i) : p.rename r=p.rename s := by
  induction p generalizing r s with
  | atom n args =>
    simp only [Formula.rename]
    congr 1
    apply List.map_congr_left
    intro a ha
    cases a with
    | lit v => rfl
    | var i =>
      change Argument.var (r i)=Argument.var (s i)
      congr 1
      apply h i
      simp only [Formula.vars,List.mem_flatMap]
      exact ⟨Argument.var i,ha,by simp [Argument.vars]⟩
  | bot => rfl
  | imp p q hp hq =>
    simp only [Formula.rename]
    rw [hp r s (fun i hi => h i (List.mem_append_left _ hi)),
      hq r s (fun i hi => h i (List.mem_append_right _ hi))]
  | all p ih =>
    simp only [Formula.rename]
    congr 1
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      change r i+1=s i+1
      congr 1
      apply h i
      simp only [Formula.vars,List.mem_map,List.mem_filter]
      exact ⟨i+1,⟨hi,by simp⟩,rfl⟩

theorem priorRowsVars (m : Nat) : ∀ i∈(priorRows m).vars,i=0 := by
  induction m with
  | zero => simp [priorRows,Formula.top,Formula.vars]
  | succ m ih =>
    intro i hi
    have hv : (priorRows (m+1)).vars=(priorRows m).vars++[0] := by
      simp [priorRows,Formula.conj,Formula.neg,Formula.vars,FAtom,rowAtom,Argument.vars]
    rw [hv] at hi
    rcases List.mem_append.mp hi with h|h
    · exact ih i h
    · simpa using h

theorem guardVars (j : Nat) : ∀ i∈(guard j).vars,i=0 := by
  intro i hi
  have hv : (guard j).vars=[0,0]++(priorRows j).vars := by
    simp [guard,Formula.conj,Formula.neg,Formula.vars,legalAtom,OAtom,Argument.vars]
  rw [hv] at hi
  rcases List.mem_append.mp hi with h|h
  · simpa using h
  · exact priorRowsVars j i h

def smallClause (i : Nat) : Formula :=
  .imp (OAtom i (.var 1)) (.imp (ltAtom (.var 0) (.var 1))
    (.imp (guard i) (rowAtom i (.var 0))))

def smallAll : Nat → Formula
  | 0 => Formula.top
  | m+1 => (smallAll m).conj (smallClause m)

def binaryMap (k s t : Nat) : Nat → Nat
  | 0 => s
  | 1 => t
  | i+2 => i+k

def binaryAt (P : Formula) (k s t : Nat) : Formula := P.rename (binaryMap k s t)

def smallClauseAt (i k s t : Nat) : Formula :=
  .imp (OAtom i (.var t)) (.imp (ltAtom (.var s) (.var t))
    (.imp (unaryAt (guard i) k s) (rowAtom i (.var s))))

theorem smallClauseAtExact (i k s t : Nat) :
    binaryAt (smallClause i) k s t=smallClauseAt i k s t := by
  have he : (guard i).rename (binaryMap k s t)=(guard i).rename (unaryMap k s) :=
    Formula.renameOnVars _ _ _ (fun j hj => by rw [guardVars i j hj]; rfl)
  unfold binaryAt smallClause smallClauseAt unaryAt
  simp only [Formula.rename]
  rw [he]
  rfl

theorem binaryAtNatural (P : Formula) (k s : Nat) :
    binaryAt P (k+1) s k=unaryAt P k s := by
  unfold binaryAt unaryAt
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i <;> simp [binaryMap,unaryMap] <;> omega

theorem shiftedSpecializeTwo (k s t : Nat) :
    shiftedSpecializeMap k [t,s]=binaryMap k s t := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => exact shiftedSpecializeAbove k [t,s] i

theorem binaryAtShift (P : Formula) (k s t : Nat) :
    (binaryAt P k s t).shift=binaryAt P (k+1) (s+1) (t+1) := by
  unfold binaryAt Formula.shift
  rw [Formula.rename_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

def smallProjectionStatement (m i : Nat) : Formula :=
  allClose 2 (.imp (smallAll m) (smallClause i))

def smallProjectionRoster (m : Nat) : List Formula :=
  ((List.range (m+1)).map (fun n => allClose 2 (dneStatement (smallAll n))))++
    ((List.range m).map (fun i => allClose 2 (dneStatement (smallClause i))))

namespace ScopedProof

def extractSmall {Γ n} (i : Nat) :
    (m : Nat) → i<m → ScopedProof Γ (smallAll m) n →
    (∀ j, j≤m → ScopedProof Γ (dneStatement (smallAll j)) n) →
    (∀ j, j<m → ScopedProof Γ (dneStatement (smallClause j)) n) →
    ScopedProof Γ (smallClause i) n
  | 0,hi,_,_,_ => False.elim (by omega)
  | m+1,hi,h,hD,hC =>
    if he : i=m then by
      subst i
      exact conjRight (hC m (Nat.lt_succ_self _)) h
    else
      extractSmall i m (by omega) (conjLeft (hD m (by omega)) h)
        (fun j hj => hD j (by omega)) (fun j hj => hC j (by omega))

def smallProjection (m i : Nat) (hi : i<m) :
    ScopedProof (smallProjectionRoster m) (smallProjectionStatement m i) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := smallProjectionRoster m
  let Δ := smallAll m::shiftContext 2 Γ
  change ScopedProof Δ (smallClause i) 2
  let lift2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Δ q 2 :=
    weakenLeft (openShifted (openShifted h))
  apply extractSmall i m hi (.hyp 0 rfl)
  · intro j hj
    have hmem : allClose 2 (dneStatement (smallAll j))∈Γ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    exact lift2 (.hypMem hmem)
  · intro j hj
    have hmem : allClose 2 (dneStatement (smallClause j))∈Γ :=
      List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
    exact lift2 (.hypMem hmem)

def smallProjectionAt {Γ m i k : _} (s t : Nat) (hs : s<k) (ht : t<k)
    (h : ScopedProof Γ (shiftedFormula k (smallProjectionStatement m i)) k) :
    ScopedProof Γ (.imp (binaryAt (smallAll m) k s t) (smallClauseAt i k s t)) k := by
  have h' := specializeShifted [t,s] (by
    intro x hx; simp at hx; rcases hx with h|h <;> subst x <;> assumption) h
  rw [shiftedSpecializeTwo] at h'
  change ScopedProof Γ (.imp (binaryAt (smallAll m) k s t) (binaryAt (smallClause i) k s t)) k at h'
  rwa [smallClauseAtExact] at h'

/-- A local numeric induction hypothesis can mention a fixed external
term parameter. Its runtime scope can therefore exceed the number
of newly introduced local registers. -/
def belowNatUseMore {Γ Q k t n : _} (u : Nat) (hu : u<n)
    (h : ScopedProof Γ (unaryAt (belowNat Q) k t) n) :
    ScopedProof Γ (.imp (natLTAtom (.var u) (.var t)) (unaryAt Q k u)) n := by
  have he : unaryAt (belowNat Q) k t =
      .all (.imp (natLTAtom (.var 0) (.var (t+1))) (unaryAt Q (k+1) 0)) := by
    unfold unaryAt belowNat
    simp only [Formula.rename]
    have hp : (unaryAt Q 2 0).rename (liftRen (unaryMap k t)) =
        Q.rename (unaryMap (k+1) 0) := unaryAtRename Q _ rfl (fun i => by rfl)
    rw [hp]
    rfl
  rw [he] at h
  have h' := allE u hu h
  change ScopedProof Γ (.imp ((natLTAtom (.var 0) (.var (t+1))).inst u)
    ((unaryAt Q (k+1) 0).inst u)) n at h'
  rw [unaryAtInst] at h'
  exact h'

end ScopedProof

namespace RowRoster

def append {grade Γ Δ} (r : RowRoster grade Γ) (s : RowRoster grade Δ) : RowRoster grade (Γ++Δ) where
  terms := r.terms++s.terms
  typed := by
    have h := r.typed
    induction Γ with
    | nil =>
      cases hr : r.terms with
      | nil => simpa [hr] using s.typed
      | cons a as => simp [hr,CheckedRoster] at h
    | cons p Γ ih =>
      cases hr : r.terms with
      | nil => simp [hr,CheckedRoster] at h
      | cons a as =>
        rw [hr] at h
        exact ⟨h.1,ih ⟨as,h.2,fun Mdl R ν => by
          have hs := r.real Mdl R ν; rw [hr] at hs; exact hs.2⟩ h.2⟩
  real Mdl R ν := by
    have h := r.real Mdl R ν
    induction Γ with
    | nil =>
      cases hr : r.terms with
      | nil => simpa [hr] using s.real Mdl R ν
      | cons a as => simp [hr,RealizingRoster] at h
    | cons p Γ ih =>
      cases hr : r.terms with
      | nil => simp [hr,RealizingRoster] at h
      | cons a as =>
        rw [hr] at h
        exact ⟨h.1,ih ⟨as,by have hs := r.typed; rw [hr] at hs; exact hs.2,fun Mdl R ν => by
          have hs := r.real Mdl R ν; rw [hr] at hs; exact hs.2⟩ h.2⟩

end RowRoster

def smallProjectionProgram (grade m i : Nat) (hi : i<m) :
    RowProgram grade (smallProjectionStatement m i) :=
  RowRoster.compile (ScopedProof.smallProjection m i hi)
    ((RowRoster.mapNat grade (fun n => allClose 2 (dneStatement (smallAll n))) (fun _ => True)
      (fun n _ => RowProgram.dne grade 2 (smallAll n)) (List.range (m+1)) (fun _ _ => True.intro)).append
      (RowRoster.mapNat grade (fun j => allClose 2 (dneStatement (smallClause j))) (fun _ => True)
        (fun j _ => RowProgram.dne grade 2 (smallClause j)) (List.range m) (fun _ _ => True.intro)))

#print axioms smallProjectionProgram
#print axioms ScopedProof.belowNatUseMore

end ParameterFreeReaders.ObjectID
