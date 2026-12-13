import Z2DonorSchedule93Exact

namespace Z2DonorCreditOrdinal
open Z2HeaderWave93Exact Z2HeaderCaller93Exact Z2DonorSchedule93Exact

def paint (j : Nat) : List Nat → List Nat
  | [] => []
  | a::as =>
      if a=2 then
        if j=0 then 14::as else 2::paint (j-1) as
      else a::paint j as

def unpaint (w : List Nat) : List Nat := w.map fun x => if x=14 then 2 else x

def hasX (w : List Nat) : Bool := w.contains 2

def firstMode (w : List Nat) : Mode := if hasX w then .off else .on

theorem paintLength (j : Nat) (w : List Nat) : (paint j w).length=w.length := by
  induction w generalizing j with
  | nil => rfl
  | cons a as ih =>
    by_cases ax:a=2
    · by_cases z:j=0 <;> simp [paint,ax,z,ih]
    · simp [paint,ax,ih]

theorem unpaintPlain {w : List Nat} (ok : PlainBody w) : unpaint w=w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl <;> simp [unpaint,show List.map (fun x => if x=14 then 2 else x) as=as from ih rest]

theorem paintUndo (j : Nat) {w : List Nat} (ok : PlainBody w) : unpaint (paint j w)=w := by
  induction w generalizing j with
  | nil => rfl
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl
    · by_cases z:j=0
      · have r := unpaintPlain rest
        simpa [paint,z,unpaint] using (congrArg (List.cons 2) r)
      · have r := ih (j-1) rest
        simpa [paint,z,unpaint] using (congrArg (List.cons 2) r)
    · have r := ih j rest
      simpa [paint,unpaint] using (congrArg (List.cons 3) r)

theorem passOffPlain {w : List Nat} (ok : PlainBody w) : pass .off w=some (.off,w) := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl <;> simp [pass,rule,ih rest]

theorem passOnPaint {w : List Nat} (ok : PlainBody w) :
    pass .on w=some (firstMode w,paint 0 w) := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl
    · simp [pass,rule,paint,firstMode,hasX,passOffPlain rest]
    · simp [pass,rule,paint,firstMode,hasX,ih rest]

theorem passOffShift (j : Nat) {w : List Nat} (ok : PlainBody w) :
    ∃ m, pass .off (paint j w)=some (m,paint (j+1) w) := by
  induction w generalizing j with
  | nil => exact ⟨.off,rfl⟩
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl
    · cases j with
      | zero => exact ⟨firstMode as,by simp [pass,rule,paint,passOnPaint rest]⟩
      | succ j =>
        obtain ⟨m,e⟩ := ih j rest
        exact ⟨m,by simp [pass,rule,paint,e]⟩
    · obtain ⟨m,e⟩ := ih j rest
      exact ⟨m,by simp [pass,rule,paint,e]⟩

/-- A new strict source paints occurrence two of its physically present
    Xs (the old first X itself is handled by the clone writer). -/
theorem newBody {tail : List Nat} (p : PlainBody tail) :
    pass .first (2::tail)=some (firstMode tail,3::paint 0 tail) := by
  simp [pass,rule,passOnPaint p]

/-- On every later wave, one credit moves exactly one explicit X to the
    right; an already implicit insertion boundary remains unmaterialized. -/
theorem oldBody (j : Nat) {tail : List Nat} (p : PlainBody tail) :
    ∃ m, pass .first (3::paint j tail)=some (m,3::paint (j+1) tail) := by
  obtain ⟨m,e⟩ := passOffShift j p
  exact ⟨m,by simp [pass,rule,e]⟩

def countX : List Nat → Nat
  | [] => 0
  | a::as => if a=2 then countX as+1 else countX as

def emit (b : Nat) : List Nat → List Nat
  | [] => []
  | a::as => if a=14 then List.replicate (b+1) 2 ++ emit b as
             else a :: emit b as

def insertAtX (j b : Nat) : List Nat → List Nat
  | [] => List.replicate b 2
  | a::as =>
      if a=2 then
        if j=0 then List.replicate b 2 ++ a::as else a::insertAtX (j-1) b as
      else a::insertAtX j b as

theorem emitPlain {w : List Nat} (ok : PlainBody w) (b : Nat) : emit b w=w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl <;> simp [emit,ih rest]

theorem repsAppend (b m : Nat) : List.replicate b 2 ++ List.replicate m 2 = List.replicate (b+m) 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ,show b+1+m=(b+m)+1 by omega,List.replicate_succ]
    simp [ih]

theorem insertAllX (j b m : Nat) :
    insertAtX j b (List.replicate m 2)=List.replicate (m+b) 2 := by
  induction m generalizing j with
  | zero => simp [insertAtX]
  | succ m ih =>
    rw [List.replicate_succ]
    cases j with
    | zero =>
      change List.replicate b 2 ++ 2::List.replicate m 2 = List.replicate (m+1+b) 2
      rw [←List.replicate_succ,repsAppend]
      congr 1
      omega
    | succ j =>
      simp [insertAtX,ih,List.replicate_succ,show m+1+b=m+b+1 by omega]

/-- Compressed trailing-X padding is exact at every donor boundary. If the
    distinguished X is absent, all b insertions are absorbed into padding;
    there are no later R letters which would see an altered parent gap. -/
theorem paddedInsert (j b m : Nat) {w : List Nat} (ok : PlainBody w) :
    insertAtX j b (w++List.replicate m 2) =
      emit b (paint j w) ++ List.replicate (m + if j<countX w then 0 else b) 2 := by
  induction w generalizing j with
  | nil => simpa [paint,emit,countX] using insertAllX j b m
  | cons a as ih =>
    have first := ok a (by simp)
    have rest : PlainBody as := fun x hx => ok x (List.mem_cons_of_mem a hx)
    rcases first with rfl|rfl
    · cases j with
      | zero =>
        have pos : 0<countX as+1 := by omega
        have e : List.replicate b 2 ++ [2] = List.replicate (b+1) 2 :=
          repsAppend b 1
        simp [insertAtX,paint,emit,countX,pos,emitPlain rest]
        calc
          _ = (List.replicate b 2 ++ [2]) ++ (as ++ List.replicate m 2) :=
            (List.append_assoc _ _ _).symm
          _ = _ := by rw [e]
      | succ j =>
        have z : j+1<countX as+1 ↔ j<countX as := by omega
        simp [List.cons_append,insertAtX,paint,emit,countX,z,ih j rest]
    · simp [List.cons_append,insertAtX,paint,emit,countX,ih j rest]

#print axioms paddedInsert
#print axioms newBody
#print axioms oldBody
#print axioms paintUndo
end Z2DonorCreditOrdinal
