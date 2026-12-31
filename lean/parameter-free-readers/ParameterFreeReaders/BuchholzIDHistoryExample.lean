import ParameterFreeReaders.BuchholzIDHistoryLabels

namespace ParameterFreeReaders.Buchholz.ID.HistoryExample
open ParameterFreeReaders.Buchholz

def bank : Bank where
  operators := [accessibilityOperator 0]
  positive := by
    intro i A h
    cases i with
    | zero =>
      simp at h
      subst A
      exact ⟨trivial,Or.inr ⟨rfl,rfl⟩⟩
    | succ i => simp at h

theorem bankScoped : bank.scoped := by
  intro i A h
  cases i with
  | zero =>
    simp [bank] at h
    subst A
    simp [accessibilityOperator,Formula.free,NTerm.free,bindFree]
  | succ i => simp [bank] at h

/-- The only comparison edge is 1 → 0. -/
def truth (_ : Nat) : List Nat → Bool
  | [y,x] => y==0 && x==1
  | _ => false

def body (x : Nat) : Formula :=
  .disj (.arith 0 [.var 0,.num x] false) (.row 0 (.var 0) true)

def zeroProof : StandardProof bank truth [pointAtom 0] :=
  .closure [] 0 (.num 0) (by decide)
    (.all [] (body 0)
      (.disj [] (.arith 0 [.var 0,.num 0] false) (.row 0 (.var 0) true) false
        (.arithmetic 0 [.var 0,.num 0] false (by intro env; simp [truth,NTerm.eval]))))

def F : Formula := body 1

def Fzero : StandardProof bank truth [F.at (.num 0)] :=
  .disj [] (.arith 0 [.num 0,.num 1] false) (pointAtom 0) true zeroProof

def Fsucc : StandardProof bank truth [F.shiftParams.at (.succ (.var 0))] :=
  .disj [] (.arith 0 [.succ (.var 0),.num 1] false) (.row 0 (.succ (.var 0)) true) false
    (.arithmetic 0 [.succ (.var 0),.num 1] false (by intro env; simp [truth,NTerm.eval,NTerm.succ,NTerm.add]))

def noFailure : StandardProof bank truth [F.inductionFailure.neg] :=
  .all [] (.disj F.neg (F.shiftParams.at (.succ (.var 0))))
    (.disj [] F.neg (F.shiftParams.at (.succ (.var 0))) true Fsucc)

def Fany : StandardProof bank truth [F.at (.var 0)] :=
  let d₀ := StandardProof.ind F (.var 0) (B:=bank) (truth:=truth)
  let d₁ := StandardProof.cut [F.inductionFailure,F.at (.var 0)] (F.at (.num 0))
    (.weaken (fun p h=>by simp_all [List.mem_cons]) Fzero) d₀
  StandardProof.cut [F.at (.var 0)] F.inductionFailure d₁
    (.weaken (fun p h=>by simp_all [List.mem_cons]) noFailure)

def oneProof : StandardProof bank truth [pointAtom 1] :=
  .closure [] 0 (.num 1) (by decide) (.all [] F Fany)

theorem pathOne : HistoryValid truth 0 [1] := by
  intro i x y hx hy
  cases i with
  | zero => cases hy
  | succ i => simp at hx

theorem pathOneZero : HistoryValid truth 0 [1,0] := by
  intro i x y hx hy
  cases i with
  | zero =>
    simp at hx hy
    subst x; subst y
    rfl
  | succ i =>
    cases i with
    | zero => cases hy
    | succ i => simp at hx

def labelOne : Term := historyLabel bank bankScoped truth 0 1 rfl oneProof [1] (by simp) pathOne

def labelOneZero : Term := historyLabel bank bankScoped truth 0 1 rfl oneProof [1,0] (by simp) pathOneZero

theorem strictExample : LT labelOneZero labelOne :=
  historyLabelStrict bank bankScoped truth 0 1 rfl oneProof [1] 0 (by simp) pathOne pathOneZero

-- Materialize both actual finite labels, in addition to the kernel comparison.
#eval (legalBool labelOne,legalBool labelOneZero)
#eval (labelOneZero.render.length,labelOne.render.length)

#print axioms strictExample

end ParameterFreeReaders.Buchholz.ID.HistoryExample
