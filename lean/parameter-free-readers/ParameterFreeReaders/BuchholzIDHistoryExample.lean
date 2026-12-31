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

/-- A genuinely later predicate occurs negatively in an earlier
leastness instance. The corresponding substitution really encounters
a selected closure of row zero. -/
def twoRows : Bank where
  operators := [.arith 0 [] true,.arith 1 [] true]
  positive := by
    intro i A h
    cases i with
    | zero => simp at h; subst A; trivial
    | succ i =>
      cases i with
      | zero => simp at h; subst A; trivial
      | succ i => simp at h

theorem twoRowsScoped : twoRows.scoped := by
  intro i A h
  cases i with
  | zero => simp [twoRows] at h; subst A; simp [Formula.free]
  | succ i =>
    cases i with
    | zero => simp [twoRows] at h; subst A; simp [Formula.free]
    | succ i => simp [twoRows] at h

def laterF : Formula := .row 1 (.var 0) false

theorem laterNotLower : ¬laterF.lower 0 := by simp [laterF,Formula.lower]

def fullLeast : StandardProof twoRows (fun _ _=>true)
    [.row 0 (.num 0) false,twoRows.closureFailure 0 laterF,laterF.at (.num 0)] :=
  .least 0 laterF (.num 0) (by decide)

def fullSubstitution : Proof :=
  .S 0 laterF [pointAtom 0]
    (.D 0 (.closure 0 (.num 0) (.ax [.arith 0 [] true])))

theorem fullSubstitutionValid : LogicalValid twoRows (fun _ _=>true) fullSubstitution := by
  refine ⟨?_,⟨.closure 0 (.num 0) (.ax [.arith 0 [] true]),rfl,rfl,?_,rfl⟩,rfl,?_,⟨?_,?_⟩⟩
  · intro p hp; have he := List.mem_singleton.mp hp; subst p; exact Or.inr ⟨rfl,rfl⟩
  · intro p hp
    simp [Proof.sequent,twoRows,Bank.operator,Sequent.remove] at hp
    rcases hp with rfl|⟨rfl,_⟩ <;> first | trivial | exact Or.inr ⟨rfl,rfl⟩
  · intro p hp
    simp [Proof.sequent,twoRows,Bank.operator,Sequent.remove] at hp
    rcases hp with rfl|⟨rfl,_⟩ <;> first | trivial | exact Or.inr ⟨rfl,rfl⟩
  · decide
  · exact ClosedAxValid.toOpen (Or.inr (fun env=>⟨0,[],true,by simp,rfl⟩))

theorem fullSubstitutionGood :
    (fullSubstitution.expose twoRows (fun _ _=>true)).good twoRows (fun _ _=>true)
      (fullSubstitution.sequent twoRows) :=
  fullSubstitution.exposeGood twoRows twoRowsScoped (fun _ _=>true) fullSubstitutionValid rfl

/-- Neither literal is uniformly true; the finite arithmetic
disjunction is true at every numerical environment. -/
def parityTruth (s : Nat) (args : List Nat) : Bool :=
  if s=0 then args.headD 0 % 2 == 0 else args.headD 0 % 2 == 1

def parityClause : StandardProof twoRows parityTruth
    [.arith 0 [.var 0] true,.arith 1 [.var 0] true] :=
  .arithmeticClause _ (by intro p hp; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp; rcases hp with rfl|rfl <;> trivial)
    (by
      intro env
      by_cases h : env 0 % 2=0
      · exact ⟨0,[.var 0],true,by simp,by simp [parityTruth,NTerm.eval,h]⟩
      · have he : env 0 % 2=1 := by omega
        exact ⟨1,[.var 0],true,by simp,by simp [parityTruth,NTerm.eval,he]⟩)

#print axioms fullSubstitutionGood
#print axioms parityClause

end ParameterFreeReaders.Buchholz.ID.HistoryExample
