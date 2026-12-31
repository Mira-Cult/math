import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RNSectorMembers

namespace ParameterFreeReaders.ObjectID
open RowRealizability

namespace RowProgram

def unionLeftSub (grade : Nat) (A B : Formula) :
    RowProgram grade (subset A (unionFormula A B)) where
  trace := .linked (ScopedProof.unionLeft A B) traceRoster![ProofTrace.dne grade 1 B]
  level := by
    apply (ScopedProof.unionLeft A B).proof.linkedLevelTyped
      (Nat.eq_zero_of_le_zero (ScopedProof.unionLeft A B).need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties grade)
    refine ⟨?_,True.intro⟩
    apply closedDNELevel
    intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) grade s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) grade s⟩
  real Mdl R ν := (ScopedProof.unionLeft A B).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.unionLeft A B).need)
    ⟨closedDNEReal Mdl.op R _ 1 B ν,True.intro⟩

end RowProgram

def sectorContains (grade : Nat) (D : Nat → Formula) (i : Nat) :
    (n : Nat) → i<n → RowProgram grade (subset (sliceFormula i (D i)) (sectorSum D n))
  | 0,hi => False.elim (by omega)
  | n+1,hi =>
    if he : i=n then by
      subst i
      exact RowProgram.logic (ScopedProof.unionRight (sectorSum D n) (sliceFormula n (D n)))
    else
      RowProgram.subsetTrans grade (sliceFormula i (D i)) (sectorSum D n) (sectorSum D (n+1))
        (sectorContains grade D i n (by omega))
        (RowProgram.unionLeftSub grade (sectorSum D n) (sliceFormula n (D n)))

def rnMemberStatement (m k i : Nat) (S : Formula) : Formula :=
  allClose 3 (.imp (unaryAt (RNFormula m (k+1)) 3 2)
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom i (.var 0) (.var 1)) (unaryAt S 3 1))))

theorem rnLowMemberExact (m k i : Nat) :
    rnMemberStatement m k i (sliceFormula i (rowAtom i (.var 0)))=rnLowMemberStatement m k i := by
  unfold rnMemberStatement
  rw [sliceFormulaAt]
  rfl

theorem rnHighMemberExact (m k : Nat) :
    rnMemberStatement m k m (sliceFormula m ((RNFormula m k).conj (OAtom m (.var 0))))=rnHighMemberStatement m k := by
  unfold rnMemberStatement
  rw [sliceFormulaAt]
  rfl

def rnSectorMemberProgram (grade m k i : Nat) (hi : i≤m) :
    RowProgram grade (rnMemberStatement m k i (sliceFormula i (rnAlphabet m k i))) :=
  if h : i<m then by
    rw [rnAlphabet,ite_eq_left h,rnLowMemberExact]
    exact rnLowMemberProgram grade m k i h
  else by
    have he : i=m := by omega
    subst i
    rw [rnAlphabet,ite_eq_right (Nat.lt_irrefl _),rnHighMemberExact]
    exact rnHighMemberProgram grade m k

namespace ScopedProof

def rnMemberToSum (m k i : Nat) (A B : Formula) :
    ScopedProof [] (.imp (rnMemberStatement m k i A) (.imp (subset A B) (rnMemberStatement m k i B))) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [subset A B,rnMemberStatement m k i A]
  let Γa := principalPairAtom i (.var 0) (.var 1)::memberAtom (.var 1) (.var 2)::
    unaryAt (RNFormula m (k+1)) 3 2::shiftContext 3 Γ
  change ScopedProof Γa (unaryAt B 3 1) 3
  have ha := weakenLeft (q:=principalPairAtom i (.var 0) (.var 1)) (weakenLeft (q:=memberAtom (.var 1) (.var 2))
    (weakenLeft (q:=unaryAt (RNFormula m (k+1)) 3 2) (openThree
      (show ScopedProof Γ (rnMemberStatement m k i A) 0 from .hyp 1 rfl))))
  have hA := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE ha (.hyp 2 rfl)) (.hyp 1 rfl)) (.hyp 0 rfl)
  have hS : ScopedProof Γa (shiftedFormula 3 (subset A B)) 3 :=
    weakenLeft (weakenLeft (weakenLeft (shiftTimes (show ScopedProof Γ (subset A B) 0 from .hyp 0 rfl) 3)))
  have hS' := specializeShifted [1] (by decide) hS
  have he : shiftedSpecializeMap 3 [1]=unaryMap 3 1 := by
    funext j; cases j with
    | zero => rfl
    | succ j => exact shiftedSpecializeAbove 3 [1] j
  rw [he] at hS'
  exact .impE hS' hA

end ScopedProof

def rnMemberSumProgram (grade m k i : Nat) (hi : i<m+1) :
    RowProgram grade (rnMemberStatement m k i (sectorSum (rnAlphabet m k) (m+1))) :=
  (RowProgram.logic (ScopedProof.rnMemberToSum m k i (sliceFormula i (rnAlphabet m k i))
    (sectorSum (rnAlphabet m k) (m+1)))).impE (rnSectorMemberProgram grade m k i (by omega)) |>.impE
    (sectorContains grade (rnAlphabet m k) i (m+1) hi)

/-- Executable finite proof-program rosters, used to install a
variable number of source formulas without existential proof search. -/
inductive RowRoster (grade : Nat) : List Formula → Type where
  | empty : RowRoster grade []
  | push {p Γ} : RowProgram grade p → RowRoster grade Γ → RowRoster grade (p::Γ)

namespace RowRoster

def nil (grade : Nat) : RowRoster grade [] := .empty

def cons {grade p Γ} (h : RowProgram grade p) (r : RowRoster grade Γ) :
    RowRoster grade (p::Γ) := .push h r

def traces {grade Γ} : RowRoster grade Γ → ProofTraceRoster grade Γ
  | .empty => .nil
  | .push h r => .cons h.trace r.traces

def terms {grade Γ} (r : RowRoster grade Γ) : List Term := r.traces.terms

theorem typed {grade Γ} (r : RowRoster grade Γ) :
    CheckedRoster grade (rowAtomType arithmeticBaseTy grade) Γ r.terms := by
  induction r with
  | empty => trivial
  | push h r ih => exact ⟨h.level,ih⟩

theorem real {grade Γ} (r : RowRoster grade Γ) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealizingRoster Mdl.op R (rowInterpretation Mdl.op R Mdl.base grade) ν Γ r.terms := by
  induction r with
  | empty => trivial
  | push h r ih => exact ⟨h.real Mdl R ν,ih⟩

def compile {grade Γ p} (d : ScopedProof Γ p 0) (r : RowRoster grade Γ) :
    RowProgram grade p :=
  ⟨.linked d r.traces,
    d.proof.linkedLevelTyped (Nat.eq_zero_of_le_zero d.need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties grade) r.typed,
    fun Mdl R ν => d.proof.linkedReal (Nat.eq_zero_of_le_zero d.need) (r.real Mdl R ν)⟩

def mapNat (grade : Nat) (F : Nat → Formula) (h : Nat → Prop)
    (f : ∀ i,h i → RowProgram grade (F i)) :
    (xs : List Nat) → (∀ i∈xs,h i) → RowRoster grade (xs.map F)
  | [],_ => nil grade
  | i::xs,hs => cons (f i (hs i (by simp))) (mapNat grade F h f xs (fun j hj => hs j (by simp [hj])))

end RowRoster

def rnMemberRoster (m k : Nat) : List Formula :=
  (List.range (m+1)).map (fun i => rnMemberStatement m k i (sectorSum (rnAlphabet m k) (m+1)))

def rnMemberPrograms (grade m k : Nat) : RowRoster grade (rnMemberRoster m k) :=
  RowRoster.mapNat grade _ (fun i => i<m+1) (rnMemberSumProgram grade m k)
    (List.range (m+1)) (fun _ hi => List.mem_range.mp hi)

#print axioms sectorContains
#print axioms rnMemberSumProgram
#print axioms rnMemberPrograms

end ParameterFreeReaders.ObjectID
