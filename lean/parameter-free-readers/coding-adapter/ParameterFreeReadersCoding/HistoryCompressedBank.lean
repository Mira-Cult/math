import ParameterFreeReaders.BuchholzIDSourceRowReplace
import ParameterFreeReadersCoding.HistoryDirectTop
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource

/-- The arithmetic history cone interprets configuration row2.
Numeric row1 is reflexive equality (its leastness is discharged by
ordinary induction). All actual ordered alias rows are shifted down
by exactly two, retaining history row0. -/
def historyPhi (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) : Nat→Formula
  | 0=>.row 0 (.var 0) true
  | 1=>.arith eq [.var 0,.var 0] true
  | 2=>reachOK p t
  | n+3=>.row (n+1) (.var 0) true

theorem reachOKUnary (p : PR 3) (t : ParameterFreeReaders.Term) :
    ∀ n∈(reachOK p t).free,n=0 := by
  intro n hn
  simp [reachOK,accessCone,good,relationLiteral,graphLiteral,Atom.form,Formula.free_neg,Formula.free,NTerm.free,NTerm.rename,bindFree] at hn
  exact hn

theorem historyPhiUnary (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) :
    ∀ i,∀ n∈(historyPhi p t eq i).free,n=0 := by
  intro i n hn
  cases i with
  | zero => simpa [historyPhi,Formula.free,NTerm.free] using hn
  | succ i =>
    cases i with
    | zero => simpa [historyPhi,Formula.free,NTerm.free] using hn
    | succ i =>
      cases i with
      | zero => exact reachOKUnary p t n hn
      | succ i => simpa [historyPhi,Formula.free,NTerm.free] using hn

theorem historyPhiAlias (p : PR 3) (t : ParameterFreeReaders.Term) (eq i : Nat) (hi : 3≤i) :
    historyPhi p t eq i=.row (i-2) (.var 0) true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  simp [historyPhi]

theorem reachOKLower (p : PR 3) (t : ParameterFreeReaders.Term) (j : Nat) (hj : 0<j) :
    (reachOK p t).lower j := by
  simp [reachOK,accessCone,good,relationLiteral,graphLiteral,Atom.form,Formula.lower,Formula.neg,hj]

theorem phiLower (p : PR 3) (t : ParameterFreeReaders.Term) (eq i j : Nat) (hi : 3≤i) (hj : j<i) :
    (historyPhi p t eq j).lower (i-2) := by
  have htt : 0<i-2 := by omega
  cases j with
  | zero => simpa [historyPhi,Formula.lower] using htt
  | succ j =>
    cases j with
    | zero => trivial
    | succ j =>
      cases j with
      | zero => exact reachOKLower p t _ htt
      | succ j =>
        rw [historyPhiAlias p t eq _ (by omega)]
        change j+1<i-2
        omega

theorem mapLower (φ : Nat→Formula) (i j : Nat) (hp : ∀ k<i,(φ k).lower j)
    (F : Formula) (h : F.lower i) : (F.mapRows φ).lower j := by
  induction F with
  | arith => trivial
  | row k t b =>
    have h' := hp k h
    have ht : ((φ k).at t).lower j := (Formula.lower_subst _ _ _).mpr h'
    cases b
    · exact (Formula.lower_neg _ _).mpr ht
    · exact ht
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all a ia | ex a ia => exact ia h

theorem lowerPos (F : Formula) (j : Nat) (h : F.lower j) : F.pos j := by
  induction F with
  | arith => trivial
  | row i t b => exact Or.inl h
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all a ia | ex a ia => exact ia h

theorem mapPositive (φ : Nat→Formula) (i j : Nat)
    (hp : ∀ k<i,(φ k).lower j) (he : φ i=.row j (.var 0) true)
    (F : Formula) (h : F.pos i) : (F.mapRows φ).pos j := by
  induction F with
  | arith => trivial
  | row k t b =>
    rcases h with h|⟨hk,hb⟩
    · apply lowerPos
      exact mapLower φ i j hp (.row k t b) h
    · subst k; subst b
      change ((φ i).at t).pos j
      rw [he]
      exact Or.inr ⟨rfl,rfl⟩
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all a ia | ex a ia => exact ia h

def compressedOperators (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) : List Formula :=
  accessibilityOperatorAt 0 0 :: (B.operators.drop 3).map (Formula.mapRows (historyPhi p t eq))

def compressedBank (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) : Bank where
  operators := compressedOperators B p t eq
  positive := by
    intro i A h
    cases i with
    | zero =>
      simp [compressedOperators] at h
      subst A
      simp [accessibilityOperatorAt,Formula.pos]
    | succ i =>
      simp only [compressedOperators,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_drop] at h
      cases hb : B.operators[3+i]? with
      | none => simp [hb] at h
      | some F =>
        simp [hb] at h
        subst A
        have hh := B.positive (3+i) F hb
        have hc := mapPositive (historyPhi p t eq) (3+i) (3+i-2)
          (fun k hk=>phiLower p t eq (3+i) k (by omega) hk) (historyPhiAlias p t eq _ (by omega)) F hh
        have e : 3+i-2=i+1 := by omega
        rwa [e] at hc

theorem compressedBankLength (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat)
    (hLen : 3≤B.operators.length) :
    (compressedBank B p t eq).operators.length=B.operators.length-2 := by
  change (compressedOperators B p t eq).length=B.operators.length-2
  simp [compressedOperators]
  omega

theorem compressedBankScoped (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat)
    (hB : B.scoped) : (compressedBank B p t eq).scoped := by
  intro i A h n hn
  change (compressedOperators B p t eq)[i]?=some A at h
  cases i with
  | zero =>
    simp [compressedOperators] at h
    subst A
    simpa [accessibilityOperatorAt,Formula.free,NTerm.free,bindFree] using hn
  | succ i =>
    simp only [compressedOperators,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_drop] at h
    cases hb : B.operators[3+i]? with
    | none => simp [hb] at h
    | some F =>
      simp [hb] at h
      subst A
      exact hB (3+i) F hb n (Formula.mapRowsFree _ (historyPhiUnary _ _ _) F hn)

theorem compressedHistoryOperator (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) :
    (compressedBank B p t eq).operator 0=accessibilityOperatorAt 0 0 := rfl

theorem compressedAliasOperator (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq i : Nat)
    (hi : 3≤i) :
    (B.operator i).mapRows (historyPhi p t eq)=(compressedBank B p t eq).operator (i-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he : 3+n-2=n+1 := by omega
  rw [he]
  simp only [Bank.operator,compressedBank,compressedOperators,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_drop]
  cases hb : B.operators[3+n]? <;> rfl

#print axioms compressedBank
#print axioms compressedBankScoped
#print axioms compressedAliasOperator
end ParameterFreeReaders.Buchholz.ID.ND
