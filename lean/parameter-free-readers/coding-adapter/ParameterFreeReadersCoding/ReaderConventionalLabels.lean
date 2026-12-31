import ParameterFreeReadersCoding.HistoryPR
import ParameterFreeReaders.BuchholzIDHistoryLabels

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.KB

/-- Add a genuine greatest point at numerical code zero. Every
original padded history code is shifted by one. The comparator is
literal PR syntax, not a well-foundedness test. -/
def augmentedHistoryPR (p : PR 3) (t : Term) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  chooseZero y .zero
    (chooseZero x (inc .zero) (two (historyPR p t) (one pred y) (one pred x)))

theorem augmentedHistoryPRExact (p : PR 3) (t : Term) (y x : Nat) :
    test (augmentedHistoryPR p t) y x=1 ↔
      0<y ∧ (x=0 ∨ (0<x ∧ compare (dispatch p) t (y-1) (x-1)=true)) := by
  unfold test augmentedHistoryPR
  simp only [runChoose,runInc,runTwo,runOne,runPred]
  change (if y=0 then 0 else if x=0 then 1 else test (historyPR p t) (y-1) (x-1))=1 ↔ _
  by_cases hy : y=0 <;> by_cases hx : x=0 <;> simp [hy,hx,historyPRExact, Nat.pos_iff_ne_zero]

theorem History.legalPrefix {Node : Type} {Next : Node → Nat → Node → Prop}
    {c : Node} (xs ys : List Nat) (h : ParameterFreeReaders.History.Legal Next c (xs++ys)) :
    ParameterFreeReaders.History.Legal Next c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨d,hd,ht⟩ := h
    exact ⟨d,hd,ih ht⟩

theorem kbAppend (xs : List Nat) (n : Nat) : ParameterFreeReaders.KB (xs++[n]) xs := by
  induction xs with
  | nil => exact .extendRoot
  | cons i xs ih => exact .same ih

theorem historyPRAppend (p : PR 3) (t : Term) (xs : List Nat) (n : Nat)
    (h : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    test (historyPR p t) (pack (xs++[n])) (pack xs)=1 := by
  apply (historyPRExact p t _ _).mpr
  obtain ⟨a,ha,hav⟩ := decodeLegal_complete h
  obtain ⟨b,hb,hbv⟩ := decodeLegal_complete (History.legalPrefix xs [n] h)
  unfold Numeric.compare Numeric.decode
  rw [unpack_pack,unpack_pack,ha,hb,ParameterFreeReaders.KB.lt_iff,hav,hbv]
  exact kbAppend xs n

/-- List of points along the actual execution prefix chain, starting
at the additional greatest point. -/
def prefixPoints (pre : List Nat) : List Nat → List Nat
  | [] => [pack pre+1]
  | i::xs => (pack pre+1)::prefixPoints (pre++[i]) xs

def readerHistoryPoints (xs : List Nat) : List Nat := 0::prefixPoints [] xs

theorem prefixPointsAppend (pre xs : List Nat) (n : Nat) :
    prefixPoints pre (xs++[n])=prefixPoints pre xs++[pack (pre++xs++[n])+1] := by
  induction xs generalizing pre with
  | nil => simp [prefixPoints]
  | cons i xs ih =>
    simp only [List.cons_append,prefixPoints,ih,List.append_assoc,List.nil_append]

theorem readerHistoryPointsAppend (xs : List Nat) (n : Nat) :
    readerHistoryPoints (xs++[n])=readerHistoryPoints xs++[pack (xs++[n])+1] := by
  simp [readerHistoryPoints,prefixPointsAppend]

theorem prefixPointsFirst (pre xs : List Nat) : (prefixPoints pre xs)[0]?=some (pack pre+1) := by
  cases xs <;> rfl

open ParameterFreeReaders.Buchholz.ID in
theorem prefixPointsValid (p : PR 3) (t : Term) (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x, truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (pre xs : List Nat)
    (h : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (pre++xs)) :
    HistoryValid truth r (prefixPoints pre xs) := by
  induction xs generalizing pre with
  | nil =>
    intro i x y hx hy
    cases i with
    | zero => cases hy
    | succ n => simp [prefixPoints] at hx
  | cons i xs ih =>
    intro j x y hx hy
    cases j with
    | zero =>
      have he : x=pack pre+1 := by simpa [prefixPoints] using hx.symm
      have hf : y=pack (pre++[i])+1 := by simpa [prefixPoints,prefixPointsFirst] using hy.symm
      subst x; subst y
      apply (hTruth _ _).mpr
      apply (augmentedHistoryPRExact p t _ _).mpr
      refine ⟨by omega,Or.inr ⟨by omega,?_⟩⟩
      have hpre : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (pre++[i]) := by
        apply History.legalPrefix (ys:=xs)
        simpa [List.append_assoc] using h
      simpa using (historyPRExact p t _ _).mp (historyPRAppend p t pre i hpre)
    | succ j =>
      have h' : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) ((pre++[i])++xs) := by
        simpa [List.append_assoc] using h
      exact ih (pre++[i]) h' j x y hx hy

open ParameterFreeReaders.Buchholz.ID in
theorem readerHistoryPointsValid (p : PR 3) (t : Term) (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x, truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (xs : List Nat)
    (h : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    HistoryValid truth r (readerHistoryPoints xs) := by
  intro j x y hx hy
  cases j with
  | zero =>
    have he : x=0 := by simpa [readerHistoryPoints] using hx.symm
    have hf : y=pack []+1 := by simpa [readerHistoryPoints,prefixPointsFirst] using hy.symm
    subst x; subst y
    exact (hTruth _ _).mpr ((augmentedHistoryPRExact p t _ _).mpr ⟨by omega,Or.inl rfl⟩)
  | succ j => exact prefixPointsValid p t truth r hTruth [] xs h j x y hx hy

open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.ID in
/-- The actual history-code bridge: a finite ordinary ID proof of
accessibility of the new greatest point suffices for coherent legal
conventional labels on every actual execution prefix of this reader. -/
def readerConventionalLabel (p : PR 3) (t : Term) (B : Bank) (hB : B.scoped)
    (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x, truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0]) (xs : List Nat)
    (h : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  historyLabel B hB truth r 0 hOp d (readerHistoryPoints xs) (by simp [readerHistoryPoints])
    (readerHistoryPointsValid p t truth r hTruth xs h)

open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.ID in
theorem historyLabelPathEq (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0]) (xs ys : List Nat) (he : xs=ys)
    (hx : 0∈xs) (hy : 0∈ys) (hp : HistoryValid truth r xs) (hq : HistoryValid truth r ys) :
    historyLabel B hB truth r 0 hOp d xs hx hp=historyLabel B hB truth r 0 hOp d ys hy hq := by
  subst ys
  rfl

open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.ID in
theorem readerConventionalLabelStrict (p : PR 3) (t : Term) (B : Bank) (hB : B.scoped)
    (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x, truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0]) (xs : List Nat) (n : Nat)
    (h : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (h' : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    LT (readerConventionalLabel p t B hB truth r hTruth hOp d (xs++[n]) h')
      (readerConventionalLabel p t B hB truth r hTruth hOp d xs h) := by
  unfold readerConventionalLabel
  have hp := readerHistoryPointsValid p t truth r hTruth xs h
  have hp' : HistoryValid truth r (readerHistoryPoints xs++[pack (xs++[n])+1]) := by
    rw [←readerHistoryPointsAppend xs n]
    exact readerHistoryPointsValid p t truth r hTruth (xs++[n]) h'
  rw [historyLabelPathEq B hB truth r hOp d _ _ (readerHistoryPointsAppend xs n)
    (by simp [readerHistoryPoints]) (List.mem_append.mpr (Or.inl (by simp [readerHistoryPoints]))) _ hp']
  exact historyLabelStrict B hB truth r 0 hOp d _ _ (by simp [readerHistoryPoints]) hp hp'

open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.ID in
theorem readerConventionalLabelLegal (p : PR 3) (t : Term) (B : Bank) (hB : B.scoped)
    (truth : Nat → List Nat → Bool) (r : Nat)
    (hTruth : ∀ y x, truth r [y,x]=true ↔ test (augmentedHistoryPR p t) y x=1)
    (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom 0]) (xs : List Nat)
    (h : ParameterFreeReaders.History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a := readerConventionalLabel p t B hB truth r hTruth hOp d xs h
    Legal a ∧ LT a (D 1 .zero) ∧ LT a (D 0 (Buchholz.B B.operators.length (3+d.compileClosed.degree))) := by
  exact historyLabelLegal B hB truth r 0 hOp d (readerHistoryPoints xs)
    (by simp [readerHistoryPoints]) (readerHistoryPointsValid p t truth r hTruth xs h)

#print axioms augmentedHistoryPRExact
#print axioms readerHistoryPointsValid
#print axioms readerConventionalLabelStrict
#print axioms readerConventionalLabelLegal

end ParameterFreeReaders.Numeric
