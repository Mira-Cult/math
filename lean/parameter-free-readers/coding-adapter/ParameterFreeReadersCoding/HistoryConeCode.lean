import ParameterFreeReadersCoding.ReaderConventionalLabels
import ParameterFreeReadersCoding.PackedWordAlgebra
import ParameterFreeReadersCoding.PRGraphEquations

namespace ParameterFreeReaders.Numeric.HistoryCone
open Aperture.Bridge Aperture.KB Aperture.Code
open PackedWords

/-- Augmented history codes are positive, with root code 1. A zero
legal scan result is invalid; actual endpoint is coded +1. -/
def validPR (p : PR 3) (t : Term) : PR 1 :=
  chooseZero (.proj 0) .zero
    (chooseZero (one (legalPR p t) (one pred (.proj 0))) .zero (inc .zero))

def reachPR (p : PR 3) (t : Term) : PR 2 :=
  chooseZero (.proj 0) .zero
    (eqIf (one (legalPR p t) (one pred (.proj 0))) (inc (.proj 1)) (inc .zero) .zero)

def endpointPR (p : PR 3) (t : Term) : PR 1 :=
  one pred (one (legalPR p t) (one pred (.proj 0)))

def childPR : PR 2 :=
  inc (two appendPR (one pred (.proj 0)) (inc (pair (.proj 1) .zero)))

def prefixPR : PR 2 :=
  let h : PR 2 := one pred (.proj 0)
  let z : PR 2 := one pred (.proj 1)
  eqIf (two appendPR h (two (iterate tails) (one lengthPR h) z)) z (inc .zero) .zero

def conePR (p : PR 3) (t : Term) : PR 2 :=
  chooseZero (one (validPR p t) (.proj 0)) .zero
    (chooseZero (one (validPR p t) (.proj 1)) .zero prefixPR)

def branchPR (p : PR 3) (t : Term) : PR 3 :=
  let h : PR 3 := .proj 0
  let z : PR 3 := .proj 1
  let i : PR 3 := .proj 2
  let child := two childPR h i
  two (conePR p t) child z

def word (n : Nat) : List Nat := unpack (n-1)
def valid (p : PR 3) (t : Term) (n : Nat) : Prop :=
  0<n ∧ decode (dispatch p) t (n-1) ≠ none

def reach (p : PR 3) (t : Term) (h c : Nat) : Prop :=
  0<h ∧ unary (legalPR p t) (h-1)=c+1

def cone (p : PR 3) (t : Term) (h z : Nat) : Prop :=
  valid p t h ∧ valid p t z ∧ ∃ w,word z=word h++w

def branch (p : PR 3) (t : Term) (h z i : Nat) : Prop :=
  cone p t (test childPR h i) z

theorem validExact (p : PR 3) (t : Term) (h : Nat) :
    unary (validPR p t) h=1 ↔ valid p t h := by
  unfold unary validPR valid
  simp only [runChoose,runOne,runPred,runInc]
  change (if h=0 then 0 else if unary (legalPR p t) (h-1)=0 then 0 else 1)=1 ↔ _
  by_cases hh : h=0
  · simp [hh]
  · simp [hh,legalPRDecides, Nat.pos_iff_ne_zero]

theorem reachExact (p : PR 3) (t : Term) (h c : Nat) :
    test (reachPR p t) h c=1 ↔ reach p t h c := by
  unfold test reachPR reach
  simp only [runChoose,runEq,runOne,runPred,runInc]
  change (if h=0 then 0 else if unary (legalPR p t) (h-1)=c+1 then 1 else 0)=1 ↔ _
  by_cases hh : h=0 <;> simp [hh,Nat.pos_iff_ne_zero]

theorem childExact (h i : Nat) : test childPR h i=pack (word h++[i])+1 := by
  unfold childPR test
  simp only [runInc,runTwo,runOne,runPred,runPair]
  change test appendPR (h-1) (pack [i])+1=_
  rw [←pack_unpack (h-1),appendExact]
  rfl

theorem childWord (h i : Nat) : word (test childPR h i)=word h++[i] := by
  rw [childExact,word,Nat.add_sub_cancel,unpack_pack]

theorem childPos (h i : Nat) : 0<test childPR h i := by rw [childExact]; omega

theorem prefixExact (h z : Nat) :
    test prefixPR h z=1 ↔ ∃ w,word z=word h++w := by
  unfold prefixPR test
  simp only [runEq,runOne,runTwo,runPred,runInc]
  change (if test appendPR (h-1) (test (iterate tails) (unary lengthPR (h-1)) (z-1))=z-1 then 1 else 0)=1 ↔ _
  rw [←pack_unpack (h-1),←pack_unpack (z-1),lengthExact,dropCode,appendExact]
  simp
  -- compare the packed prefixes using exact decoding
  constructor
  · intro he
    have hz := congrArg unpack he
    rw [unpack_pack,unpack_pack] at hz
    exact ⟨_,hz.symm⟩
  · rintro ⟨w,hw⟩
    change unpack (z-1)=unpack (h-1)++w at hw
    rw [hw,List.drop_append_length]

theorem coneExact (p : PR 3) (t : Term) (h z : Nat) :
    test (conePR p t) h z=1 ↔ cone p t h z := by
  unfold conePR test cone
  simp only [runChoose,runOne]
  change (if unary (validPR p t) h=0 then 0 else if unary (validPR p t) z=0 then 0 else test prefixPR h z)=1 ↔ _
  have hv (x : Nat) : unary (validPR p t) x=0 ↔ ¬valid p t x := by
    unfold validPR unary valid
    simp only [runChoose,runOne,runPred,runInc]
    change (if x=0 then 0 else if unary (legalPR p t) (x-1)=0 then 0 else 1)=0 ↔ _
    by_cases hh : x=0 <;> simp [hh,legalPRDecides,Nat.pos_iff_ne_zero]
  by_cases hh : unary (validPR p t) h=0
  · simp [hh,(hv h).mp hh]
  · have hvh : valid p t h := by simpa [hv] using hh
    by_cases hz : unary (validPR p t) z=0
    · simp [hh,hz,(hv z).mp hz]
    · have hvz : valid p t z := by simpa [hv] using hz
      simp [hh,hz,hvh,hvz,prefixExact]

theorem branchExact (p : PR 3) (t : Term) (h z i : Nat) :
    (branchPR p t).eval (cons h (cons z (cons i Fin.elim0)))=1 ↔ branch p t h z i := by
  unfold branchPR branch
  rw [runTwo,runTwo]
  exact coneExact p t _ _

theorem validIffLegal {p : PR 3} {t : Term} {h : Nat} :
    valid p t h ↔ 0<h ∧ History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (word h) := by
  unfold valid Numeric.decode word
  constructor
  · rintro ⟨hp,hv⟩
    refine ⟨hp,?_⟩
    unfold decodeLegal at hv
    by_cases he : ParameterFreeReaders.valid (dispatch p) (.eval t [] .done) (unpack (h-1))=true
    · exact (valid_iff _ _ _).mp he
    · simp [he] at hv
  · rintro ⟨hp,hv⟩
    obtain ⟨a,he,_⟩ := decodeLegal_complete hv
    exact ⟨hp,by rw [he]; simp⟩

theorem reachIff {p : PR 3} {t : Term} {h c : Nat} :
    reach p t h c ↔ 0<h ∧ ∃ d,run (dispatch p) (.eval t [] .done) (word h)=some d ∧ configCode d=c := by
  unfold reach
  rw [legalPRExact]
  constructor
  · rintro ⟨hh,hr⟩
    cases he : run (dispatch p) (.eval t [] .done) (word h) with
    | none => simp [word] at he; simp [he,optionCode] at hr
    | some d =>
      change run (dispatch p) (.eval t [] .done) (unpack (h-1))=some d at he
      rw [he] at hr
      exact ⟨hh,d,rfl,by simpa [optionCode] using hr⟩
  · rintro ⟨hh,d,he,hc⟩
    change run (dispatch p) (.eval t [] .done) (unpack (h-1))=some d at he
    rw [he]
    exact ⟨hh,by simp [optionCode,hc]⟩

theorem reachValid {p : PR 3} {t : Term} {h c : Nat} (hr : reach p t h c) : valid p t h := by
  obtain ⟨hh,d,hd,_⟩ := reachIff.mp hr
  exact validIffLegal.mpr ⟨hh,(run_legal _ _ _).mp ⟨d,hd⟩⟩

theorem validEndpoint {p : PR 3} {t : Term} {h : Nat} (hv : valid p t h) :
    reach p t h (unary (endpointPR p t) h) := by
  obtain ⟨hh,hl⟩ := validIffLegal.mp hv
  obtain ⟨d,hd⟩ := (run_legal _ _ _).mpr hl
  apply reachIff.mpr
  refine ⟨hh,d,hd,?_⟩
  unfold unary endpointPR
  rw [runOne,runPred,runOne,runOne,runPred]
  change configCode d=unary (legalPR p t) (h-1)-1
  rw [legalPRExact,show run (dispatch p) (.eval t [] .done) (unpack (h-1))=some d from hd]
  simp [optionCode]

theorem wordInject {h z : Nat} (hh : 0<h) (hz : 0<z) (he : word h=word z) : h=z := by
  have e := congrArg pack he
  unfold word at e
  rw [pack_unpack,pack_unpack] at e
  omega

theorem runAppend (op : Op) (c : Config) (xs ys : List Nat) :
    run op c (xs++ys)=(run op c xs).bind (fun d=>run op d ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.cons_append,run,Option.bind_assoc]
    congr 1
    funext d
    exact ih d

theorem childReach {p : PR 3} {t : Term} {h c i : Nat}
    (hr : reach p t h c) (hv : valid p t (test childPR h i)) :
    test (runtimePR p) c i = unary (endpointPR p t) (test childPR h i)+1 := by
  obtain ⟨_,d,hd,hc⟩ := reachIff.mp hr
  obtain ⟨_,e,he,hec⟩ := reachIff.mp (validEndpoint hv)
  rw [childWord,runAppend,hd] at he
  simp only [Option.bind_some,run] at he
  cases hnext : next (dispatch p) d i <;> simp [hnext] at he
  rename_i f
  subst f
  rw [←hc,runtimeExact,hnext]
  simp [optionCode,hec]

theorem coneRefl {p : PR 3} {t : Term} {h : Nat} (hv : valid p t h) : cone p t h h :=
  ⟨hv,hv,[],by simp⟩

theorem coneTrans {p : PR 3} {t : Term} {h z x : Nat}
    (h₁ : cone p t h z) (h₂ : cone p t z x) : cone p t h x := by
  obtain ⟨hh,_,a,ha⟩ := h₁
  obtain ⟨_,hx,b,hb⟩ := h₂
  exact ⟨hh,hx,a++b,by rw [hb,ha,List.append_assoc]⟩

theorem firstLabelPRExact (h z : Nat) :
    (hd (two (iterate tails) (one lengthPR (one pred (.proj 0))) (one pred (.proj 1))) : PR 2).eval
      (cons h (cons z Fin.elim0))=(word z)[(word h).length]?.getD 0 := by
  rw [runHd,runTwo,runOne,runOne,runPred,runOne,runPred]
  change (Aperture.Batch.decode (test (iterate tails) (unary lengthPR (h-1)) (z-1)-1)).1=_
  rw [←pack_unpack (h-1),←pack_unpack (z-1),lengthExact,dropCode]
  have he (l : List Nat) : (Aperture.Batch.decode (pack l-1)).1=l.headD 0 := by
    cases l <;> simp [pack,Aperture.Batch.decode,Aperture.Batch.decoded]
  rw [he]
  simp only [word]
  have H (l : List Nat) : l.headD 0=l[0]?.getD 0 := by cases l <;> rfl
  rw [H,List.getElem?_drop,Nat.add_zero]

def firstLabelPR : PR 2 := hd (two (iterate tails) (one lengthPR (one pred (.proj 0))) (one pred (.proj 1)))

theorem coneSplit {p : PR 3} {t : Term} {h z : Nat}
    (hcone : cone p t h z) (hne : z≠h) :
    branch p t h z (test firstLabelPR h z) := by
  obtain ⟨hh,hz,w,hw⟩ := hcone
  cases w with
  | nil =>
    apply False.elim
    apply hne
    exact wordInject hz.1 hh.1 (by simpa using hw)
  | cons i w =>
    have he : test firstLabelPR h z=i := by
      change firstLabelPR.eval (cons h (cons z Fin.elim0))=i
      rw [firstLabelPR,firstLabelPRExact,hw,List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [he]
    unfold branch
    refine ⟨?_,hz,w,?_⟩
    · apply validIffLegal.mpr
      refine ⟨childPos _ _,?_⟩
      rw [childWord]
      apply History.legalPrefix (ys:=w)
      have hl := (validIffLegal.mp hz).2
      rw [hw] at hl
      simpa [List.append_assoc] using hl
    · rw [childWord,hw,List.append_assoc]
      rfl

theorem branchWithin {p : PR 3} {t : Term} {h z i : Nat} (hh : valid p t h)
    (hb : branch p t h z i) : cone p t h z := by
  obtain ⟨_,hz,w,hw⟩ := hb
  exact ⟨hh,hz,i::w,by rw [hw,childWord,List.append_assoc]; rfl⟩

theorem rootCone {p : PR 3} {t : Term} {z : Nat} (hz : valid p t z) : cone p t 1 z := by
  refine ⟨validIffLegal.mpr ⟨by decide,by simp [word,unpack,History.Legal]⟩,hz,word z,?_⟩
  simp [word,unpack]

theorem rootReach (p : PR 3) (t : Term) : reach p t 1 (configCode (.eval t [] .done)) :=
  reachIff.mpr ⟨by decide,_,by simp [word,unpack,run],rfl⟩

def lower (p : PR 3) (t : Term) (z h : Nat) : Prop :=
  test (augmentedHistoryPR p t) z h=1

def outside (p : PR 3) (t : Term) (h z : Nat) : Prop :=
  lower p t z h ∧ ¬cone p t h z

def outsidePR (p : PR 3) (t : Term) : PR 2 :=
  chooseZero (two (augmentedHistoryPR p t) (.proj 1) (.proj 0)) .zero
    (chooseZero (conePR p t) (inc .zero) .zero)

theorem coneZeroOrOne (p : PR 3) (t : Term) (h z : Nat) :
    test (conePR p t) h z=0 ∨ test (conePR p t) h z=1 := by
  unfold conePR test
  simp only [runChoose,runOne]
  split <;> try (left; rfl)
  split <;> try (left; rfl)
  unfold prefixPR
  rw [runEq]
  split <;> simp [runInc,PR.eval]

theorem lowerZeroOrOne (p : PR 3) (t : Term) (h z : Nat) :
    test (augmentedHistoryPR p t) z h=0 ∨ test (augmentedHistoryPR p t) z h=1 := by
  unfold augmentedHistoryPR test
  simp only [runChoose,runInc]
  split <;> try (left; rfl)
  split <;> try (right; rfl)
  rw [runTwo,runOne,runOne,runPred,runPred]
  change test (historyPR p t) (z-1) (h-1)=0 ∨ test (historyPR p t) (z-1) (h-1)=1
  unfold historyPR paddedComparePR test
  simp only [runChoose,runOne,runInc]
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try simp [PR.eval]
  · rw [runLt]
    split <;> simp [runInc,PR.eval]
  · rw [runTwo]
    unfold test wordComparePR
    rw [runEq]
    split <;> simp [runInc,PR.eval]

theorem outsideExact (p : PR 3) (t : Term) (h z : Nat) :
    test (outsidePR p t) h z=1 ↔ outside p t h z := by
  unfold outsidePR test outside lower
  rw [runChoose,runTwo,runChoose,runInc]
  change (if test (augmentedHistoryPR p t) z h=0 then 0 else if test (conePR p t) h z=0 then 1 else 0)=1 ↔ _
  rcases lowerZeroOrOne p t h z with H|H <;> rcases coneZeroOrOne p t h z with C|C <;> simp [H,C,←coneExact]

theorem kbPrefix (pre xs ys : List Nat) (h : KB xs ys) : KB (pre++xs) (pre++ys) := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact .same ih

theorem coneLower {p : PR 3} {t : Term} {h z : Nat}
    (hc : cone p t h z) (hne : z≠h) : lower p t z h := by
  obtain ⟨hh,hz,w,hw⟩ := hc
  have hkb : KB (word z) (word h) := by
    cases w with
    | nil =>
      exact False.elim (hne (wordInject hz.1 hh.1 (by simpa using hw)))
    | cons i w =>
      rw [hw]
      have d := kbPrefix (word h) (i::w) [] KB.extendRoot
      simpa using d
  apply (augmentedHistoryPRExact p t z h).mpr
  refine ⟨hz.1,Or.inr ⟨hh.1,?_⟩⟩
  apply (compare_iff _ _ _ _).mpr
  cases hd : decode (dispatch p) t (z-1) with
  | none => exact False.elim (hz.2 hd)
  | some v =>
    cases he : decode (dispatch p) t (h-1) with
    | none => exact False.elim (hh.2 he)
    | some u =>
      refine .valid hd he ?_
      have hv := decodeLegal_some hd
      have hu := decodeLegal_some he
      rw [hv,hu]
      exact hkb

theorem lowerValidIff {p : PR 3} {t : Term} {h z : Nat}
    (hh : valid p t h) (hz : valid p t z) :
    lower p t z h ↔ KB (word z) (word h) := by
  rw [lower,augmentedHistoryPRExact]
  simp only [hz.1,hh.1,true_and,show h≠0 from Nat.ne_of_gt hh.1,false_or]
  rw [compare_iff]
  cases hd : decode (dispatch p) t (z-1) with
  | none => exact False.elim (hz.2 hd)
  | some v =>
    cases he : decode (dispatch p) t (h-1) with
    | none => exact False.elim (hh.2 he)
    | some u =>
      have hv := decodeLegal_some hd
      have hu := decodeLegal_some he
      constructor
      · intro hrel
        cases hrel with
        | invalid hx _ _ => exact False.elim (hz.2 hx)
        | before hx _ => exact False.elim (hz.2 hx)
        | valid hh' hz' hkb =>
          rw [hd] at hh'
          rw [he] at hz'
          cases hh'; cases hz'
          rwa [hv,hu] at hkb
      · intro hkb
        exact .valid hd he (by rw [hv,hu]; exact hkb)

theorem lowerTrans {p : PR 3} {t : Term} {a b c : Nat}
    (hab : lower p t a b) (hbc : lower p t b c) : lower p t a c := by
  obtain ⟨ha,ha'⟩ := (augmentedHistoryPRExact p t a b).mp hab
  obtain ⟨hb,hb'⟩ := (augmentedHistoryPRExact p t b c).mp hbc
  apply (augmentedHistoryPRExact p t a c).mpr
  refine ⟨ha,?_⟩
  rcases hb' with rfl|⟨hc,hbc'⟩
  · exact Or.inl rfl
  · rcases ha' with he|⟨_,hab'⟩
    · omega
    · exact Or.inr ⟨hc,compare_trans _ _ hab' hbc'⟩

theorem branchBelowEarlier {p : PR 3} {t : Term} {h z x i j : Nat}
    (hi : branch p t h z i) (hj : branch p t h x j) (hij : i<j) :
    lower p t z x := by
  obtain ⟨_,hz,v,hv⟩ := hi
  obtain ⟨_,hx,w,hw⟩ := hj
  apply (lowerValidIff hx hz).mpr
  rw [childWord] at hv hw
  rw [hv,hw,List.append_assoc,List.append_assoc]
  exact kbPrefix _ _ _ (.smaller hij)

theorem branchLabelLess {p : PR 3} {t : Term} {h z i j : Nat}
    (hi : branch p t h z i) (hj : valid p t (test childPR h j))
    (hlo : lower p t z (test childPR h j))
    (hout : ¬cone p t (test childPR h j) z) : i<j := by
  by_cases he : i=j
  · subst j
    exact False.elim (hout hi)
  · by_cases hlt : j<i
    · have h₂ := branchBelowEarlier (h:=h) (z:=test childPR h j) (x:=z)
        (i:=j) (j:=i) (coneRefl hj) hi hlt
      have hz := hi.2.1
      have hb := (lowerValidIff hj hz).mp hlo
      have hc := (lowerValidIff hz hj).mp h₂
      exact False.elim (KB.irrefl _ (KB.trans hb hc))
    · omega

theorem lowerIrrefl (p : PR 3) (t : Term) (z : Nat) : ¬lower p t z z := by
  intro h
  obtain ⟨hz,hc⟩ := (augmentedHistoryPRExact p t z z).mp h
  rcases hc with he|⟨_,hc⟩
  · omega
  · exact compare_irrefl _ _ _ hc

theorem childOutsideSplit {p : PR 3} {t : Term} {h z i : Nat}
    (hh : valid p t h) (hc : valid p t (test childPR h i))
    (hout : outside p t (test childPR h i) z) :
    outside p t h z ∨
      (branch p t h z (test firstLabelPR h z) ∧ test firstLabelPR h z<i) := by
  have hcne : test childPR h i≠h := by
    intro he
    have e := congrArg word he
    rw [childWord] at e
    have e' := congrArg List.length e
    simp at e'
  have hcone : cone p t h (test childPR h i) :=
    ⟨hh,hc,[i],childWord _ _⟩
  have hlower := lowerTrans hout.1 (coneLower hcone hcne)
  by_cases hz : cone p t h z
  · have hne : z≠h := by intro e; subst z; exact lowerIrrefl p t h hlower
    have hb := coneSplit hz hne
    exact Or.inr ⟨hb,branchLabelLess hb hc hout.1 hout.2⟩
  · exact Or.inl ⟨hlower,hz⟩

theorem invalidPredecessor {p : PR 3} {t : ParameterFreeReaders.Term} {z y : Nat}
    (hz : 0<z) (hv : ¬valid p t z) (hl : lower p t y z) :
    0<y ∧ ¬valid p t y ∧ y<z := by
  obtain ⟨hy,h⟩ := (augmentedHistoryPRExact p t y z).mp hl
  rcases h with he|⟨_,h⟩
  · omega
  · have hnone : decode (dispatch p) t (z-1)=none := by
      cases he : decode (dispatch p) t (z-1)
      · rfl
      · exact False.elim (hv ⟨hz,by rw [he]; simp⟩)
    have hr := (compare_iff _ _ _ _).mp h
    cases hr with
    | invalid hy' _ hlt =>
      refine ⟨hy,fun h=>h.2 hy',?_⟩
      omega
    | before _ he => rw [hnone] at he; contradiction
    | valid _ he _ => rw [hnone] at he; contradiction

theorem outsideRootInvalid {p : PR 3} {t : ParameterFreeReaders.Term} {y : Nat}
    (ho : outside p t 1 y) : 0<y ∧ ¬valid p t y := by
  have hy := ((augmentedHistoryPRExact p t y 1).mp ho.1).1
  exact ⟨hy,fun hv=>ho.2 (rootCone hv)⟩

theorem rootValid (p : PR 3) (t : ParameterFreeReaders.Term) : valid p t 1 :=
  reachValid (rootReach p t)

#print axioms invalidPredecessor
#print axioms outsideRootInvalid

#print axioms childOutsideSplit
#print axioms coneSplit
#print axioms childReach
#print axioms coneLower

#print axioms validExact
#print axioms reachExact
#print axioms childExact
#print axioms coneExact
#print axioms branchExact

end ParameterFreeReaders.Numeric.HistoryCone
