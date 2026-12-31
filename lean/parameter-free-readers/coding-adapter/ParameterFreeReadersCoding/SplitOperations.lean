import ParameterFreeReadersCoding.PrefixOperations

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def prefixPR : PR 2 :=
  let u : PR 2 := .proj 0
  let z : PR 2 := .proj 1
  eqIf (two termAppendPR u (two termDropPR (one termLengthPR u) z))
    z (inc .zero) .zero

theorem prefixPRExact (u z : Term) :
    test prefixPR (code u) (code z)=1 ↔
      z=wordTerm (letters u++(letters z).drop (letters u).length) := by
  unfold prefixPR test
  simp only [runEq,runTwo,runInc,runOne]
  change (if test termAppendPR (code u) (test termDropPR (unary termLengthPR (code u)) (code z))=code z
    then 1 else 0)=1 ↔ _
  rw [termLengthExact,termDropExact,termAppendExact,lettersWordTerm]
  simp only [ite_eq_left_iff]
  constructor
  · intro h
    have hc : code (wordTerm (letters u++List.drop (letters u).length (letters z)))=code z := by
      by_cases h' : code (wordTerm (letters u++List.drop (letters u).length (letters z)))=code z
      · exact h'
      · simp [h'] at h
    exact (code_injective hc).symm
  · intro h
    have hc := congrArg code h
    simp [hc]

theorem prefixOfAppend (u : Term) (v : List Principal) :
    test prefixPR (code u) (code (wordTerm (letters u++v)))=1 := by
  apply (prefixPRExact _ _).mpr
  rw [lettersWordTerm,List.drop_append_length]

theorem suffixBoundOfExtLE (u z : Term) (a : Principal)
    (h : eval3 extLEPR (principalCode a) (code u) (code z)=1) :
    let w := (letters z).drop (letters u).length
    z=wordTerm (letters u++w) ∧
      (w=[] ∨ ∃ b t, w=b::t ∧ (b=a ∨ PBefore b a)) := by
  let w := (letters z).drop (letters u).length
  unfold extLEPR eval3 at h
  simp only [runEq,runTwo,runOne,runChoose,runInc] at h
  change (if test termAppendPR (code u)
      (test termDropPR (unary termLengthPR (code u)) (code z))=code z then
    if test termDropPR (unary termLengthPR (code u)) (code z)=0 then 1
    else if unary principalHeadPR (test termDropPR (unary termLengthPR (code u)) (code z))
      =principalCode a then 1 else test principalComparePR
      (unary principalHeadPR (test termDropPR (unary termLengthPR (code u)) (code z))) (principalCode a)
    else 0)=1 at h
  rw [termLengthExact,termDropExact,termAppendExact,lettersWordTerm] at h
  change (if code (wordTerm (letters u++w))=code z then
    if code (wordTerm w)=0 then 1
    else if unary principalHeadPR (code (wordTerm w))=principalCode a then 1
    else test principalComparePR (unary principalHeadPR (code (wordTerm w))) (principalCode a)
    else 0)=1 at h
  by_cases he : code (wordTerm (letters u++w))=code z
  · rw [ite_eq_left he] at h
    have hz := (code_injective he).symm
    change z=wordTerm (letters u++w) ∧ _
    refine ⟨hz,?_⟩
    cases hw : w with
    | nil => exact Or.inl hw
    | cons b t =>
      rw [hw] at h
      have hc : code (wordTerm (b::t))≠0 := by
        obtain ⟨i,x⟩ := b; simp [wordTerm,code]
      rw [ite_eq_right hc,principalHeadExact] at h
      refine Or.inr ⟨b,t,hw,?_⟩
      by_cases hb : principalCode b=principalCode a
      · exact Or.inl (by rw [← decodePrincipalCode b,← decodePrincipalCode a,hb])
      · rw [ite_eq_right hb] at h
        exact Or.inr ((principalCompareExact _ _).mp h)
  · rw [ite_eq_right he] at h
    contradiction

theorem codedEqPredicate (a : Principal) :
    (fun b => principalCode b == principalCode a)=(fun b => decide (b=a)) := by
  funext b
  by_cases h : b=a
  · simp [h]
  · have hc : principalCode b≠principalCode a := by
      intro e
      exact h (by rw [← decodePrincipalCode b,← decodePrincipalCode a,e])
    have hh : (principalCode b == principalCode a)=false := by
      cases hbeq : (principalCode b == principalCode a)
      · rfl
      · exact False.elim (hc (Nat.eq_of_beq_eq_true hbeq))
    rw [hh]
    simp [h]

theorem takeLeadingRepeat (a : Principal) (w : List Principal) :
    w.takeWhile (fun b => decide (b=a))=List.replicate (w.takeWhile (fun b => decide (b=a))).length a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : b=a
    · subst b
      rw [List.takeWhile_cons_of_pos (by simp)]
      simp only [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons a) ih
    · rw [List.takeWhile_cons_of_neg (by simp [h])]; rfl

theorem termSplitDecoded (a : Principal) (w : List Principal) :
    test termSplitPR (principalCode a) (code (wordTerm w)) =
      encode (w.takeWhile (fun b => decide (b=a))).length (code (wordTerm (w.dropWhile (fun b => decide (b=a))))) := by
  rw [termSplitExact,lettersCode,lettersWordTerm,List.takeWhile_map,List.dropWhile_map,List.length_map,wordTermExact]
  have h : ((· == principalCode a) ∘ principalCode)=(fun b => decide (b=a)) := codedEqPredicate a
  rw [h]

def splitSuffixPR : PR 3 :=
  two termSplitPR (.proj 1) (two termDropPR (one termLengthPR (.proj 0)) (.proj 2))

def splitCountPR : PR 3 := one first (Buchholz.three splitSuffixPR (.proj 0) (.proj 1) (.proj 2))
def splitRestPR : PR 3 := one second (Buchholz.three splitSuffixPR (.proj 0) (.proj 1) (.proj 2))

def splitPrefixPR : PR 3 := Buchholz.three repeatPrefixPR (.proj 0) (.proj 1)
  (Buchholz.three splitCountPR (.proj 0) (.proj 1) (.proj 2))
def splitHeadPR : PR 3 := one principalHeadPR (Buchholz.three splitRestPR (.proj 0) (.proj 1) (.proj 2))
def splitTailPR : PR 3 := two termDropPR (inc .zero) (Buchholz.three splitRestPR (.proj 0) (.proj 1) (.proj 2))

theorem splitSuffixExact (u z : Term) (a : Principal) :
    eval3 splitSuffixPR (code u) (principalCode a) (code z)=
      let w := (letters z).drop (letters u).length
      encode (w.takeWhile (fun b => decide (b=a))).length (code (wordTerm (w.dropWhile (fun b => decide (b=a))))) := by
  unfold splitSuffixPR eval3
  simp only [runTwo,runOne]
  change test termSplitPR (principalCode a)
    (test termDropPR (unary termLengthPR (code u)) (code z))=_
  rw [termLengthExact,termDropExact,termSplitDecoded]

theorem splitCountExact (u z : Term) (a : Principal) :
    eval3 splitCountPR (code u) (principalCode a) (code z)=
      (((letters z).drop (letters u).length).takeWhile (fun b => decide (b=a))).length := by
  unfold splitCountPR eval3
  simp only [runOne,runFirst,runThree]
  change (Aperture.Batch.decode (eval3 splitSuffixPR (code u) (principalCode a) (code z))).1=_
  rw [splitSuffixExact,decoded]

theorem splitRestExact (u z : Term) (a : Principal) :
    eval3 splitRestPR (code u) (principalCode a) (code z)=
      code (wordTerm (((letters z).drop (letters u).length).dropWhile (fun b => decide (b=a)))) := by
  unfold splitRestPR eval3
  simp only [runOne,runSecond,runThree]
  change (Aperture.Batch.decode (eval3 splitSuffixPR (code u) (principalCode a) (code z))).2=_
  rw [splitSuffixExact,decoded]

theorem splitPrefixExact (u z : Term) (a : Principal) :
    eval3 splitPrefixPR (code u) (principalCode a) (code z)=
      code (wordTerm (letters u++List.replicate
        (((letters z).drop (letters u).length).takeWhile (fun b => decide (b=a))).length a)) := by
  unfold splitPrefixPR eval3
  simp only [runThree]
  change eval3 repeatPrefixPR (code u) (principalCode a)
    (eval3 splitCountPR (code u) (principalCode a) (code z))=_
  rw [splitCountExact,repeatPrefixExact]

theorem splitHeadExact {u z : Term} {a b : Principal} {w : List Principal}
    (h : ((letters z).drop (letters u).length).dropWhile (fun b => decide (b=a))=b::w) :
    eval3 splitHeadPR (code u) (principalCode a) (code z)=principalCode b := by
  unfold splitHeadPR eval3
  simp only [runOne,runThree]
  change unary principalHeadPR (eval3 splitRestPR (code u) (principalCode a) (code z))=_
  rw [splitRestExact,h,principalHeadExact]

theorem splitTailExact {u z : Term} {a b : Principal} {w : List Principal}
    (h : ((letters z).drop (letters u).length).dropWhile (fun b => decide (b=a))=b::w) :
    eval3 splitTailPR (code u) (principalCode a) (code z)=code (wordTerm w) := by
  unfold splitTailPR eval3
  simp only [runTwo,runThree,runInc]
  change test termDropPR 1 (eval3 splitRestPR (code u) (principalCode a) (code z))=_
  rw [splitRestExact,h,termDropExact,lettersWordTerm]
  rfl

#print axioms prefixPRExact
#print axioms suffixBoundOfExtLE
#print axioms splitPrefixExact

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

/-- The bounded-suffix dichotomy required for the final use of
BoundClosure. Every numerical witness is computed by the literal
split algorithms. The only nontrivial inequality comes from the
legal nonincreasing word and the first-letter bound. -/
theorem splitBoundWitness (u z : Term) (a : Principal)
    (hlegal : Legal z) (hbound : eval3 extLEPR (principalCode a) (code u) (code z)=1) :
    let n := eval3 splitCountPR (code u) (principalCode a) (code z)
    let v := eval3 splitPrefixPR (code u) (principalCode a) (code z)
    let b := eval3 splitHeadPR (code u) (principalCode a) (code z)
    let t := eval3 splitTailPR (code u) (principalCode a) (code z)
    eval3 repeatPrefixPR (code u) (principalCode a) n=v ∧
      test prefixPR v (code z)=1 ∧
      (code z=v ∨
        test principalComparePR b (principalCode a)=1 ∧ eval3 prefixExtensionPR v b t=code z) := by
  let w := (letters z).drop (letters u).length
  let n := (w.takeWhile (fun b => decide (b=a))).length
  let r := w.dropWhile (fun b => decide (b=a))
  let v := wordTerm (letters u++List.replicate n a)
  obtain ⟨hz,hhead⟩ := suffixBoundOfExtLE u z a hbound
  change z=wordTerm (letters u++w) at hz
  change w=[] ∨ ∃ b t, w=b::t ∧ (b=a ∨ PBefore b a) at hhead
  have hw : w=List.replicate n a++r := by
    unfold n r
    rw [← takeLeadingRepeat]
    exact (List.takeWhile_append_dropWhile (p:=fun b => decide (b=a))).symm
  have hz' : z=wordTerm (letters v++r) := by
    unfold v
    rw [lettersWordTerm,List.append_assoc,← hw]
    exact hz
  have hncode : eval3 splitCountPR (code u) (principalCode a) (code z)=n :=
    splitCountExact u z a
  have hvcode : eval3 splitPrefixPR (code u) (principalCode a) (code z)=code v :=
    splitPrefixExact u z a
  dsimp only
  rw [hncode,hvcode]
  refine ⟨repeatPrefixExact u a n,?_,?_⟩
  · rw [hz']; exact prefixOfAppend v r
  · cases hr : r with
    | nil =>
      left
      rw [hz',hr,List.append_nil,wordTermLetters]
    | cons b t =>
      right
      have hbne : b≠a := by
        have h := List.head?_dropWhile_not (fun b : Principal => decide (b=a)) w
        rw [show w.dropWhile (fun b : Principal => decide (b=a))=r from rfl,hr] at h
        simp at h
        exact h
      have hs : DecreasingWords.Sorted PBefore w := by
        have hzletters := congrArg letters hz
        rw [lettersWordTerm] at hzletters
        have hsorted := legalSorted hlegal
        rw [hzletters] at hsorted
        exact DecreasingWords.sortedSuffix _ hsorted
      have hb : PBefore b a := by
        by_cases hzero : n=0
        · have hwb : w=b::t := by rw [hw,hzero,hr]; rfl
          rcases hhead with hnil|⟨c,s,he,hca⟩
          · rw [hwb] at hnil; contradiction
          · rw [hwb] at he
            cases he
            exact hca.resolve_left hbne
        · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hzero
          rw [hw,hj,List.replicate_succ,hr] at hs
          exact (hs.1 b (List.mem_append_right _ (by simp))).resolve_left hbne
      have hbcode : eval3 splitHeadPR (code u) (principalCode a) (code z)=principalCode b :=
        splitHeadExact hr
      have htcode : eval3 splitTailPR (code u) (principalCode a) (code z)=code (wordTerm t) :=
        splitTailExact hr
      rw [hbcode,htcode]
      refine ⟨(principalCompareExact _ _).mpr hb,?_⟩
      rw [prefixExtensionExact]
      change code (wordTerm (letters v++b::letters (wordTerm t)))=code z
      rw [lettersWordTerm t,← hr,← hz']

#print axioms splitBoundWitness

end ParameterFreeReaders.Buchholz
