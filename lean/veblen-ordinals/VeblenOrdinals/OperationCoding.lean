import VeblenOrdinals.RawCoding
import VeblenOrdinals.Fundamental

/-! Literal primitive-recursive computation of Veblen successor, limit
recognition, and the canonical Γ₀ stage tower. -/
namespace VeblenNotation.Coding
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open FiniteTrace.PRCourse

def succStep : PR 2 :=
  chooseZero (.proj 0) (constant 1)
    (inc (pair currentIndex (pair currentArg (prev currentTail))))

def succCode : PR 1 := course succStep

theorem succ_zero : unary succCode 0=1 := by
  rw [succCode,courseCorrect]
  rfl

theorem succ_add (a b t : Nat) :
    unary succCode (encode a (encode b t)+1)=encode a (encode b (unary succCode t))+1 := by
  rw [succCode,courseCorrect]
  let q := encode a (encode b t)+1
  let tab := pack (values succStep q)
  change test succStep q tab=encode a (encode b (unary (course succStep) t))+1
  unfold test succStep
  simp only [runChoose,runInc,runPair,PR.eval,cons,Fin.cases_zero]
  have hidx : currentIndex.eval (cons q (cons tab Fin.elim0))=a := currentIndex_at _ _ _ _
  have harg : currentArg.eval (cons q (cons tab Fin.elim0))=b := currentArg_at _ _ _ _
  have ht : test currentTail q tab<q := by rw [currentTail_at]; exact tail_smaller _ _ _
  have hprev := prevCorrect succStep currentTail q ht
  rw [currentTail_at] at hprev
  change (if q=0 then 1 else encode (test currentIndex q tab)
    (encode (test currentArg q tab) (test (prev currentTail) q tab)) +1)=_
  rw [show test (prev currentTail) q tab=unary (course succStep) t from hprev]
  simp [q,currentIndex_at,currentArg_at]
  rfl

theorem succ_exact (t : Raw) : unary succCode (code t)=code t.succ := by
  induction t with
  | zero => exact succ_zero
  | add a b t ia ib it => rw [code_add,succ_add,it,Raw.succ,code_add]

def limitStep : PR 2 :=
  chooseZero (.proj 0) .zero
    (chooseZero currentTail
      (chooseZero currentIndex (chooseZero currentArg .zero (constant 1)) (constant 1))
      (prev currentTail))

def limitCode : PR 1 := course limitStep

theorem limit_zero : unary limitCode 0=0 := by
  rw [limitCode,courseCorrect]
  rfl

theorem limit_add (a b t : Nat) :
    unary limitCode (encode a (encode b t)+1)=
      if t=0 then if a=0 ∧ b=0 then 0 else 1 else unary limitCode t := by
  rw [limitCode,courseCorrect]
  let q := encode a (encode b t)+1
  let tab := pack (values limitStep q)
  change test limitStep q tab=_
  unfold test limitStep
  simp only [runChoose,runConstant,PR.eval,cons,Fin.cases_zero]
  have ht : test currentTail q tab<q := by rw [currentTail_at]; exact tail_smaller _ _ _
  have hprev := prevCorrect limitStep currentTail q ht
  rw [currentTail_at] at hprev
  change (if q=0 then 0 else if test currentTail q tab=0 then
    (if test currentIndex q tab=0 then (if test currentArg q tab=0 then 0 else 1) else 1)
    else test (prev currentTail) q tab)=_
  rw [show test (prev currentTail) q tab=unary (course limitStep) t from hprev]
  simp only [q,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,currentTail_at,currentIndex_at,currentArg_at]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb] <;> rfl

theorem code_zero_iff (t : Raw) : code t=0 ↔ t=.zero := by
  cases t <;> simp [code_add]

theorem limit_exact (t : Raw) : unary limitCode (code t)=if t.limitCheck then 1 else 0 := by
  induction t with
  | zero => exact limit_zero
  | add a b t ia ib it =>
    rw [code_add,limit_add,it]
    cases t with
    | zero =>
      simp only [code_zero,ite_true,code_zero_iff,Raw.limitCheck]
      by_cases ha : a=.zero <;> by_cases hb : b=.zero <;> simp [ha,hb]
    | add c d u =>
      simp [code_zero_iff,Raw.limitCheck]
      rfl

def stageCode : PR 1 := .recN .zero (inc (pair (.proj 0) .zero))

theorem stage_exact (n : Nat) : unary stageCode n=code (gammaStage n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inc (pair (.proj 0) .zero) : PR 2).eval
      (cons (unary stageCode n) (cons n Fin.elim0)) = _
    rw [runInc,runPair]
    change encode (unary stageCode n) 0+1=_
    rw [ih,gammaStage,Raw.applyVeblen]
    simp only [Raw.compare,beq_iff_eq]
    rw [ite_eq_right (by decide : Ordering.lt ≠ .eq), code_add]
    rfl



/-- Normal-form Veblen application: redundant fixed-point names are erased. -/
def veblenCode : PR 2 :=
  let principal := inc (pair (.proj 0) (pair (.proj 1) .zero))
  chooseZero (two compareCode (.proj 1) principal) (.proj 1) principal

theorem veblen_exact (a b : Raw) :
    test veblenCode (code a) (code b)=code (a.applyVeblen b) := by
  unfold test veblenCode
  rw [runChoose,runTwo,runInc,runPair,runPair]
  change (if test compareCode (code b) (encode (code a) (encode (code b) 0)+1)=0
      then code b else encode (code a) (encode (code b) 0)+1)=_
  rw [show encode (code a) (encode (code b) 0)+1=code (.add a b .zero) from by rw [code_add,code_zero],
    compare_exact,Raw.applyVeblen]
  cases h : b.compare (.add a b .zero) <;> rfl

def plusLeft : PR 2 := leftArg
def plusRight : PR 2 := rightArg
def plusTail : PR 2 := pair (tailCode plusLeft) plusRight

def plusStep : PR 2 :=
  chooseZero plusLeft plusRight
    (chooseZero plusRight plusLeft
      (eqIf (two compareCode (headCode plusLeft) (headCode plusRight))
        (constant 1)
        plusRight
        (inc (pair (indexCode plusLeft) (pair (argCode plusLeft) (prev plusTail))))))

def plusCode : PR 2 := one (course plusStep) (pair (.proj 0) (.proj 1))

theorem plus_at (a b : Nat) : test plusCode a b=unary (course plusStep) (encode a b) := by
  unfold test plusCode
  rw [runOne,runPair]
  rfl

theorem plus_zero_left (b : Nat) : test plusCode 0 b=b := by
  rw [plus_at,courseCorrect]
  unfold test plusStep plusLeft plusRight leftArg rightArg
  simp only [runChoose,runOne,runFirst,runSecond,PR.eval,cons,Fin.cases_zero,decoded]
  rfl

theorem plus_zero_right (a : Nat) : test plusCode a 0=a := by
  rw [plus_at,courseCorrect]
  unfold test plusStep plusLeft plusRight leftArg rightArg
  simp only [runChoose,runOne,runFirst,runSecond,PR.eval,cons,Fin.cases_zero,decoded]
  by_cases h : a=0 <;> simp [h]

theorem plus_add (a b t c d u : Nat) :
    test plusCode (encode a (encode b t)+1) (encode c (encode d u)+1)=
      if test compareCode (encode a (encode b 0)+1) (encode c (encode d 0)+1)=1
      then encode c (encode d u)+1
      else encode a (encode b (test plusCode t (encode c (encode d u)+1)))+1 := by
  rw [plus_at,courseCorrect]
  let x := encode a (encode b t)+1
  let y := encode c (encode d u)+1
  let q := encode x y
  let tab := pack (values plusStep q)
  change test plusStep q tab=_
  have htail : test plusTail q tab=encode t y := by
    unfold plusTail plusLeft plusRight leftArg rightArg tailCode test
    simp only [runPair,runOne,runSecond,runFirst,runPred,PR.eval,cons,Fin.cases_zero, q,x,decoded,Nat.add_sub_cancel]
  have hs : encode t y<q := by
    apply encode_lt_left
    · exact tail_smaller _ _ _
    · exact Nat.le_refl _
  have hprev := prevCorrect plusStep plusTail q (by rw [htail]; exact hs)
  rw [htail,←plus_at] at hprev
  unfold test plusStep
  simp only [runChoose,runEq,runTwo,runConstant,runInc,runPair]
  change (if test plusLeft q tab=0 then test plusRight q tab
    else if test plusRight q tab=0 then test plusLeft q tab
    else if test compareCode (test (headCode plusLeft) q tab) (test (headCode plusRight) q tab)=1
    then test plusRight q tab
    else encode (test (indexCode plusLeft) q tab)
      (encode (test (argCode plusLeft) q tab) (test (prev plusTail) q tab))+1)=_
  rw [show test (prev plusTail) q tab=test plusCode t y from hprev]
  unfold test plusLeft plusRight leftArg rightArg
  simp only [headCode_eval,runOne,runFirst,runSecond,runPred,indexCode,argCode,PR.eval,cons,Fin.cases_zero,
    q,x,y,decoded,Nat.add_sub_cancel,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,headNumber]

theorem plus_exact (a b : Raw) :
    test plusCode (code a) (code b)=code (a.plus b) := by
  induction a generalizing b with
  | zero => rw [code_zero,plus_zero_left,Raw.plus]
  | add i j t ii ij it =>
    cases b with
    | zero => rw [code_zero,plus_zero_right]; rfl
    | add c d u =>
      rw [code_add,code_add,plus_add,
        show encode (code i) (encode (code j) 0)+1=code (.add i j .zero) from by rw [code_add,code_zero],
        show encode (code c) (encode (code d) 0)+1=code (.add c d .zero) from by rw [code_add,code_zero],
        compare_exact,Raw.plus,
        show encode (code c) (encode (code d) (code u))+1=code (.add c d u) from (code_add _ _ _).symm,
        it]
      cases (Raw.add i j .zero).compare (.add c d .zero) <;> simp [ordCode,code_add]

#print axioms veblen_exact
#print axioms plus_exact

/-- Bounded construction of a cofinal sequence from the numerical term
    order. It scans legal terms and uses the actual syntactic successor,
    without scanning proofs or inspecting the ordinal interpretation. -/
def candidateCode : PR 2 :=
  chooseZero (two strictCode (.proj 0) (.proj 1)) .zero (.proj 0)

def maxCode : PR 2 :=
  chooseZero (two strictCode (.proj 0) (.proj 1)) (.proj 0) (.proj 1)

def approximantStep : PR 3 :=
  let c := two candidateCode (.proj 1) (.proj 2)
  one succCode (two maxCode (.proj 0) c)

def approximantCode : PR 2 := .recN .zero approximantStep

def candidate (n : Nat) (t : Raw) : Raw := read (test candidateCode n (code t))
def maxTerm (a b : Raw) : Raw := read (test maxCode (code a) (code b))
def approximant (n : Nat) (t : Raw) : Raw := read (test approximantCode n (code t))

theorem candidate_code (n : Nat) (t : Raw) :
    test candidateCode n (code t)=if test strictCode n (code t)=0 then 0 else n := by
  unfold test candidateCode
  rw [runChoose,runTwo]
  rfl

theorem max_code (a b : Raw) :
    test maxCode (code a) (code b)=if test strictCode (code a) (code b)=0 then code a else code b := by
  unfold test maxCode
  rw [runChoose,runTwo]
  rfl

theorem approximant_zero (t : Raw) : approximant 0 t=.zero := by
  change read 0=.zero
  rw [read]

theorem approximant_succ (n : Nat) (t : Raw) :
    approximant (n+1) t=(maxTerm (approximant n t) (candidate n t)).succ := by
  unfold approximant maxTerm candidate
  change read (approximantStep.eval (cons (test approximantCode n (code t)) (cons n (cons (code t) Fin.elim0))))=_
  unfold approximantStep
  rw [runOne,runTwo,runTwo]
  change read (unary succCode (test maxCode (test approximantCode n (code t)) (test candidateCode n (code t))))=_
  rw [code_read,code_read,←code_read (test maxCode _ _),succ_exact,read_code,read_code]

open Ordinal Order

theorem strict_code_value {a b : Raw} (ha : a.Normal) (hb : b.Normal) :
    test strictCode (code a) (code b)=1 ↔ a.value < b.value := by
  rw [strict_exact]
  have ha' := (Raw.normalCheck_exact _).2 ha
  have hb' := (Raw.normalCheck_exact _).2 hb
  simp only [ha',hb',Bool.true_and]
  rw [Raw.compare_exact a b (Raw.normal_ordered ha) (Raw.normal_ordered hb)]
  by_cases h : a.value < b.value
  · simp [h, (cmp_eq_lt_iff _ _).2 h]
  · have hc : cmp a.value b.value ≠ .lt := fun e => h ((cmp_eq_lt_iff _ _).1 e)
    simp [h,hc]

theorem maxTerm_value {a b : Raw} (ha : a.Normal) (hb : b.Normal) :
    (maxTerm a b).Normal ∧ (maxTerm a b).value=max a.value b.value := by
  unfold maxTerm
  rw [max_code,strict_exact]
  simp only [(Raw.normalCheck_exact _).2 ha,(Raw.normalCheck_exact _).2 hb,
    Bool.true_and]
  by_cases h : a.value < b.value
  · have hc := (cmp_eq_lt_iff _ _).2 h
    rw [Raw.compare_exact a b (Raw.normal_ordered ha) (Raw.normal_ordered hb)] 
    simp [hc,read_code,max_eq_right h.le]
    exact hb
  · have hc : a.compare b ≠ .lt := by
      rw [Raw.compare_exact a b (Raw.normal_ordered ha) (Raw.normal_ordered hb)]
      exact fun e => h ((cmp_eq_lt_iff _ _).1 e)
    simp [hc,read_code,max_eq_left (le_of_not_gt h)]
    exact ha

theorem candidate_good {t : Raw} (ht : t.Normal) (hl : t.limitCheck=true) (n : Nat) :
    (candidate n t).Normal ∧ (candidate n t).value < t.value := by
  unfold candidate
  rw [candidate_code,numeric_strict,read_code]
  -- The target and source are checked before accepting the code.
  have ht' := (Raw.normalCheck_exact _).2 ht
  by_cases hn : (read n).normalCheck=true
  · simp only [hn,ht',Bool.true_and]
    by_cases hc : (read n).compare t == .lt
    · simp only [hc,ite_true,Nat.one_ne_zero,ite_false]
      have hnormal := (Raw.normalCheck_exact _).1 hn
      refine ⟨hnormal,?_⟩
      have he := beq_iff_eq.mp hc
      rw [Raw.compare_exact _ _ (Raw.normal_ordered hnormal) (Raw.normal_ordered ht)] at he
      exact (cmp_eq_lt_iff _ _).1 he
    · simp [hc,read,Raw.value,Raw.Normal]
      exact ((Raw.limitCheck_exact t).1 hl).bot_lt
  · simp [hn,ht',read,Raw.value,Raw.Normal]
    exact ((Raw.limitCheck_exact t).1 hl).bot_lt

theorem approximant_good {t : Raw} (ht : t.Normal) (hl : t.limitCheck=true) (n : Nat) :
    (approximant n t).Normal ∧ (approximant n t).value < t.value := by
  induction n with
  | zero =>
    rw [approximant_zero]
    exact ⟨trivial,((Raw.limitCheck_exact t).1 hl).bot_lt⟩
  | succ n ih =>
    rw [approximant_succ]
    have hc := candidate_good ht hl n
    have hm := maxTerm_value ih.1 hc.1
    refine ⟨Raw.succ_normal _ hm.1,Raw.succ_below_limit ?_ hl⟩
    rw [hm.2]
    exact max_lt ih.2 hc.2

theorem approximant_increasing {t : Raw} (ht : t.Normal) (hl : t.limitCheck=true)
    {m n : Nat} (hmn : m<n) : (approximant m t).value < (approximant n t).value := by
  induction hmn with
  | refl =>
    rw [approximant_succ,Raw.succ_value,
      (maxTerm_value (approximant_good ht hl m).1 (candidate_good ht hl m).1).2]
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  | step h ih =>
    apply ih.trans
    rw [approximant_succ,Raw.succ_value,
      (maxTerm_value (approximant_good ht hl _).1 (candidate_good ht hl _).1).2]
    exact (le_max_left _ _).trans_lt (lt_add_one _)

theorem approximant_cofinal {s t : Raw} (hs : s.Normal) (ht : t.Normal)
    (hl : t.limitCheck=true) (hlt : s.value < t.value) :
    s.value < (approximant (code s+1) t).value := by
  have hc : candidate (code s) t=s := by
    unfold candidate
    rw [candidate_code,(strict_code_value hs ht).2 hlt]
    simp [read_code]
  rw [approximant_succ,Raw.succ_value,(maxTerm_value
    (approximant_good ht hl (code s)).1 (candidate_good ht hl (code s)).1).2,hc]
  exact (le_max_right _ _).trans_lt (lt_add_one _)

#print axioms approximant_good
#print axioms approximant_increasing
#print axioms approximant_cofinal

#print axioms succ_exact
#print axioms limit_exact
#print axioms stage_exact
end VeblenNotation.Coding
