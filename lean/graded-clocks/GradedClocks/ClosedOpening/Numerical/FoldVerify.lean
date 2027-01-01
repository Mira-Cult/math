import GradedClocks.ClosedOpening.Numerical.FoldCheck
import GradedClocks.ClosedOpening.Numerical.FoldClosure
import ArithmeticCoding.IndexedCourse

/-!
# Numerical verification of stored-fold certificates

Search terms · primitive-recursive finite table | noncanonical premises |
earlier rows | root equality | code induction

The input is an arbitrary numeral for a proof table. Reading a typed
conclusion forces each of its required child rows to carry the precise
box, body and age used in the corresponding rule. An unrelated earlier
line still undergoes the numerical tests. There is no claim that such
unused data are canonical codes of decorated boxes.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical.Fold
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Code

private def unaryPremisePR (d : Nat) : PR 2 :=
  eqIf guardPR (constant 1) (constant 1) (pairPR d)

private theorem unaryPremise_eq (d x y : Nat) :
    test (unaryPremisePR d) x y = 1 ↔
      test guardPR x y = 1 ∨ test (pairPR d) x y = 1 := by
  unfold test unaryPremisePR
  rw [runEq,runConstant]
  split <;> simp_all

def rulePR (n d : Nat) : PR 2 :=
  let ok := constant 1
  let p : PR 2 := .proj 0
  let a := one first (one second p)
  eqIf (one (bodyPR d) a) ok
    (eqIf (one numberPR p) ok ok
      (eqIf (closurePR n d) ok ok (anyPR (unaryPremisePR d))))
    .zero

theorem rulePR_eval (n d x y : Nat) :
    test (rulePR n d) x y =
      if unary (bodyPR d) (decode (decode x).2).1 = 1 then
        if unary numberPR x = 1 then 1 else
          if test (closurePR n d) x y = 1 then 1 else test (anyPR (unaryPremisePR d)) x y
      else 0 := by
  unfold test rulePR
  simp only [runEq, runConstant, runOne, runFirst, runSecond]
  rfl

theorem rulePR_bit (n d x y : Nat) :
    test (rulePR n d) x y = 0 ∨ test (rulePR n d) x y = 1 := by
  have h := anyPR_bit (unaryPremisePR d) x (unpack y)
  rw [pack_unpack] at h
  rw [rulePR_eval]
  split <;> try split <;> try split
  all_goals first | exact h | exact .inl rfl | exact .inr rfl

private def stepPR (n d : Nat) : PR 2 :=
  let i : PR 2 := .proj 0
  chooseZero i (constant 1) (eqIf (two (rulePR n d) (hd i) (tl i)) (constant 1)
    (lookupPrev (.proj 1) i (tl i)) .zero)

/-- Same course-of-values operator used by the numerical proof encoders.
The only access to earlier results is at the code of the prefix. -/
def verifyPR (n d : Nat) := coursePR (stepPR n d)

theorem verifyPR_nil (n d : Nat) : unary (verifyPR n d) 0 = 1 := by
  rw [verifyPR, coursePRExact, stepPR, test, runChoose, runConstant]
  rfl

theorem verifyPR_cons (n d x y : Nat) :
    unary (verifyPR n d) (encode x y + 1) =
      if test (rulePR n d) x y = 1 then unary (verifyPR n d) y else 0 := by
  let i := encode x y + 1
  let f := stepPR n d
  let xs := cons i (cons (pack (valueTable f i)) Fin.elim0)
  have h : y < i := by simpa only [decoded] using small (encode x y)
  have lookup := lookupPrevValue (n := 2) (.proj 1) (.proj 0) (tl (.proj 0))
    xs f rfl (by rw [runTl]; change (decode (encode x y + 1 - 1)).2 < i
                 simpa only [Nat.add_sub_cancel,decoded] using h)
  change unary (coursePR f) i = _
  rw [coursePRExact]
  change (stepPR n d).eval xs = _
  rw [stepPR,runChoose,runEq,runTwo,runConstant,runHd,runTl,lookup]
  rw [runTl]
  change (if encode x y + 1 = 0 then _ else
    if test (rulePR n d) (decode (encode x y + 1 - 1)).1 (decode (encode x y + 1 - 1)).2 = 1
    then test f (decode (encode x y + 1 - 1)).2 (pack (valueTable f (decode (encode x y + 1 - 1)).2)) else 0) = _
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,decoded,verifyPR,coursePRExact,f]

theorem verifyPR_bit (n d i : Nat) :
    unary (verifyPR n d) i = 0 ∨ unary (verifyPR n d) i = 1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact .inr (verifyPR_nil n d)
    | succ i =>
      obtain ⟨x,y,e⟩ : ∃ x y, i = encode x y := ⟨_,_,(encoded i).symm⟩
      subst i
      rw [verifyPR_cons]
      split
      · exact ih y (by simpa only [decoded] using small (encode x y))
      · exact .inl rfl

/-- Local exactness for any prior list. Children of guards and pairs
are recovered from their carried fields, without assuming that any
line is a canonical box code in advance. -/
theorem rulePR_exact (n d : Nat) (p : Row) (prior : List Nat) :
    test (rulePR n d) p.code (pack prior) = 1 ↔
      rule n d (fun c => c.code ∈ prior) p := by
  have form : (decode (decode p.code).2).1 = formEncode p.body := by
    simp only [Row.code,decoded]
  have testBool (a b c e : Nat) :
      (if a = 1 then if b = 1 then 1 else if c = 1 then 1 else e else 0) = 1 ↔
      a = 1 ∧ (b = 1 ∨ c = 1 ∨ e = 1) := by
    by_cases a = 1 <;> by_cases b = 1 <;> by_cases c = 1 <;> simp_all
  rw [rulePR_eval, form, testBool, bodyPR_exact, numberPR_exact, closurePR_exact,
      anyPR_exact, rule]
  apply and_congr_right
  intro body
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨y,mem,h⟩
    rcases (unaryPremise_eq _ _ _).mp h with g|b
    · obtain ⟨c,rfl,ok⟩ := guardPR_raw p y g
      exact ⟨c,mem,.inl ok⟩
    · obtain ⟨c,rfl,ok⟩ := pairPR_raw d p y b
      exact ⟨c,mem,.inr ok⟩
  · rintro ⟨c,mem,ok⟩
    refine ⟨_,mem,(unaryPremise_eq _ _ _).mpr ?_⟩
    rcases ok with g|b
    · exact .inl ((guardPR_exact p c).mpr g)
    · exact .inr ((pairPR_exact d p c).mpr ⟨body,b⟩)

variable {n d : Nat} {p : Row} {t : List Row}

theorem verifyPR_snoc (n d : Nat) (p : Row) (t : List Row) :
    unary (verifyPR n d) (tableCode (t ++ [p])) = 1 ↔
      unary (verifyPR n d) (tableCode t) = 1 ∧ rule n d (· ∈ t) p := by
  have h : (fun c : Row => c.code ∈ t.reverse.map Row.code) = (· ∈ t) := by
    funext c
    apply propext
    rw [List.mem_map]
    constructor
    · rintro ⟨a,m,e⟩
      obtain rfl := Row.code_inj e
      exact List.mem_reverse.mp m
    · intro m
      exact ⟨c,List.mem_reverse.mpr m,rfl⟩
  rw [tableCode_snoc,verifyPR_cons]
  have localOk := rulePR_exact n d p (t.reverse.map Row.code)
  rw [h] at localOk
  change (test (rulePR n d) p.code (tableCode t) = 1 ↔ _) at localOk
  split <;> simp_all

theorem Valid.check (h : Valid n d t) : unary (verifyPR n d) (tableCode t) = 1 := by
  induction h with
  | nil => exact verifyPR_nil _ _
  | snoc _ ok ih => exact (verifyPR_snoc _ _ _ _).mpr ⟨ih,ok⟩

theorem verifyPR_exact (n d : Nat) (t : List Row) :
    unary (verifyPR n d) (tableCode t) = 1 ↔ Valid n d t := by
  refine ⟨?_,Valid.check⟩
  obtain ⟨xs,rfl⟩ : ∃ xs : List Row, t = xs.reverse := ⟨t.reverse, by simp⟩
  induction xs with
  | nil => exact fun _ => .nil
  | cons p xs ih =>
    rw [List.reverse_cons,verifyPR_snoc]
    exact fun h => .snoc (ih h.1) h.2

/-- Arithmetic induction on the numerical prefix code suffices for
every represented row of an arbitrary accepted table. The induction
hypothesis concerns all already read rows, allowing repeated premises. -/
theorem rawInduction {P : Row → Prop}
    (step : ∀ a, rule n d P a → P a) (i : Nat)
    (ok : unary (verifyPR n d) i = 1) : ∀ c : Row, c.code ∈ unpack i → P c := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simp [unpack]
    | succ i =>
      obtain ⟨x,y,e⟩ : ∃ x y, i = encode x y := ⟨_,_,(encoded i).symm⟩
      subst i
      rw [verifyPR_cons] at ok
      split at ok
      · rename_i chk
        have sub := ih y (by simpa only [decoded] using small (encode x y)) ok
        intro c m
        rw [unpack,decoded] at m
        rcases List.mem_cons.mp m with eq|tail
        · change c.code = x at eq
          rw [← eq,← pack_unpack y] at chk
          exact step _ (((rulePR_exact n d c (unpack y)).mp chk).mono sub)
        · exact sub c tail
      · contradiction

/-- Reject empty tables and require the requested conclusion at the
last row. The second argument is unrestricted numerical syntax. -/
def certificatePR (n d : Nat) : PR 2 :=
  let t : PR 2 := .proj 1
  chooseZero t .zero (eqIf (hd t) (.proj 0) (one (verifyPR n d) t) .zero)

theorem certificatePR_eval (n d x i : Nat) :
    test (certificatePR n d) x i =
      if i = 0 then 0 else if (decode (i-1)).1 = x then unary (verifyPR n d) i else 0 := by
  unfold certificatePR test
  rw [runChoose,runEq,runHd,runOne]
  rfl

theorem certificatePR_bit (n d x i : Nat) : test (certificatePR n d) x i = 0 ∨
    test (certificatePR n d) x i = 1 := by
  rw [certificatePR_eval]
  split
  · exact .inl rfl
  split
  · exact verifyPR_bit _ _ _
  · exact .inl rfl

theorem certificatePR_snoc (n d : Nat) (p q : Row) (t : List Row) :
    test (certificatePR n d) p.code (tableCode (t ++ [q])) = 1 ↔
    q = p ∧ Valid n d (t ++ [q]) := by
  rw [certificatePR_eval]
  have m := tableCode_snoc t q
  have h : tableCode (t ++ [q]) ≠ 0 := by rw [m]; exact Nat.succ_ne_zero _
  rw [ite_eq_right h]
  have head : (decode (tableCode (t ++ [q]) - 1)).1 = q.code := by rw [m,Nat.add_sub_cancel,decoded]
  rw [head]
  split
  · rename_i e
    simp only [Row.code_inj e,true_and, verifyPR_exact]
  · rename_i e
    have ne : q ≠ p := fun eq => e (congrArg Row.code eq)
    simp [ne]

theorem certificatePR_sound (i : Nat) (h : test (certificatePR n d) p.code i = 1) :
    Certificate n d p := by
  rw [certificatePR_eval] at h
  split at h
  · contradiction
  rename_i ne
  split at h
  · rename_i hd
    apply rawInduction (P := Certificate n d) (fun _ => Certificate.unfold_rule.mpr) i h
    cases i with
    | zero => contradiction
    | succ i =>
      rw [unpack]
      rw [Nat.add_sub_cancel] at hd
      exact List.mem_cons.mpr (.inl hd.symm)
  · contradiction

/-- No proof predicate is used by the program. Even a table with
unrelated numerical data witnesses a typed conclusion only if that
conclusion has a finite certificate in the four original rules. -/
theorem certificatePR_exact (n d : Nat) (p : Row) :
    (∃ i, test (certificatePR n d) p.code i = 1) ↔ Certificate n d p := by
  constructor
  · rintro ⟨i,ok⟩
    exact certificatePR_sound i ok
  · intro h
    obtain ⟨t,ht⟩ := finiteTable.mp h
    exact ⟨_,(certificatePR_snoc _ _ _ _ t).mpr ⟨rfl,ht⟩⟩

private def badNum (a r : Nat) :=
  encode r (encode (formEncode numberBody) (Graded.Code.frame 7 (encode a 1) 1))

private theorem malformed (a r : Nat) : ¬ ∃ c : Row, c.code = badNum a r := by
  rintro ⟨⟨s,D,v⟩,h⟩
  cases v <;> simp [Row.code, badNum, Relabel.box, Graded.Code.box, Graded.Code.frame,
    Aperture.PRA.Object.encodeInj] at h

private theorem acceptsBad (a r : Nat) : unary numberPR (badNum a r) = 1 := by
  let tst (p : E) (i : Nat) := eqIf p (constant i) (constant 1) (constant 0)
  let x := right (right (.proj 0))
  let f := left (right (.proj 0))
  change unary (eqIf (tst (Graded.Code.tag x) 7) (constant 1)
    (eqIf (tst (right (Graded.Code.args x)) 1) (constant 1)
      (tst f (formEncode numberBody)) (constant 0)) (constant 0)) _ = _
  simp only [tst,Graded.Code.tag,Graded.Code.args,x,f,clock_code,badNum,Graded.Code.frame]

/-- Deleting any unrepresentable line does not affect the numerical
result at any typed parent. The list may contain other malformed lines. -/
theorem irrelevant (n d i : Nat) (p : Row) (xs ys : List Nat)
    (junk : ¬ ∃ c : Row, c.code = i) :
    test (rulePR n d) p.code (pack (xs ++ i :: ys)) = 1 ↔
    test (rulePR n d) p.code (pack (xs ++ ys)) = 1 := by
  rw [rulePR_exact,rulePR_exact]
  have e : (fun c : Row => c.code ∈ xs ++ i :: ys) = (fun c => c.code ∈ xs ++ ys) := by
    funext c
    exact propext (by simp [show c.code ≠ i from fun h => junk ⟨c,h⟩])
  rw [e]

/-- The numerical rule tests do not constitute a parser for arbitrary
decorated objects. A number with a nonzero cache can pass as an untyped
numerical root, or as unrelated data before a typed number. -/
theorem unusedMalformed (n d a r : Nat) :
    ∃ i, (¬ ∃ c : Row, c.code = i) ∧
      test (certificatePR n d) i (encode i 0 + 1) = 1 ∧
      test (certificatePR n d) (Row.code ⟨r,numberBody,.num a true⟩)
        (encode (Row.code ⟨r,numberBody,.num a true⟩) (encode i 0 + 1) + 1) = 1 := by
  let i := badNum a r
  let c := Row.mk r numberBody (.num a true)
  have body : unary (bodyPR d) (formEncode numberBody) = 1 :=
    (bodyPR_exact ..).mpr ⟨rfl,rfl,Nat.le_max_right _ _⟩
  have junk : test (rulePR n d) i 0 = 1 := by
    rw [rulePR_eval, show unary numberPR i = 1 from acceptsBad a r]
    simp only [i,badNum,decoded,body,ite_true]
  have leaf : test (rulePR n d) c.code (encode i 0 + 1) = 1 := by
    rw [rulePR_eval, (numberPR_exact _).mpr (show number c from rfl)]
    simp only [c,Row.code,decoded,body,ite_true]
  refine ⟨i,malformed a r,?_,?_⟩
  · simp only [certificatePR_eval, verifyPR_cons, junk, verifyPR_nil,
      Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,decoded,ite_true]
  · change test (certificatePR n d) c.code (encode c.code (encode i 0 + 1) + 1) = 1
    simp only [certificatePR_eval, verifyPR_cons, leaf, junk, verifyPR_nil,
      Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,decoded,ite_true]

/-- An age-shifted guard can follow its number premise. Moving the
guard first fails even if the last row itself needs no premises. -/
theorem noForwardReference (n d a r : Nat) :
    let c := Row.mk r numberBody (.num a true)
    let g := Row.mk (r+1) numberBody (.guard 0 (.shift 1) false c.value)
    test (certificatePR n d) g.code (tableCode [c,g]) = 1 ∧
      test (certificatePR n d) c.code (tableCode [g,c]) = 0 := by
  intro c g
  have b : bodyOK d numberBody := ⟨rfl,rfl,Nat.le_max_right _ _⟩
  constructor
  · have h : Valid n d ([] ++ [c]) := .snoc .nil ⟨b,.inl rfl⟩
    have k : Valid n d ([c] ++ [g]) :=
      .snoc h ⟨b,.inr (.inr ⟨c,List.mem_cons_self,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
    exact (certificatePR_snoc _ _ _ _ [c]).mpr ⟨rfl,k⟩
  · apply (certificatePR_bit ..).resolve_right
    intro e
    have ok := ((certificatePR_snoc n d c c [g]).mp e).2.check
    have hold := ((verifyPR_snoc _ _ c [g]).mp ok).1
    have first := ((verifyPR_snoc _ _ g []).mp hold).2
    rcases first.2 with h|h|⟨_,h,_⟩
    · contradiction
    · contradiction
    · contradiction

private theorem checkedHead {n d x i : Nat} (ok : test (certificatePR n d) x i = 1) :
    ∃ ys, test (rulePR n d) x (pack ys) = 1 := by
  rw [certificatePR_eval] at ok
  split at ok
  · contradiction
  rename_i hi
  split at ok
  · rename_i hd
    cases i with
    | zero => contradiction
    | succ i =>
      obtain ⟨p,q,e⟩ : ∃ p q, i = encode p q := ⟨_,_,(encoded i).symm⟩
      subst i
      rw [verifyPR_cons] at ok
      rw [Nat.add_sub_cancel,decoded] at hd
      subst x
      refine ⟨unpack q, ?_⟩
      rw [pack_unpack]
      split at ok
      · assumption
      · contradiction
  · contradiction

/-- The bound is enforced on arbitrary proof numerals, including
malformed child rows and pair numbers outside the encoding image. -/
theorem certificatePR_budget (n d r h t j b v cache i : Nat) (a : Form)
    (ok : test (certificatePR n d) (encode r (encode (formEncode a)
      (Graded.Code.frame 6 (encode (encode h t) (encode j (encode b v))) cache))) i = 1) :
    t = treeEncode a.blankTree ∧ a.blankTree.height ≤ h ∧ h ≤ d := by
  let x := encode r (encode (formEncode a)
    (Graded.Code.frame 6 (encode (encode h t) (encode j (encode b v))) cache))
  obtain ⟨ys,good⟩ := checkedHead ok
  let p : E := .proj 0
  let pairTag (q : E) := Graded.Code.tag (right (right q))
  let tst (q : E) (k : Nat) := eqIf (pairTag q) (constant k) (constant 1) (constant 0)
  have miss (q : E) (w k : Nat) (u : E) (tag : unary (pairTag q) w = 6) (ne : 6 ≠ k) :
      unary (eqIf (tst q k) (constant 1) u (constant 0)) w = 0 := by
    simp only [tst,ifEq,constEq,tag,ne,ite_false,Nat.zero_ne_one]
  have num : unary numberPR x = 0 :=
    miss p x 7 _ (by simp only [p,pairTag,Graded.Code.tag,Graded.Code.frame,x,clock_code]) (by decide)
  have clo : test (closurePR n d) x (pack ys) = 0 := by
    have g (u : E) : test (eqIf
        (one (eqIf (pairTag (left p)) (constant 4) u (constant 0)) (pair (.proj 0) (.proj 1)))
        (constant 1) (constant 1) .zero) x (pack ys) = 0 := by
      unfold test
      rw [runEq,runOne,runPair,runConstant]
      change (if unary (eqIf (pairTag (left p)) (constant 4) u (constant 0)) (encode x (pack ys)) = 1
        then 1 else 0 : Nat) = 0
      simp only [p,pairTag,Graded.Code.tag,Graded.Code.frame,x,clock_code]
      rfl
    exact g _
  have ng (c) : test guardPR x c = 0 := by
    have g (u : E) : test (one (eqIf (tst (left p) 9) (constant 1) u (constant 0))
        (pair (.proj 0) (.proj 1))) x c = 0 := by
      unfold test
      rw [runOne,runPair]
      exact miss (left p) (encode x c) 9 u
        (by simp only [p,pairTag,Graded.Code.tag,Graded.Code.frame,x,clock_code]) (by decide)
    exact g _
  change test (rulePR n d) x (pack ys) = 1 at good
  rw [rulePR_eval,num,clo] at good
  simp only [Nat.zero_ne_one,ite_false] at good
  split at good
  · obtain ⟨c,_,h⟩ := (anyPR_exact _ _ _).mp good
    have hit := (unaryPremise_eq ..).mp h
    rw [ng] at hit
    exact pairPR_budget _ _ _ _ _ _ _ _ _ _ (hit.resolve_left (by decide))
  · contradiction

end Aperture.Graded.Port.Numerical.Fold
