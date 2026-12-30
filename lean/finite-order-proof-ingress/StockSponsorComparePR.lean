import StockSponsorWithdrawPR

/-!
**Search terms** · primitive recursive Bill order | exact strict comparison |
predecessor recognition | domain preservation | untyped loop

A successful comparison against a certified upper word checks the *whole*
lower word. No domain, shape or typing promise on this input is needed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Number
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRScaffold
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectNode inspectVec
  matchTag matchTagRun valueRun unaryExact)
open StockIndexedUnifiedPRSourceArena (vecInjective nodeEq)
open StockIndexedUnifiedPRTable (triLower)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRSubst (four runFour)
open StockIndexedUnifiedPRArithmetic renaming unary → node1
open StockIndexedUnifiedPRTableAt (three run3 runThree)

variable {m : Nat}


def checkPR : PR 2 :=
  let y := PR.proj 0
  let x := PR.proj 1
  let b := field y 1
  let u := field y 2
  let v := field x 2
  let d := field y 3
  let e := field x 3
  let yes := inc (PR.zero : PR 2)
  let paid := two withdrawPR (sub u v) (field x 1)
  let strict := ltIf v u yes (ltIf d e yes .zero)
  eqIf (node3 4 b u d) y
    (ltIf u v .zero (eqIf paid (inc b) strict .zero)) .zero

theorem check_run (y x : Nat) : test checkPR y x =
    let b := inspectWord y 1
    let i := inspectWord y 2
    let j := inspectWord x 2
    let d := inspectWord y 3
    if nodeCode 4 [b,i,d] = y then
      if i < j then 0
      else if test withdrawPR (i-j) (inspectWord x 1) = b+1 then
        if j < i then 1 else if d < inspectWord x 3 then 1 else 0
      else 0
    else 0 := by
  unfold test checkPR
  simp only [runEq,runLt,runTwo,runSub,fieldRun,node3Exact,runInc,PR.eval]
  rfl

theorem option_some (t : Option Bill) (b : Nat) :
    optionBill t = b+1 ↔ ∃ c, t = some c ∧ bill c = b := by
  cases t <;> simp [optionBill]

theorem decode_step (y : Nat) (x : Mark) :
    test checkPR y (markWord x) = 1 ↔ ∃ z, markWord z = y ∧ Below z x := by
  rw [check_run]
  simp only [markWord,inspectNode,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.getD_some,withdraw_exact]
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i valid
    split at h <;> try contradiction
    rename_i greater
    split at h <;> try contradiction
    rename_i hit
    obtain ⟨b,e,eq⟩ := (option_some _ _).mp hit
    refine ⟨⟨b,inspectWord y 2,inspectWord y 3⟩,?_,Nat.le_of_not_gt greater,e,?_⟩
    · dsimp only
      rw [eq,valid]
    · dsimp only
      split at h
      · exact Or.inl (by assumption)
      · split at h <;> first | exact Or.inr (by assumption) | contradiction
  · rintro ⟨z,rfl,lo,pay,strict⟩
    simp only [inspectNode,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.getD_some,ite_true,ite_eq_right (Nat.not_lt_of_le lo),pay,optionBill]
    rcases strict with s|s <;> simp [s]

theorem check_exact (y x : Mark) :
    test checkPR (markWord y) (markWord x) = 1 ↔ Below y x := by
  rw [decode_step]
  exact ⟨fun ⟨z,e,p⟩ => mark_inj e ▸ p,fun p => ⟨y,rfl,p⟩⟩

def Good (w : Nat) := ∃ x : Certified, markWord x.val = w
def Declines (v w : Nat) := test checkPR v w = 1

theorem predecessor {v : Nat} {x : Certified} (h : Declines v (markWord x.val)) :
    ∃ y : Certified, markWord y.val = v ∧ Before y x := by
  obtain ⟨a,e,p⟩ := (decode_step _ x.val).mp h
  exact ⟨⟨a,p.inherit x.property⟩,e,p⟩

/-- Accessibility in the *raw* numeric relation. Only the top word
needs an admission receipt. -/
theorem accessible {w : Nat} (valid : Good w) : Acc Declines w := by
  obtain ⟨x,rfl⟩ := valid
  induction x using before_wf.induction with
  | h x ih =>
    constructor
    intro v h
    obtain ⟨y,rfl,b⟩ := predecessor h
    exact ih y b

/-- Why the starting receipt matters. -/
def dup : V := .fn (.use (.slot 0) (.slot 0)) []
def loopBill : Bill := .apply dup dup
def loopWord (n : Nat) := markWord ⟨loopBill,n,0⟩

theorem raw_descent (n : Nat) : Declines (loopWord (n+1)) (loopWord n) := by
  apply (check_exact ..).mpr
  change n ≤ n+1 ∧ withdraw (n+1-n) loopBill = some loopBill ∧ (n < n+1 ∨ 0 < 0)
  rw [Nat.add_sub_cancel_left]
  exact ⟨Nat.le_succ _,rfl,.inl (Nat.lt_succ_self _)⟩

theorem rejected (n : Nat) : ¬Good (loopWord n) := by
  intro h
  have climb : ∀ w, Acc Declines w → ∀ i, loopWord i ≠ w := by
    intro w acc
    induction acc with
    | intro w _ ih =>
      intro i e
      subst w
      exact ih _ (raw_descent i) (i+1) rfl
  exact climb _ (accessible h) n rfl

#print axioms check_exact
#print axioms accessible
#print axioms rejected

end StockSponsor.Number
