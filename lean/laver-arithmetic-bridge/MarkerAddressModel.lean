import MarkerAddress
import OriginalSeedRecoder.Arithmetic.PRAMap
import OriginalSeedRecoder.Arithmetic.PRASkip

namespace Aperture.MarkerAddress.Model
open Aperture.PRA Bridge Code
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def revRun (i w s : X) := run reverseStepPR i (pairN w s)
def acc (i w s : X) := G (revRun i w s)
def revOnto (w s : X) := at2 reverseOntoPR w s

theorem reverseNil (s : X) :
    at1 reverseStepPR (pairN Z s) = pairN Z s := by
  unfold at1 reverseStepPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]

theorem reverseCons (a w s : X) :
    at1 reverseStepPR (pairN (consN a w) s) = pairN w (consN a s) := by
  unfold at1 reverseStepPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  change cond (S (pairN a w)) _ _ = _
  rw [condS]
  rfl

theorem revOntoE (w s : X) : revOnto w s = acc w w s := by
  unfold revOnto at2 reverseOntoPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem widthBound (w : X) : width w ≤ₚ w := by
  rcases Exec.leOrLt (width w) w with h|h
  · exact h
  · exact False.elim (bounds.mp h (selfNil w))

theorem revRunSpec (i w s : X) :
    revRun i w s = pairN (drop i w) (acc i w s) := by
  refine Aperture.PRA.Model.induction (fun j => revRun j w s = pairN (drop j w) (acc j w s))
    (by unfold revRun acc drop; pra_matrix) ?_ ?_ i
  · simp [revRun,acc,runZ,dropZ,sndPair]
  · intro j ih
    have e : revRun (S j) w s = at1 reverseStepPR (revRun j w s) := runS _ _ _
    have u : acc (S j) w s = G (at1 reverseStepPR (pairN (drop j w) (acc j w s))) := by
      rw [acc,e,ih]
    rw [e,ih,u,dropS]
    rcases Specialize.split (drop j w) with h|⟨a,t,h⟩
    · rw [h,reverseNil,sndPair,tail,predZ,sndZ]
    · rw [h,reverseCons,sndPair,tailCons]

theorem accZero (w s : X) : acc Z w s = s := by
  simp [acc,revRun,runZ,sndPair]

theorem accStep {i w s : X} (h : i <ₚ width w) :
    acc (S i) w s = consN (slot i w) (acc i w s) := by
  have e : acc (S i) w s = G (at1 reverseStepPR (revRun i w s)) := by
    unfold acc revRun; rw [runS]
  rw [e,revRunSpec]
  rcases Specialize.split (drop i w) with h0|⟨a,t,e⟩
  · exact False.elim (bounds.mp h h0)
  · rw [e,reverseCons,sndPair]
    change _ = consN (head (drop i w)) _
    rw [e,headCons]

theorem revAtWidth (w s : X) : revOnto w s = acc (width w) w s := by
  rw [revOntoE,acc,acc]
  have h : revRun (width w) w s = pairN Z (acc (width w) w s) := by
    rw [revRunSpec,widthEnd]
  have e : at1 reverseStepPR (revRun (width w) w s) = revRun (width w) w s := by
    rw [h,reverseNil]
  exact congrArg G (pad rfl e (widthBound w))

theorem accWidth (i w s : X) (h : i ≤ₚ width w) :
    width (acc i w s) = width s ⊕ₚ i := by
  refine Aperture.PRA.Model.induction (fun j => j ≤ₚ width w → width (acc j w s) = width s ⊕ₚ j)
    (by unfold acc revRun width; pra_matrix) ?_ ?_ i h
  · intro _; rw [accZero,addZ]
  · intro j ih hj
    rw [accStep hj,widthCons,ih (leTrans (leStep _) hj),addS]

theorem accEarlier (i j w s : X) (h : i ≤ₚ j) (hj : j ≤ₚ width w) :
    drop (j ⊖ₚ i) (acc j w s) = acc i w s := by
  -- Induct on j, with i a fixed parameter. The bound is QF.
  refine Aperture.PRA.Model.induction
    (fun k => i ≤ₚ k → k ≤ₚ width w → drop (k ⊖ₚ i) (acc k w s) = acc i w s)
    (by unfold drop acc revRun width; pra_matrix) ?_ ?_ j h hj
  · intro hi _
    have e : i = Z := by simpa [LEq,subZ] using hi
    subst i
    rw [subZ,dropZ]
  · intro k ih hk hk'
    by_cases he : i = S k
    · rw [he,subSelf,dropZ]
    · have lt : i <ₚ S k := (ltOrEq hk).resolve_right he
      have le : i ≤ₚ k := lePred lt
      rw [show S k ⊖ₚ i = S (k ⊖ₚ i) from by
        rw [show S k = i ⊕ₚ S (k ⊖ₚ i) from by rw [addS,invSub _ _ le],cancelLeft]]
      rw [accStep hk',dropCons,ih le (leTrans (leStep _) hk')]

theorem revWidth (w s : X) : width (revOnto w s) = width s ⊕ₚ width w := by
  rw [revAtWidth,accWidth _ _ _ (leR _)]

theorem revSlotLeft (i w s : X) (h : i <ₚ width w) :
    slot i (revOnto w s) = slot (width w ⊖ₚ S i) w := by
  let j := width w ⊖ₚ S i
  have e : S j ≤ₚ width w := reflectLt h
  have sub : width w ⊖ₚ S j = i := reflectTwice h
  change head (drop i (revOnto w s)) = _
  rw [revAtWidth]
  have hs : drop i (acc (width w) w s) = acc (S j) w s := by
    rw [← sub]
    exact accEarlier (S j) (width w) w s e (leR _)
  rw [hs,accStep e,headCons]

theorem revDropRight (w s : X) : drop (width w) (revOnto w s) = s := by
  rw [revAtWidth]
  have e := accEarlier Z (width w) w s (leZ _) (leR _)
  rw [subZ,accZero] at e
  exact e


def snoc (w r : X) := revOnto (revOnto w Z) (consN r Z)

theorem snocWidth (w r : X) : width (snoc w r) = S (width w) := by
  unfold snoc
  rw [revWidth,revWidth,widthCons,widthNil,addZero,addSucc,addZero]

theorem snocSlot (w r : X) {i : X} (h : i <ₚ width w) :
    slot i (snoc w r) = slot i w := by
  have e : width (revOnto w (Z:X)) = width w := by rw [revWidth,widthNil,addZero]
  unfold snoc
  rw [revSlotLeft i _ _ (by rw [e]; exact h),e,revSlotLeft _ w _ (reflectLt h),reflectTwice h]

theorem snocDrop (w r : X) : drop (width w) (snoc w r) = consN r Z := by
  have e : width (revOnto w (Z:X)) = width w := by rw [revWidth,widthNil,addZero]
  unfold snoc
  rw [← e,revDropRight]

theorem appendOneE (a r : X) :
    at2 appendOnePR a r = snoc (a ⊖ₚ S (S Z)) r ⊕ₚ S (S Z) := by
  unfold at2 appendOnePR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  have c : (constantPR 2 : PR 2) = Code.constant 2 := rfl
  rw [c,constE]
  change snoc (a ⊖ₚ S (S Z)) r ⊕ₚ S (S Z) = _
  rw [subS,subS,subZ,addS,addS,addZ]


def scanStateM (a b k : X) := pairN a (pairN b k)

theorem scanSame (r u v : X) :
    at1 scanStepPR (scanStateM (consN r u) (consN r v) Z) =
      scanStateM u v Z := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,consN]
  -- Neither strict comparison on identical indices succeeds.
  simp only [ltIf,pra_eval,Aperture.PRA.push,Fin.cases_zero]
  change cond (F (head (consN r v)) ⊖ₚ F (head (consN r u)))
    (cond (F (head (consN r u)) ⊖ₚ F (head (consN r v)))
      (pairN (tail (consN r u)) (pairN (tail (consN r v)) Z)) _) _ = _
  rw [headCons,headCons,subSelf,condZ,condZ,tailCons,tailCons]

theorem scanEnd (r : X) :
    at1 scanStepPR (scanStateM (consN r Z) Z Z) =
      scanStateM (consN r Z) Z O := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,consN]
  rfl

theorem scanFrozenM (u v : X) :
    at1 scanStepPR (scanStateM u v O) = scanStateM u v O := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,O]

theorem splitDrop {i w : X} (h : i <ₚ width w) :
    drop i w = consN (slot i w) (drop (S i) w) := by
  rcases Specialize.split (drop i w) with e|⟨a,t,e⟩
  · exact False.elim (bounds.mp h e)
  · change drop i w = consN (head (drop i w)) _
    rw [dropS,e,headCons,tailCons]

theorem scanPrefix (w r i : X) (h : i ≤ₚ width w) :
    run scanStepPR i (scanStateM (snoc w r) w Z) =
      scanStateM (drop i (snoc w r)) (drop i w) Z := by
  refine Aperture.PRA.Model.induction (fun j => j ≤ₚ width w →
    run scanStepPR j (scanStateM (snoc w r) w Z) =
      scanStateM (drop j (snoc w r)) (drop j w) Z)
    (by unfold snoc revOnto scanStateM drop; pra_matrix) ?_ ?_ i h
  · intro _; rw [runZ,dropZ,dropZ]
  · intro j ih hj
    have hs : j <ₚ width (snoc w r) := by rw [snocWidth]; exact leTrans hj (leStep _)
    rw [runS,ih (leTrans (leStep _) hj),splitDrop hs,splitDrop hj,snocSlot _ _ hj,scanSame]

theorem indexCompareM (w r : X) : at2 indexComparePR (snoc w r) w = O := by
  have e : run scanStepPR (S (width w)) (scanStateM (snoc w r) w Z) =
      scanStateM (consN r Z) Z O := by
    rw [runS,scanPrefix w r _ (leR _),snocDrop,widthEnd,scanEnd]
  have bound : S (width w) ≤ₚ S (snoc w r) := by
    rw [← snocWidth]
    exact leTrans (widthBound _) (leStep _)
  have f := pad e (scanFrozenM _ _) bound
  unfold at2 indexComparePR
  rw [eqIfSame,incE,Equations.zero]
  · rfl
  · simp only [oneE,twoE,Equations.proj,pairE,incE,Equations.zero,gE,iterE]
    change G (G (run scanStepPR (S (snoc w r)) (scanStateM (snoc w r) w Z))) = O
    rw [f,scanStateM,sndPair,sndPair]


def receiptEval (I : Interface) (k r : X) :=
  at3 (acceptedStatusPR I) (P k) (F r) (G r)

def ckRun (I : Interface) (i w q : X) :=
  run (checkStepPR I) i (pairN w (S q))

def ckAt (I : Interface) (i w q : X) := G (ckRun I i w q)

def ck (I : Interface) (w q : X) := at2 (checkStatusPR I) w q

theorem ckE (I : Interface) (w q : X) : ck I w q = ckAt I w w q := by
  unfold ck at2 checkStatusPR
  simp only [oneE,twoE,Equations.proj,gE,iterE,pairE,incE]
  rfl

theorem ckNil (I : Interface) (k : X) :
    at1 (checkStepPR I) (pairN Z k) = pairN Z k := by
  unfold at1 checkStepPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]

theorem ckZero (I : Interface) (w : X) :
    at1 (checkStepPR I) (pairN w Z) = pairN w Z := by
  unfold at1 checkStepPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  by_cases h : w = Z
  · rw [h,condZ]
  · rw [condNZ h]

theorem ckCons (I : Interface) (r w k : X) (h : k ≠ Z) :
    at1 (checkStepPR I) (pairN (consN r w) k) = pairN w (receiptEval I k r) := by
  unfold at1 checkStepPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  rw [condNZ (show consN r w ≠ Z from Equations.nz _),condNZ h]
  congr 1
  unfold receiptEval three at3
  rw [Equations.comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j <;>
    simp only [Fin.cases_zero,Fin.cases_succ,pra_eval,Aperture.PRA.push,headCons] <;> rfl

theorem ckZeroStable (I : Interface) {s : X} (h : G s = Z) :
    at1 (checkStepPR I) s = s := by
  have e := Specialize.decode s
  rw [h] at e
  rw [← e,ckZero]

theorem ckRunSpec (I : Interface) (i w q : X) :
    ckAt I i w q ≠ Z → ckRun I i w q = pairN (drop i w) (ckAt I i w q) := by
  refine Aperture.PRA.Model.induction (fun j => ckAt I j w q ≠ Z →
    ckRun I j w q = pairN (drop j w) (ckAt I j w q))
    (by unfold ckAt ckRun drop; pra_matrix) ?_ ?_ i
  · intro _; simp [ckAt,ckRun,runZ,dropZ,sndPair]
  · intro j ih h
    have u : ckAt I j w q ≠ Z := by
      intro z
      have e : ckRun I (S j) w q = ckRun I j w q := by
        unfold ckRun; rw [runS]
        exact ckZeroStable I z
      exact h (by rw [ckAt,e]; exact z)
    have step : ckRun I (S j) w q = at1 (checkStepPR I) (ckRun I j w q) := runS _ _ _
    have a : ckAt I (S j) w q =
      G (at1 (checkStepPR I) (pairN (drop j w) (ckAt I j w q))) := by
      rw [ckAt,step,ih u]
    rw [step,ih u,a,dropS]
    rcases Specialize.split (drop j w) with e|⟨r,t,e⟩
    · rw [e,ckNil,sndPair,tail,predZ,sndZ]
    · rw [e,ckCons I _ _ _ u,sndPair,tailCons]

theorem ckWidth (I : Interface) (w q : X) :
    ck I w q = ckAt I (width w) w q := by
  rw [ckE,ckAt,ckAt]
  have h : at1 (checkStepPR I) (ckRun I (width w) w q) = ckRun I (width w) w q := by
    by_cases e : ckAt I (width w) w q = Z
    · exact ckZeroStable I e
    · rw [ckRunSpec I _ _ _ e,widthEnd,ckNil]
  exact congrArg G (pad rfl h (widthBound w))

theorem ckSync (I : Interface) (w r q i : X) (h : i ≤ₚ width w) :
    ckAt I i (snoc w r) q = ckAt I i w q := by
  refine Aperture.PRA.Model.induction (fun j => j ≤ₚ width w →
    ckAt I j (snoc w r) q = ckAt I j w q)
    (by unfold ckAt ckRun snoc revOnto; pra_matrix) ?_ ?_ i h
  · intro _; simp [ckAt,ckRun,runZ,sndPair]
  · intro j ih hj
    have eq := ih (leTrans (leStep _) hj)
    have e (v : X) : ckAt I (S j) v q =
      G (at1 (checkStepPR I) (ckRun I j v q)) := by
      rw [ckAt,ckRun,runS]; rfl
    rw [e,e]
    by_cases h0 : ckAt I j w q = Z
    · rw [ckZeroStable I h0,ckZeroStable I (eq.trans h0)]
      exact eq
    · have h1 : ckAt I j (snoc w r) q ≠ Z := by rw [eq]; exact h0
      have hs : j <ₚ width (snoc w r) := by rw [snocWidth]; exact leTrans hj (leStep _)
      rw [ckRunSpec I _ _ _ h0,ckRunSpec I _ _ _ h1,
        splitDrop hj,splitDrop hs,ckCons I _ _ _ h0,ckCons I _ _ _ h1,
        sndPair,sndPair,snocSlot _ _ hj,eq]

theorem ckAppend (I : Interface) (w r q : X) (h : ck I w q ≠ Z) :
    ck I (snoc w r) q = receiptEval I (ck I w q) r := by
  have h0 : ckAt I (width w) (snoc w r) q ≠ Z := by rw [ckSync I _ _ _ _ (leR _),← ckWidth]; exact h
  rw [ckWidth I (snoc w r),snocWidth,ckAt,ckRun,runS]
  change G (at1 (checkStepPR I) (ckRun I (width w) (snoc w r) q)) = _
  rw [ckRunSpec I _ _ _ h0,snocDrop,ckCons I _ _ _ h0,sndPair,
    ckSync I _ _ _ _ (leR _),← ckWidth]


theorem constModel {n : Nat} (k : Nat) (xs : Fin n → X) :
    Aperture.PRA.eval (constantPR k) xs = lit k := by
  induction k with
  | zero => exact Equations.zero _
  | succ k ih => rw [constantPR,incE,ih]; rfl

theorem threeModel {n : Nat} (f : PR 3) (a b c : PR n) (xs : Fin n → X) :
    Aperture.PRA.eval (three f a b c) xs =
      at3 f (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) (Aperture.PRA.eval c xs) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j <;> rfl

def offset (a : X) := a ⊖ₚ S (S Z)

theorem guardModel (I : Interface) (q : Nat) (a r : X) :
    at2 (appendGuardPR I q) a r = O →
      S (S Z) ≤ₚ a ∧ ck I (offset a) (lit q) ≠ Z ∧
      receiptEval I (ck I (offset a) (lit q)) r ≠ Z := by
  unfold at2 appendGuardPR
  rw [Exec.lessE]
  simp only [constModel,chooseE,threeModel,oneE,twoE,Equations.proj,Equations.zero,
    subE,predE,fE,gE]
  change Exec.less a (S (S Z)) Z
    (cond (ck I (offset a) (lit q)) Z (cond (receiptEval I (ck I (offset a) (lit q)) r) Z O)) = O → _
  rcases Exec.leOrLt (S (S (Z:X))) a with ha|ha
  · rw [Exec.large ha]
    intro h
    refine ⟨ha,?_,?_⟩
    · intro e; rw [e,condZ] at h; exact Equations.nz _ h.symm
    · intro e; rw [e,condZ] at h
      by_cases z : ck I (offset a) (lit q) = Z
      · rw [z,condZ] at h; exact Equations.nz _ h.symm
      · rw [condNZ z] at h; exact Equations.nz _ h.symm
  · rw [Exec.small ha]
    intro h; exact False.elim (Equations.nz _ h.symm)

theorem validModel (I : Interface) (q : Nat) (a : X)
    (h : S (S Z) ≤ₚ a) (k : ck I (offset a) (lit q) ≠ Z) :
    at1 (validCodePR I q) a = O := by
  unfold at1 validCodePR
  rw [Exec.lessE]
  simp only [constModel,chooseE,twoE,Equations.proj,Equations.zero,subE]
  change Exec.less a (S (S Z)) O (cond (ck I (offset a) (lit q)) Z O) = O
  rw [Exec.large h,condNZ k]

theorem snocOffset (a r : X) :
    offset (at2 appendOnePR a r) = snoc (offset a) r := by
  rw [appendOneE,offset,cancelRight]
  rfl

theorem snocOuter (a r : X) : S (S Z) ≤ₚ at2 appendOnePR a r := by
  rw [appendOneE]
  exact leParts' _ _

theorem localDescentModel (I : Interface) (q : Nat) (a r : X)
    (h : at2 (appendGuardPR I q) a r = O) :
    at2 (beforeCodePR I q) (at2 appendOnePR a r) a = O := by
  obtain ⟨ha,hk,hr⟩ := guardModel I q a r h
  have hb := snocOuter a r
  have hc : ck I (offset (at2 appendOnePR a r)) (lit q) ≠ Z := by
    rw [snocOffset,ckAppend I _ _ _ hk]
    exact hr
  have va := validModel I q a ha hk
  have vb := validModel I q _ hb hc
  unfold at2 beforeCodePR
  simp only [chooseE,oneE,twoE,Exec.lessE,subE,constModel,Equations.proj,Equations.zero]
  change cond (at1 (validCodePR I q) (at2 appendOnePR a r))
    (cond (at1 (validCodePR I q) a) _ O)
    (cond (at1 (validCodePR I q) a) Z
      (Exec.less (at2 appendOnePR a r) (S (S Z)) _
        (Exec.less a (S (S Z)) Z
          (at2 indexComparePR (offset (at2 appendOnePR a r)) (offset a))))) = _
  rw [va,vb,show (O:X) = S Z from rfl,condS,condS,
    Exec.large hb,Exec.large ha,snocOffset,indexCompareM]
  rfl

#print axioms localDescentModel

#print axioms ckAppend

#print axioms indexCompareM

#print axioms snocWidth
#print axioms snocSlot
#print axioms snocDrop
#print axioms appendOneE

#print axioms revWidth
#print axioms revSlotLeft
#print axioms revDropRight
end Aperture.MarkerAddress.Model
