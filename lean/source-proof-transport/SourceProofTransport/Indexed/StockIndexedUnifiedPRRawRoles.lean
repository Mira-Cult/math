import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawLift
import GuardedSequentEditor.Interaction.Play
import SourceProofTransport.Lazy.StockLazyUnifiedCommand

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawRoles
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockLazyUnifiedPlay (newRole)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact)
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedFiniteWords (roleWord rowWord frameWord)

def lenStep : PR 2 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let tail := one second (one pred w)
  chooseZero w .zero (inc (priorPR w tail tab))

def LenRel (w r : Nat) : Prop := ∀ xs : List Nat, vec xs = w → r = xs.length

theorem lenLocal (w t : Nat) (sub : OnTable LenRel w t) :
    LenRel w (test lenStep w t) := by
  intro xs same
  subst w
  cases xs with
  | nil => rfl
  | cons h xs =>
    have eq := sub (vec xs) (Nat.lt_succ_of_le (leEncodeRight h (vec xs))) xs rfl
    unfold test lenStep
    rw [runChoose]
    change (if encode h (vec xs)+1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega),runInc,priorEval,runOne,runOne,runPred]
    change inspectWord t (encode h (vec xs)+1-
      (Aperture.Code.unary second ((encode h (vec xs)+1)-1)+1))+1 = _
    rw [Nat.add_sub_cancel,runSecond,decoded]
    change inspectWord t (vec (h::xs)-(vec xs+1))+1 = _
    rw [eq,List.length_cons]

def lenPR : PR 1 := appendPR lenStep

theorem lenExact (xs : List Nat) : Aperture.Code.unary lenPR (vec xs) = xs.length :=
  courseCorrect lenStep LenRel lenLocal _ xs rfl

def big {n : Nat} (a b : PR n) : PR n := chooseZero (sub a b) b a

theorem bigEval {n : Nat} (a b : PR n) (args : Fin n → Nat) :
    (big a b).eval args = max (a.eval args) (b.eval args) := by
  rw [big,runChoose,runSub]
  by_cases h : a.eval args ≤ b.eval args
  · simp [Nat.sub_eq_zero_iff_le.mpr h,Nat.max_eq_right h]
  · have e : b.eval args ≤ a.eval args := by omega
    have ne : a.eval args-b.eval args ≠ 0 := by omega
    simp [ne,Nat.max_eq_left e]

def maxStep : PR 2 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let raw := one pred w
  let row := one first raw
  let tail := one second raw
  let len := one lenPR (field (field row 1) 2)
  chooseZero w .zero (big len (priorPR w tail tab))

def maxWidth : Frame → Nat
  | [] => 0
  | r::F => max r.role.localPath.length (maxWidth F)

def MaxRel (w r : Nat) : Prop := ∀ F : Frame, frameWord F = w → r = maxWidth F

theorem maxLocal (w t : Nat) (sub : OnTable MaxRel w t) :
    MaxRel w (test maxStep w t) := by
  intro F same
  subst w
  cases F with
  | nil => rfl
  | cons row F =>
    have e := sub (frameWord F) (Nat.lt_succ_of_le (leEncodeRight (rowWord row) (frameWord F))) F rfl
    unfold test maxStep
    rw [runChoose]
    change (if encode (rowWord row) (frameWord F)+1 = 0 then _ else _) = _
    rw [ite_eq_right (by omega),bigEval,priorEval,runOne,fieldRun,fieldRun,
      runOne,runOne,runPred,runOne,runOne,runPred]
    change max (Aperture.Code.unary lenPR
      (inspectWord (inspectWord (Aperture.Code.unary first ((encode (rowWord row) (frameWord F)+1)-1)) 1) 2))
      (inspectWord t (encode (rowWord row) (frameWord F)+1-
        (Aperture.Code.unary second ((encode (rowWord row) (frameWord F)+1)-1)+1))) = _
    rw [Nat.add_sub_cancel,runFirst,decoded,runSecond,decoded]
    change max (Aperture.Code.unary lenPR (inspectWord (inspectWord (rowWord row) 1) 2))
      (inspectWord t (frameWord (row::F)-(frameWord F+1))) = _
    rw [e]
    simp [rowWord,roleWord,inspectNode,lenExact,maxWidth]

def maxPR : PR 1 := appendPR maxStep

theorem maxExact (F : Frame) : Aperture.Code.unary maxPR (frameWord F) = maxWidth F :=
  courseCorrect maxStep MaxRel maxLocal _ F rfl

theorem foldMax (F : Frame) (x : Nat) :
    F.foldl (fun n row => max n row.role.localPath.length) x = max x (maxWidth F) := by
  induction F generalizing x with
  | nil => simp [maxWidth]
  | cons row F ih =>
    rw [List.foldl_cons,ih,maxWidth,Nat.max_assoc]

def repeatPR : PR 2 := .recN .zero (pushPR (.proj 2) (.proj 0))

theorem repeatExact (len side : Nat) : test repeatPR len side = vec (List.replicate len side) := by
  induction len with
  | zero => rfl
  | succ len ih =>
    change (pushPR (PR.proj (2 : Fin 3)) (.proj 0)).eval
      (cons (test repeatPR len side) (cons len (cons side Fin.elim0))) = _
    rw [runPush]
    change encode side (test repeatPR len side)+1 = _
    rw [ih,List.replicate_succ]
    rfl

def newRolePR : PR 3 := node2 16 (field (.proj 1) 1)
  (two repeatPR (inc (one maxPR (.proj 0))) (.proj 2))

def run3 (f : PR 3) (x y z : Nat) : Nat := f.eval (cons x (cons y (cons z Fin.elim0)))

theorem newRoleExact (F : Frame) (r : Role) (side : Nat) :
    run3 newRolePR (frameWord F) (roleWord r) side = roleWord (newRole F r side) := by
  unfold run3 newRolePR
  rw [node2Exact,fieldRun,runTwo,runInc,runOne]
  change nodeCode 16 [inspectWord (roleWord r) 1,
    test repeatPR (Aperture.Code.unary maxPR (frameWord F)+1) side] = _
  rw [maxExact,repeatExact]
  simp [newRole,roleWord,inspectNode,foldMax]

#print axioms newRoleExact
end StockIndexedUnifiedPRRawRoles
