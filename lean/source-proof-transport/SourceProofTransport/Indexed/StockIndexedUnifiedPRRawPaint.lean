import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawPaint
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Internal
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedFiniteWords (bindingWord renWord)

def lookupStep : PR 3 :=
  let here := PR.proj 0
  let tab := PR.proj 1
  let key := PR.proj 2
  let hd := one first (one pred here)
  let tail := one second (one pred here)
  let chosenKey := pair (field hd 1) (field hd 2)
  eqIf here .zero (node2 0 (one first key) (one second key))
    (eqIf chosenKey key (field hd 3) (priorPR here tail tab))

def lookupModel (w tab key : Nat) : Nat :=
  let v := decode (w-1)
  if w=0 then nodeCode 0 [(decode key).1,(decode key).2]
  else if encode (inspectWord v.1 1) (inspectWord v.1 2) = key then inspectWord v.1 3
  else inspectWord tab (w-(v.2+1))

theorem lookupRun (w tab k : Nat) : run3 lookupStep w tab k = lookupModel w tab k := by
  unfold run3 lookupStep lookupModel
  simp only [runEq,runOne,runFirst,runSecond,runPred,runPair,fieldRun,priorEval,node2Exact,PR.eval]
  rfl

def LookupRel {k : Nat} (s n : Nat) (w result : Nat) : Prop :=
  ∀ rho : StockScopeReady.Ren k, renWord rho=w →
    result=termWord (StockScopeReady.lookup rho s n)

theorem lookupLocal {k : Nat} (s n w tab : Nat) (prior : OnTable (LookupRel (k:=k) s n) w tab) :
    LookupRel (k:=k) s n w (run3 lookupStep w tab (encode s n)) := by
  intro rho e
  subst w
  rw [lookupRun]
  cases rho with
  | nil => simp [lookupModel,renWord,vec,decoded,StockScopeReady.lookup,termWord]
  | cons b tail =>
    have small : renWord tail < renWord (b::tail) := by
      exact Nat.lt_succ_of_le (leEncodeRight (bindingWord b) (renWord tail))
    have h := prior (renWord tail) small tail rfl
    by_cases same : (b.sort,b.key)=(s,n)
    · have key : encode b.sort b.key = encode s n := congrArg (fun p : Nat×Nat => encode p.1 p.2) same
      simp [lookupModel,renWord,vec,decoded,bindingWord,inspectNode,key,same,StockScopeReady.lookup]
    · have key : ¬ encode b.sort b.key = encode s n := by
        intro z
        apply same
        have m := congrArg decode z
        simpa only [decoded] using m
      have npe : ¬ encode (bindingWord b) (renWord tail)+1 = 0 := by omega
      change lookupModel (encode (bindingWord b) (renWord tail)+1) tab (encode s n) = _
      rw [lookupModel,ite_eq_right npe,Nat.add_sub_cancel,decoded]
      simp only [bindingWord,inspectNode,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
        key,ite_false,StockScopeReady.lookup,same]
      exact h

def lookupPR : PR 2 := appendAt lookupStep

theorem lookupFromWord {k : Nat} (rho : StockScopeReady.Ren k) (s n : Nat) :
    test lookupPR (renWord rho) (encode s n) = termWord (StockScopeReady.lookup rho s n) :=
  courseAtExact lookupStep (encode s n) (LookupRel (k:=k) s n) (lookupLocal s n) _ rho rfl

def paintStep : PR 3 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let rho := PR.proj 2
  let f := field w
  let c := fun j => priorPR w (f j) tab
  let u := fun tag => unary tag (c 1)
  let b := fun tag => node2 tag (c 1) (c 2)
  let binder := fun tag => node2 tag (f 1) (c 2)
  matchTag w 0 (two lookupPR rho (pair (f 1) (f 2)))
    (matchTag w 3 (u 3) (matchTag w 4 (b 4) (matchTag w 5 (b 5)
    (matchTag w 6 (binder 6) (matchTag w 8 (b 8) (matchTag w 9 (b 9)
    (matchTag w 10 (u 10) (matchTag w 11 (b 11) (matchTag w 12 (binder 12) w)))))))))

def paintModel (w tab rho : Nat) : Nat :=
  let f := inspectWord w
  let c := fun j => inspectWord tab (w-(f j+1))
  let u := fun tag => nodeCode tag [c 1]
  let b := fun tag => nodeCode tag [c 1,c 2]
  let binder := fun tag => nodeCode tag [f 1,c 2]
  if f 0=0 then test lookupPR rho (encode (f 1) (f 2))
  else if f 0=3 then u 3 else if f 0=4 then b 4 else if f 0=5 then b 5
  else if f 0=6 then binder 6 else if f 0=8 then b 8 else if f 0=9 then b 9
  else if f 0=10 then u 10 else if f 0=11 then b 11 else if f 0=12 then binder 12
  else w

theorem paintRun (w tab rho : Nat) : run3 paintStep w tab rho = paintModel w tab rho := by
  unfold run3 paintStep paintModel
  simp only [matchTagRun,runPair,runTwo,fieldRun,priorEval,unaryExact,node2Exact,PR.eval]
  rfl

def PaintRel {k : Nat} (rho : StockScopeReady.Ren k) (w result : Nat) : Prop :=
  ∀ a : E, termWord a=w → result=termWord (paint (StockScopeReady.lookup rho) a)

set_option linter.unusedSimpArgs false in
theorem paintLocal {k : Nat} (rho : StockScopeReady.Ren k) (w tab : Nat)
    (prior : OnTable (PaintRel rho) w tab) :
    PaintRel rho w (run3 paintStep w tab (renWord rho)) := by
  intro e word
  subst w
  rw [paintRun]
  have below (tag : Nat) (xs : List Nat) (a : E)
      (parent : termWord e = nodeCode tag xs) (m : termWord a ∈ xs) := by
    have h : termWord a < termWord e := by rw [parent]; exact inNodeStrict _ _ _ m
    simpa only [parent] using prior _ h a rfl
  cases e
  case p s n => simp [paintModel,termWord,inspectNode,lookupFromWord,paint]
  case succ a =>
    have h := below 3 [termWord a] a rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h]
  case add a b =>
    have h := below 4 [termWord a,termWord b] a rfl (by simp)
    have g := below 4 [termWord a,termWord b] b rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h,g]
  case mul a b =>
    have h := below 5 [termWord a,termWord b] a rfl (by simp)
    have g := below 5 [termWord a,termWord b] b rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h,g]
  case abs s a =>
    have h := below 6 [s,termWord a] a rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h]
  case eq a b =>
    have h := below 8 [termWord a,termWord b] a rfl (by simp)
    have g := below 8 [termWord a,termWord b] b rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h,g]
  case ap a b =>
    have h := below 9 [termWord a,termWord b] a rfl (by simp)
    have g := below 9 [termWord a,termWord b] b rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h,g]
  case neg a =>
    have h := below 10 [termWord a] a rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h]
  case conj a b =>
    have h := below 11 [termWord a,termWord b] a rfl (by simp)
    have g := below 11 [termWord a,termWord b] b rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h,g]
  case all s a =>
    have h := below 12 [s,termWord a] a rfl (by simp)
    simp [paintModel,termWord,inspectNode,paint,h]
  all_goals simp [paintModel,termWord,inspectNode,paint]

def paintPR : PR 2 := appendAt paintStep

/-- Actual canonical word, no prepared postorder program or prepainted row. -/
theorem paintFromWord {k : Nat} (rho : StockScopeReady.Ren k) (e : E) :
    test paintPR (termWord e) (renWord rho) =
      termWord (paint (StockScopeReady.lookup rho) e) :=
  courseAtExact paintStep (renWord rho) (PaintRel rho) (paintLocal rho) _ e rfl

#print axioms lookupFromWord
#print axioms paintFromWord
end StockIndexedUnifiedPRRawPaint
