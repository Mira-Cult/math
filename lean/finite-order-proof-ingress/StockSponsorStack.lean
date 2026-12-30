import SourceProofTransport.Sponsor.StockSponsorWords
import SourceProofTransport.Indexed.StockIndexedSourcePRSubst

/-!
**Search terms** · primitive recursive substitution | Bill prefix code |
simultaneous closure filling | stack machine | caller environment

Tasks and results use separate stacks. Entering a lambda only stores
its Plan word and a capture. The following commands cannot initiate a
withdrawal, even when a variable is used as its own argument.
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


def selectRows {m : Nat} (r g : PR m) : PR m :=
  let l := one lenPR r
  four pullPR l l r g

def selected (r g : Nat) : Nat :=
  let l := unary lenPR r
  run4 pullPR l l r g

theorem selectRows_run (r g : PR m) (a : Fin m → Nat) :
    (selectRows r g).eval a = selected (r.eval a) (g.eval a) := by
  simp only [selectRows,runFour,runOne]
  rfl

theorem selected_exact (is : List Nat) (g : Store) :
    selected (vec is) (store g) = store (is.map (get g)) := by
  unfold selected
  rw [lenExact,store_vec,pullSuffixExact _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero,
    store_vec,List.map_map]
  congr 2
  funext i
  simpa only [store_vec,inspectVec,Function.comp_apply] using lookup g i

def add (x xs : Nat) := encode x xs + 1

theorem cons_run (x xs : PR m) (a : Fin m → Nat) :
    (pushPR x xs).eval a = add (x.eval a) (xs.eval a) := runPush x xs a

theorem add_vec (x : Nat) (xs : List Nat) : add x (vec xs) = vec (x::xs) := rfl

def tail (n : Nat) := unary tailPR n

theorem tail_add (x xs : Nat) : tail (add x xs) = xs := by
  unfold tail unary tailPR add
  rw [runChoose]
  change (if encode x xs+1 = 0 then _ else _) = _
  rw [ite_eq_right (Nat.succ_ne_zero _),runOne,runOne,runPred]
  change unary second (encode x xs + 1 - 1) = xs
  rw [Nat.add_sub_cancel,runSecond,decoded]

def job (x g : Nat) := nodeCode 0 [x,g]

/-- Tag zero on the work stack asks for a substitution. Tags 1–7
assemble results or bind a computed argument. -/
def go (x g r d : PR m) : PR m :=
  let f := field x
  let a := f 1
  let b := f 2
  let c := f 3
  let done := fun y => pair r (pushPR y d)
  let call := fun z w => pair (pushPR (node2 0 z w) r) d
  let cont := fun y k => pair (pushPR (node2 0 y g) (pushPR k r)) d
  let fork := fun y z k => pair
    (pushPR (node2 0 y g) (pushPR (node2 0 z g) (pushPR k r))) d
  let u := field g 0
  let ab := pushPR (field u 1) (pushPR (field u 2) (one tailPR g))
  matchTag x 0 (done (valuePR a g))
    (matchTag x 1 (done .zero)
    (matchTag x 2 (fork a b (pushPR (constant 1) .zero))
    (matchTag x 3 (done (node2 2 a g))
    (matchTag x 4 (cont b (node1 2 a))
    (matchTag x 5 (fork b c (node1 3 a))
    (matchTag x 6 (done .zero)
    (matchTag x 7 (cont a (pushPR (constant 4) .zero))
    (matchTag x 8 (fork b c (node1 5 a))
    (matchTag x 9 (fork a b (pushPR (constant 6) .zero))
    (matchTag x 10 (cont a (node2 7 b g))
    (matchTag x 11 (call b (selectRows a g))
      (matchTag u 1 (call a ab) (done .zero)))))))))))))

def goTo (x g r d : Nat) : Nat :=
  let f := inspectWord x
  let a := f 1
  let b := f 2
  let c := f 3
  let done := fun y => encode r (add y d)
  let call := fun z w => encode (add (job z w) r) d
  let cont := fun y k => encode (add (job y g) (add k r)) d
  let fork := fun y z k => encode (add (job y g) (add (job z g) (add k r))) d
  let u := inspectWord g 0
  let ab := add (inspectWord u 1) (add (inspectWord u 2) (tail g))
  if f 0 = 0 then done (inspectWord g a)
  else if f 0 = 1 then done 0
  else if f 0 = 2 then fork a b (nodeCode 1 [])
  else if f 0 = 3 then done (nodeCode 2 [a,g])
  else if f 0 = 4 then cont b (nodeCode 2 [a])
  else if f 0 = 5 then fork b c (nodeCode 3 [a])
  else if f 0 = 6 then done 0
  else if f 0 = 7 then cont a (nodeCode 4 [])
  else if f 0 = 8 then fork b c (nodeCode 5 [a])
  else if f 0 = 9 then fork a b (nodeCode 6 [])
  else if f 0 = 10 then cont a (nodeCode 7 [b,g])
  else if f 0 = 11 then call b (selected a g)
  else if inspectWord u 0 = 1 then call a ab else done 0

theorem go_run (x g r d : PR m) (a : Fin m → Nat) :
    (go x g r d).eval a = goTo (x.eval a) (g.eval a) (r.eval a) (d.eval a) := by
  simp only [go,matchTagRun,runPair,cons_run,node2Exact,unaryExact,valueRun,fieldRun,constantExact,
    selectRows_run,runOne,PR.eval]
  rfl

def act (w r d : PR m) : PR m :=
  let f := field w
  let y := field d 0
  let x := field d 1
  let s := one tailPR d
  let t := one tailPR s
  let put := fun z ds => pair r (pushPR z ds)
  matchTag w 0 (go (f 1) (f 2) r d)
    (matchTag w 1 (put (node2 1 x y) t)
    (matchTag w 2 (put (node2 2 (f 1) (pushPR y .zero)) s)
    (matchTag w 3 (put (node2 2 (f 1) (pushPR x (pushPR y .zero))) t)
    (matchTag w 4 (put (node1 1 y) s)
    (matchTag w 5 (put (node3 2 (f 1) x y) t)
    (matchTag w 6 (put (node2 3 x y) t)
      (pair (pushPR (node2 0 (f 1) (pushPR y (f 2))) r) s)))))))

def action (w r d : Nat) :=
  let f := inspectWord w
  let y := inspectWord d 0
  let x := inspectWord d 1
  let s := tail d
  let t := tail s
  let put := fun z ds => encode r (add z ds)
  if f 0 = 0 then goTo (f 1) (f 2) r d
  else if f 0 = 1 then put (nodeCode 1 [x,y]) t
  else if f 0 = 2 then put (nodeCode 2 [f 1,add y 0]) s
  else if f 0 = 3 then put (nodeCode 2 [f 1,add x (add y 0)]) t
  else if f 0 = 4 then put (nodeCode 1 [y]) s
  else if f 0 = 5 then put (nodeCode 2 [f 1,x,y]) t
  else if f 0 = 6 then put (nodeCode 3 [x,y]) t
  else encode (add (job (f 1) (add y (f 2))) r) s

theorem act_run (w r d : PR m) (a : Fin m → Nat) :
    (act w r d).eval a = action (w.eval a) (r.eval a) (d.eval a) := by
  simp only [act,matchTagRun,go_run,runPair,cons_run,node2Exact,unaryExact,node3Exact,fieldRun,
    runOne,PR.eval]
  rfl

def tick : PR 1 :=
  let s := PR.proj 0
  let w := one Aperture.Code.first s
  chooseZero w s (act (field w 0) (one tailPR w) (one Aperture.Code.second s))

def state (r d : List Nat) := encode (vec r) (vec d)

theorem step (w : Nat) (r d : List Nat) :
    unary tick (state (w::r) d) = action w (vec r) (vec d) := by
  unfold unary tick state
  have proj (q : Nat) : cons q Fin.elim0 0 = q := rfl
  simp only [runChoose,act_run,runOne,fieldRun,PR.eval,proj,runFirst,runSecond,decoded,tailVec,inspectVec]
  rw [ite_eq_right (show vec (w::r) ≠ 0 from Nat.succ_ne_zero _)]
  rfl

theorem freeze (d : List Nat) : unary tick (state [] d) = state [] d := by
  unfold unary tick state
  rw [runChoose,runOne]
  change (if unary Aperture.Code.first (encode 0 (vec d)) = 0 then _ else _) = _
  rw [runFirst,decoded,ite_eq_left_iff.mpr (by simp)]
  rfl

#print axioms step

end StockSponsor.Number
