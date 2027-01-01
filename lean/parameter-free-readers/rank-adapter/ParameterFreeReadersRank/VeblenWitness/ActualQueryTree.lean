import ParameterFreeReadersCoding.VeblenWitness.Observation
import WellFoundedRanks.TreeChild

namespace ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.Stream
open Aperture
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def replied (c : Config) (n : Nat) : Config :=
  match c with
  | .eval .draw _ k=>.ret (.num n) k
  | _=>c

theorem repliedStep (op : Op) (c : Config) (n : Nat) (hd : isDraw c=true) :
    Step op (replied c n) c := by
  cases c with
  | eval t e k =>
    cases t <;> simp_all [isDraw,replied]
    exact Step.draw
  | _ => simp [isDraw] at hd

theorem privateStepOfNext {op : Op} {c d : Config} (h : privateNext op c=some d) :
    Step op d c := (private_label h).1

/-- Execute every original private transition and expose every original
numerical draw. Termination is inherited from the source Step relation. -/
noncomputable def actualQueryTree (op : Op) {c : Config} (h : Acc (Step op) c) : Tree Nat :=
  Acc.rec (motive := fun _ _=>Tree Nat) (fun c _ ih =>
    if hd : isDraw c=true then
      .node (fun n=>ih (replied c n) (repliedStep op c n hd))
    else
      match hp : privateNext op c with
      | none => .leaf
      | some d=>ih d (privateStepOfNext hp)) h

theorem queryTreeUnfold (op : Op) {c : Config} (h : Acc (Step op) c) :
    actualQueryTree op h =
      if hd : isDraw c=true then
        .node (fun n=>actualQueryTree op (h.inv (repliedStep op c n hd)))
      else
        match hp : privateNext op c with
        | none=>.leaf
        | some _d=>actualQueryTree op (h.inv (privateStepOfNext hp)) := by
  cases h
  rfl

theorem queryTreeDraw (op : Op) {c : Config} (h : Acc (Step op) c) (hd : isDraw c=true) :
    actualQueryTree op h =
      .node (fun n=>actualQueryTree op (h.inv (repliedStep op c n hd))) := by
  rw [queryTreeUnfold,dite_eq_left hd]

theorem queryTreePrivate (op : Op) {c d : Config} (h : Acc (Step op) c)
    (hn : isDraw c=false) (hp : privateNext op c=some d) :
    actualQueryTree op h = actualQueryTree op (h.inv (privateStepOfNext hp)) := by
  rw [queryTreeUnfold]
  simp [hn]
  split
  · rename_i he
    rw [hp] at he
    contradiction
  · rename_i d' he
    rw [hp] at he
    cases he
    rfl

theorem queryTreeDone (op : Op) (v : Value) (h : Acc (Step op) (.ret v .done)) :
    actualQueryTree op h = .leaf := by
  rw [queryTreeUnfold]
  rfl

def treeEnd (t : Tree Nat) (g : Nat→Nat) (q : Nat) : Nat :=
  match t with
  | .leaf => q
  | .node f => treeEnd (f (g q)) g (q+1)

def OShape.queryTree : OShape→Tree Nat
  | .zero=>.leaf
  | .succ t=>.node (fun _=>t.queryTree)
  | .lim f=>.node (fun n=>(f n).queryTree)

theorem abstractEnd (t : OShape) (g : Nat→Nat) (q : Nat) :
    treeEnd t.queryTree g q = t.endIndex g q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih => exact ih (q+1)
  | lim f ih => exact ih (g q) (q+1)

theorem nextDraw (op : Op) (c : Config) (n : Nat) (h : isDraw c=true) :
    next op c n = some (replied c n) := by
  cases c with
  | eval t e k => cases t <;> simp_all [isDraw,next,replied]
  | _=>simp [isDraw] at h

theorem nextPrivate (op : Op) (c : Config) (h : isDraw c=false) :
    next op c 0 = privateNext op c := by
  cases c with
  | eval t e k => cases t <;> simp_all [isDraw,next]
  | _=>rfl

theorem traceAccessible {op : Op} {g : Nat→Nat} {c d : Config} {q r : Nat}
    (tr : Trace op g c q d r) (h : Acc (Step op) c) : Acc (Step op) d := by
  induction tr with
  | refl => exact h
  | step hd => exact h.inv ((next_iff.mp hd).1)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h)

theorem Trace.queryTreeEnd {op : Op} {g : Nat→Nat} {c d : Config} {q r : Nat}
    (tr : Trace op g c q d r) (hc : Acc (Step op) c) :
    treeEnd (actualQueryTree op hc) g q =
      treeEnd (actualQueryTree op (traceAccessible tr hc)) g r := by
  induction tr with
  | refl => rfl
  | @step c d q h =>
    cases hd : isDraw c with
    | true =>
      have he : next op c (g q) = some d := by simpa [digit,hd] using h
      rw [nextDraw op c _ hd] at he
      cases he
      rw [queryTreeDraw op hc hd]
      simp [treeEnd,consume,hd]
    | false =>
      have he : privateNext op c=some d := by
        simpa [digit,hd,nextPrivate op c hd] using h
      rw [queryTreePrivate op hc hd he]
      simp [consume,hd]
  | trans tr1 tr2 ih1 ih2 =>
    exact (ih1 hc).trans (ih2 (traceAccessible tr1 hc))

theorem gammaTreeEnd (g : Nat→Nat) (q : Nat) :
    treeEnd (actualQueryTree recurringOp gammaActualAccessible) g q =
      gammaShape.endIndex g q := by
  have h := Trace.queryTreeEnd (evalTrace (gammaProgramEval g q) .done) gammaActualAccessible
  rw [queryTreeDone] at h
  exact h

theorem gammaSuccTreeEnd (g : Nat→Nat) (q : Nat) :
    treeEnd (actualQueryTree recurringOp gammaSuccActualAccessible) g q =
      (OShape.succ gammaShape).endIndex g q := by
  have h := Trace.queryTreeEnd (evalTrace (gammaSuccProgramEval g q) .done) gammaSuccActualAccessible
  rw [queryTreeDone] at h
  exact h

def prependStream (n : Nat) (g : Nat→Nat) : Nat→Nat
  | 0=>n
  | i+1=>g i

def queryCount (t : Tree Nat) (g : Nat→Nat) : Nat :=
  match t with
  | .leaf=>0
  | .node f=>1+queryCount (f (g 0)) (fun i=>g (i+1))

theorem treeEndCount (t : Tree Nat) (g : Nat→Nat) (q : Nat) :
    treeEnd t g q = q+queryCount t (fun n=>g (q+n)) := by
  induction t generalizing q with
  | leaf => simp [treeEnd,queryCount]
  | node f ih =>
    simp only [treeEnd,queryCount,Nat.add_zero]
    rw [ih]
    have he : (fun n=>g (q+1+n)) = (fun i=>g (q+(i+1))) := by
      funext n
      congr 1
      omega
    rw [he,Nat.add_assoc]

/-- Numerical query trees are determined by reply-stream lengths. -/
theorem queryTreeExt {t u : Tree Nat}
    (h : ∀ g, queryCount t g = queryCount u g) : t=u := by
  induction t generalizing u with
  | leaf=>
    cases u with
    | leaf=>rfl
    | node f=>
      have he:=h (fun _=>0)
      simp [queryCount] at he <;> omega
  | node f ih=>
    cases u with
    | leaf=>
      have he:=h (fun _=>0)
      simp [queryCount] at he <;> omega
    | node k=>
      apply congrArg Tree.node
      funext n
      apply ih n
      intro g
      have he:=h (prependStream n g)
      simp [queryCount,prependStream] at he
      exact he

theorem gammaActualQueryTree :
    actualQueryTree recurringOp gammaActualAccessible = gammaShape.queryTree := by
  apply queryTreeExt
  intro g
  have he := gammaTreeEnd g 0
  rw [←abstractEnd gammaShape,treeEndCount,treeEndCount] at he
  simpa using he

theorem gammaSuccActualQueryTree :
    actualQueryTree recurringOp gammaSuccActualAccessible =
      (OShape.succ gammaShape).queryTree := by
  apply queryTreeExt
  intro g
  have he := gammaSuccTreeEnd g 0
  rw [←abstractEnd (.succ gammaShape),treeEndCount,treeEndCount] at he
  simpa using he

#print axioms queryTreeExt
#print axioms gammaActualQueryTree
#print axioms gammaSuccActualQueryTree
end ParameterFreeReaders.VeblenWitness
