import StockRetainedSuccNeQuote
import StockRetainedAllPABits
import SourceProofTransport.Indexed.StockIndexedUnifiedFiniteWords

/-! Direct indexed program for the real original SuccNeZero literal.
The root read is a supplied exact original selected port, never a search
by printed formula. Local roles are generated at straight-line offsets. -/
namespace StockIndexedSuccNeEmitter
open Z3Source RichGentzen RichGentzen.Signed
open StockIndexedCutTree StockIndexedCutTree.Full
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRScaffold (nodeCode)
open StockIndexedUnifiedFiniteWords
open StockLazyUnifiedFront (Code)
open StockTheoryLeafEnvelope (Root Sealed)

def rel (x : E) : E := E.equality .nat (.succ x) .zero
def raw : E := .neg (rel (.slot 0))
def family : E := .arr (.number (.slot 0)) raw
def roleAt (depth i : Nat) : Role := Full.Lift.localRole (List.replicate depth 0) i

def typed {k : Nat} {F : Frame} {r : Role} (root : Read F r (neg (.all 0 family))) : Full.ITree k F := by
  let n := bound (bracket F)
  let x := E.p 0 n
  let g := E.number x
  let a := E.neg (rel x)
  let b := rel x
  let e := E.eq (.succ x) .zero
  let z := E.number .zero
  let y := E.number (.succ x)
  let c := E.conj g (.neg a)
  let d := E.conj z e
  refine .fresh 0 family n (roleAt 0 0) root (Nat.le_refl _) ?_
  change Full.ITree k (⟨roleAt 0 0,neg (.neg c)⟩::F)
  exact .notF c (roleAt 1 0) ⟨0,rfl⟩
    (.andT g (.neg a) (roleAt 2 0) (roleAt 2 1) ⟨0,rfl⟩
      (.notT a (roleAt 3 0) ⟨1,rfl⟩
        (.notF b (roleAt 4 0) ⟨0,rfl⟩
          (.andT y d (roleAt 5 0) (roleAt 5 1) ⟨0,rfl⟩
            (.andT z e (roleAt 6 0) (roleAt 6 1) ⟨1,rfl⟩
              (.impossible x (.hyp (.succ x) .zero ⟨1,rfl⟩)))))))

theorem erases {k : Nat} {F : Frame} {r : Role} (root : Read F r (neg (.all 0 family))) :
    (typed (k:=k) root).erase =
      StockLogicalBase.embed (StockPALeavesSymbolicThree.succNe (bracket F)) := rfl

def readAtWord (slot key : Nat) (pol : Nat) (e : E) : Nat :=
  nodeCode 20 [slot,key,nodeCode pol [termWord e]]

def bodyWord (n : Nat) : Nat :=
  let x := E.p 0 n
  let g := E.number x
  let a := E.neg (rel x)
  let b := rel x
  let e := E.eq (.succ x) .zero
  let z := E.number .zero
  let y := E.number (.succ x)
  let c := E.conj g (.neg a)
  let d := E.conj z e
  let R := fun depth i => roleWord (roleAt depth i)
  let L := nodeCode 42 [termWord (.succ x),termWord .zero,readAtWord 1 (R 6 1) 17 e]
  let F := nodeCode 93 [termWord x,L]
  let F := nodeCode 96 [termWord z,termWord e,R 6 0,R 6 1,readAtWord 1 (R 5 1) 17 d,F]
  let F := nodeCode 96 [termWord y,termWord d,R 5 0,R 5 1,readAtWord 0 (R 4 0) 17 b,F]
  let F := nodeCode 95 [termWord b,R 4 0,readAtWord 0 (R 3 0) 18 (.neg b),F]
  let F := nodeCode 94 [termWord a,R 3 0,readAtWord 1 (R 2 1) 17 (.neg a),F]
  let F := nodeCode 96 [termWord g,termWord (.neg a),R 2 0,R 2 1,readAtWord 0 (R 1 0) 17 c,F]
  nodeCode 95 [termWord c,R 1 0,readAtWord 0 (R 0 0) 18 (.neg c),F]

def numeric (frame rootKey slot n : Nat) : Nat :=
  nodeCode 39 [frame,nodeCode 99
    [0,termWord family,n,roleWord (roleAt 0 0),readAtWord slot rootKey 18 (.all 0 family),bodyWord n]]

theorem exact {R : Root} {k : Nat} {F : Frame} {r : Role}
    (root : Read F r (neg (.all 0 family))) (W : ArenaWords R k) :
    numeric (frameWord F) (roleWord r) root.slot (bound (bracket F)) =
      codeWord W (.ready (typed root)) := rfl

/-- The encoded frame and exact original role/slot take precedence over
canonical source prints. This theorem is only for a root read already
tied to its source owner. -/
theorem retained {R : Root} {path : Site} (s : Sealed R path) {F : Frame} {r : Role}
    (root : Read F r (neg (.all 0 family))) (roof : bracket F = s.request.target)
    (rule : s.request.rule = .pa .succNeZero) (hk : 1 < s.request.context.length)
    (W : ArenaWords R s.request.context.length) :
    StockRetainedTheory.constructRetained s =
      some ⟨s.request,(typed (k:=s.request.context.length) root).erase⟩ ∧
    numeric (frameWord F) (roleWord r) root.slot (bound (bracket F)) =
      codeWord W (.ready (typed root)) := by
  have a := (StockRetainedSuccNeQuote.selectedAccepted s hk rule).1
  refine ⟨?_,exact root W⟩
  rw [erases,roof]
  exact a

#print axioms typed
#print axioms exact
#print axioms retained
end StockIndexedSuccNeEmitter
