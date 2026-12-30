import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRZig
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockReadyAll StockIndexedUnifiedPRArithmetic
open StockReadyMath (Zig rootBeta)
open StockIndexedUnifiedPRScaffold (vec nodeCode valuePR valueExact)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (zigWord)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact)
open StockIndexedUnifiedPRScaffold (run4)

structure Edge where
  back : Bool
  src : E
  dst : E

def Edge.turn (a : Edge) : Edge := ⟨!a.back,a.dst,a.src⟩

def Edge.word (a : Edge) : Nat :=
  nodeCode (if a.back then 1 else 0) [termWord a.src,termWord a.dst]

def Edge.prefix (a : Edge) (suffix : Nat) : Nat :=
  nodeCode (if a.back then 56 else 55) [termWord a.src,suffix]

def trace {x y : E} {n : Nat} : Zig rootBeta x y n → List Edge
  | .nil _ => []
  | .forth (x:=x) (y:=y) _ p => ⟨false,x,y⟩ :: trace p
  | .back (x:=x) (y:=y) _ p => ⟨true,x,y⟩ :: trace p

theorem traceAppend {x y z : E} {m n : Nat}
    (p : Zig rootBeta x y m) (q : Zig rootBeta y z n) :
    trace (appendZig p q) = trace p ++ trace q := by
  induction p <;> simp_all [trace,appendZig]

theorem traceDegreeCast {x y : E} {m n : Nat} (e : m = n) (p : Zig rootBeta x y m) :
    trace (e ▸ p) = trace p := by cases e; rfl

theorem traceReverse {x y : E} {n : Nat} (p : Zig rootBeta x y n) :
    trace (reverseZig p) = (trace p).reverse.map Edge.turn := by
  induction p with
  | nil => rfl
  | forth h p ih =>
    simp [reverseZig,traceDegreeCast,traceAppend,trace,ih,Edge.turn]
  | back h p ih =>
    simp [reverseZig,traceDegreeCast,traceAppend,trace,ih,Edge.turn]

theorem traceWord {x y : E} {n : Nat} (p : Zig rootBeta x y n) :
    (trace p).foldr Edge.prefix (nodeCode 54 [termWord y]) = zigWord p := by
  induction p <;> simp_all [trace,Edge.prefix,zigWord]

def digit {n : Nat} (turn edge tail : PR n) : PR n :=
  let s := field edge 1
  let d := field edge 2
  let z := chooseZero turn s d
  matchTag edge 0
    (chooseZero turn (node2 55 z tail) (node2 56 z tail))
    (chooseZero turn (node2 56 z tail) (node2 55 z tail))

theorem digitExact {n : Nat} (flip : Bool) (a : Edge) (tail : Nat)
    (t w b : PR n) (args : Fin n → Nat) (ht : t.eval args = flip.toNat)
    (hw : w.eval args = a.word) (hb : b.eval args = tail) :
    (digit t w b).eval args = (if flip then a.turn else a).prefix tail := by
  rcases a with ⟨back,src,dst⟩
  cases flip <;> cases back <;>
    simp [digit,matchTagRun,runChoose,fieldRun,ht,hw,hb,Edge.word,Edge.turn,Edge.prefix,
      inspectNode,node2Exact]

/-- The same inner step for both directions. The extra width is kept
constant while the recursion variable counts emitted edges. -/
def zigFoldSized : PR 5 := .recN (.proj 3)
  (digit (.proj 3) (valuePR (chooseZero (.proj 3) (sub (.proj 2) (inc (.proj 1))) (.proj 1)) (.proj 4)) (.proj 0))

def runFold (fuel len : Nat) (flip : Bool) (edges result : Nat) : Nat :=
  StockIndexedUnifiedPRScope.run5 zigFoldSized fuel len flip.toNat edges result

theorem foldForward (xs : List Edge) (seed i : Nat) (room : i ≤ xs.length) :
    runFold i xs.length false (vec (xs.map Edge.word)) seed =
      (xs.drop (xs.length-i)).foldr Edge.prefix seed := by
  induction i with
  | zero =>
    change seed = _
    simp [List.drop_eq_nil_of_le (Nat.le_refl xs.length)]
  | succ i ih =>
    let j := xs.length-(i+1)
    have inRange : j < xs.length := by omega
    have rest : j+1 = xs.length-i := by omega
    let table := vec (xs.map Edge.word)
    let loop := runFold i xs.length false table seed
    let args := cons loop (cons i (cons xs.length (cons 0 (cons table (cons seed Fin.elim0)))))
    let index : PR 6 := chooseZero (.proj 3) (sub (.proj 2) (inc (.proj 1))) (.proj 1)
    change (digit (.proj 3) (valuePR index (.proj 4)) (.proj 0)).eval args = _
    have arg : (valuePR index (.proj 4)).eval args = xs[j].word := by
      rw [valueExact _ _ _ (xs.map Edge.word) rfl]
      dsimp only [index]
      rw [runChoose]
      rw [show (PR.proj (3 : Fin 6)).eval args = 0 from rfl,ite_eq_left rfl,runSub,runInc]
      change ((xs.map Edge.word)[j]?).getD 0 = _
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange]
      rfl
    rw [digitExact false xs[j] loop _ _ _ args rfl arg rfl]
    change xs[j].prefix loop = _
    change xs[j].prefix (runFold i xs.length false table seed) = _
    rw [ih (by omega)]
    change _ = (xs.drop j).foldr Edge.prefix seed
    rw [List.drop_eq_getElem_cons inRange,List.foldr_cons,rest]

theorem foldBackward (xs : List Edge) (seed i : Nat) (room : i ≤ xs.length) :
    runFold i xs.length true (vec (xs.map Edge.word)) seed =
      ((xs.take i).reverse.map Edge.turn).foldr Edge.prefix seed := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have inRange : i < xs.length := by omega
    let table := vec (xs.map Edge.word)
    let loop := runFold i xs.length true table seed
    let args := cons loop (cons i (cons xs.length (cons 1 (cons table (cons seed Fin.elim0)))))
    let index : PR 6 := chooseZero (.proj 3) (sub (.proj 2) (inc (.proj 1))) (.proj 1)
    change (digit (.proj 3) (valuePR index (.proj 4)) (.proj 0)).eval args = _
    have arg : (valuePR index (.proj 4)).eval args = xs[i].word := by
      rw [valueExact _ _ _ (xs.map Edge.word) rfl]
      dsimp only [index]
      rw [runChoose]
      rw [show (PR.proj (3 : Fin 6)).eval args = 1 from rfl,ite_eq_right (by decide)]
      change ((xs.map Edge.word)[i]?).getD 0 = _
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange]
      rfl
    rw [digitExact true xs[i] loop _ _ _ args rfl arg rfl]
    change xs[i].turn.prefix (runFold i xs.length true table seed) = _
    rw [ih (by omega),List.take_succ_eq_append_getElem inRange]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.map_cons,List.singleton_append,List.foldr_cons]

def runPath (p : List Edge) (flip : Bool) (base : Nat) : Nat :=
  runFold p.length p.length flip (vec (p.map Edge.word)) base

theorem forwardPath (xs : List Edge) (seed : Nat) :
  runPath xs false seed = xs.foldr Edge.prefix seed := by
  rw [runPath,foldForward _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero]

theorem backwardPath (xs : List Edge) (seed : Nat) :
  runPath xs true seed = (xs.reverse.map Edge.turn).foldr Edge.prefix seed := by
  rw [runPath,foldBackward _ _ _ (Nat.le_refl _),List.take_length]

theorem composedZig {a b c d : E} {l m n : Nat}
    (p : Zig rootBeta a b l) (q : Zig rootBeta b c m) (r : Zig rootBeta d c n) :
    runPath (trace p) false (runPath (trace q) false (runPath (trace r) true (nodeCode 54 [termWord d]))) =
      zigWord (appendZig (appendZig p q) (reverseZig r)) := by
  rw [← traceWord,traceAppend,traceAppend,traceReverse,List.foldr_append,List.foldr_append,
    forwardPath,forwardPath,backwardPath]

theorem inverseComposedZig {a b c d : E} {l m n : Nat}
    (p : Zig rootBeta a b l) (q : Zig rootBeta b c m) (r : Zig rootBeta d c n) :
    runPath (trace r) false (runPath (trace q) true (runPath (trace p) true (nodeCode 54 [termWord a]))) =
      zigWord (reverseZig (appendZig (appendZig p q) (reverseZig r))) := by
  rw [← traceWord,traceReverse,traceAppend,traceAppend,traceReverse,
    List.reverse_append,List.reverse_append,List.map_append,List.foldr_append,
    List.map_append,List.foldr_append,forwardPath,backwardPath,backwardPath]
  simp [List.map_map,Function.comp_def,Edge.turn]

#print axioms composedZig
#print axioms inverseComposedZig
end StockIndexedUnifiedPRZig
