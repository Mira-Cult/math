import GradedClocks.Internal.ApertureWord
import GradedClocks.Internal.ApertureOnline

namespace Aperture.Pure.Online
open Bridge Batch Code KB Cache

-- Length paired with the newest-first prefix, so extension is a cons.
def saved (p : List Nat) := encode p.length (pack p.reverse)
def lenOf (w : PR 2) := one first w
def dataOf (w : PR 2) := one second w
def deficit : PR 2 := Code.sub (inc (.proj 0)) (lenOf (.proj 1))
def snoc : PR 2 := pair (inc (lenOf (.proj 0))) (inc (pair (.proj 1) (dataOf (.proj 0))))
def element (i w : PR 2) :=
  ltIf i (lenOf w)
    (hd (two (iterate tails) (Code.sub (lenOf w) (inc i)) (dataOf w))) .zero
def fetch : PR 2 := element (.proj 0) (.proj 1)

-- Zero selects abort. One selects the continuation at the new state.
def validBit (e : PR 2) : PR 2 :=
  let n := lenOf (.proj 0)
  let last := element (one pred n) (.proj 0)
  chooseZero n (inc .zero) (eqIf (two e (.proj 1) last) (inc .zero) (inc .zero) .zero)

theorem lenOK (w : PR 2) (xs) (p) (h : w.eval xs = saved p) :
    (lenOf w).eval xs = p.length := by rw [lenOf,runOne,runFirst,h,saved,decoded]

theorem dataOK (w : PR 2) (xs) (p) (h : w.eval xs = saved p) :
    (dataOf w).eval xs = pack p.reverse := by rw [dataOf,runOne,runSecond,h,saved,decoded]

theorem deficitOK (p i) : test deficit i (saved p) = i+1-p.length := by
  unfold test deficit
  rw [runSub,runInc,lenOK _ _ p rfl]; rfl

theorem snocOK (p y) : test snoc (saved p) y = saved (p ++ [y]) := by
  unfold test snoc
  rw [runPair,runInc,runInc,runPair,lenOK _ _ p rfl,dataOK _ _ p rfl]
  simp only [saved,List.length_append,List.length_cons,List.length_nil,List.reverse_append]
  rfl

theorem headOK (l : Word) : (decode (pack l - 1)).1 = lookup l 0 := by
  cases l <;> simp [lookup,pack,decoded,decode]

theorem elementOK (i w : PR 2) (xs p) (h : w.eval xs = saved p) :
    (element i w).eval xs = lookup p (i.eval xs) := by
  rw [element,runLt,lenOK _ _ p h,runHd,runTwo,runSub,runInc,lenOK _ _ p h,
    dataOK _ _ p h,dropCode,headOK]
  split
  · rename_i lt
    have r := List.getElem?_reverse' (l := p) (i := p.length-(i.eval xs+1)) (j := i.eval xs)
      (by omega)
    simp [lookup,List.getElem?_drop,r]
  · rename_i ge
    simp [lookup,List.getElem?_eq_none (Nat.le_of_not_gt ge),PR.eval]

theorem fetchOK (p i) : test fetch i (saved p) = lookup p i := by
  unfold test fetch
  rw [elementOK _ _ _ p rfl]; rfl

theorem validOK (e : PR 2) (p y) :
    test (validBit e) (saved p) y = if ok (test e) p y then 1 else 0 := by
  unfold test validBit
  rw [runChoose,runEq,runTwo,elementOK _ _ _ p rfl,runOne,runPred,lenOK _ _ p rfl]
  change (if p.length = 0 then 1 else if test e y (lookup p (p.length-1)) = 1 then 1 else 0) = _
  unfold ok
  unfold test
  by_cases a : p.length = 0 <;> simp [a]

end Aperture.Pure.Online
