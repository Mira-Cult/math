import StockD4CodeHeader

/-! Finite typed Rich expression checker. Object sort s is coded by s+2,
formula by 1, and failure by 0. De Bruijn lookup is positional in the actual
enclosing binder context. Requests carry that context under abs/all; an
opaque printed object label or first match is never a substitute. The
primitive recursive machine walks a stack of exact lower syntax requests. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4TermSort
open Bridge Code StockSponsor.PRA
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR headPR lookupPR)
open StockD4CodeHeader (lt)
variable {M : Type} [Ops M] [Model M]

def expect {k : Nat} (w C K : PR k) : PR k := pair w (pair C K)
def obj {k : Nat} (s : PR k) : PR k := inc (inc s)
def fm {k : Nat} : PR k := inc .zero
def number {k : Nat} : PR k := obj .zero
def accept {k : Nat} (todo : PR k) : PR k := pair (inc .zero) todo
def fail {k : Nat} : PR k := pair .zero .zero

def headKind (e C : PR 1) : PR 1 :=
  let lk := two lookupPR (field e 1) C
  matchTag e 0 (obj (field e 1))
    (matchTag e 1 (chooseZero lk .zero (inc lk))
    (matchTag e 2 number (matchTag e 3 number (matchTag e 4 number (matchTag e 5 number
    (matchTag e 6 (obj (inc (field e 1))) .zero))))))

def expandRequest : PR 1 :=
  let req := PR.proj 0
  let e := one first req
  let rest := one second req
  let C := one first rest
  let K := one second rest
  let a := field e 1
  let b := field e 2
  let cap := fun hd shape children =>
    chooseZero (pAnd (pEq e shape) (pEq K hd)) fail (accept children)
  let nullary := fun n hd => cap hd (pNode0 n) .zero
  let unary := fun n hd hk => cap hd (pNode1 n a) (pushPR (expect a C hk) .zero)
  let binary := fun n hd hk => cap hd (pNode2 n a b)
    (pushPR (expect a C hk) (pushPR (expect b C hk) .zero))
  let binder := fun n hd => cap hd (pNode2 n a b)
    (pushPR (expect b (pushPR a C) fm) .zero)
  let xK := headKind b C
  let appl := chooseZero (lt fm xK) fail (cap fm (pNode2 9 a b)
    (pushPR (expect a C (inc xK)) (pushPR (expect b C xK) .zero)))
  let found := two lookupPR a C
  let slot := chooseZero found fail (cap (inc found) (pNode1 1 a) .zero)
  matchTag e 0 (cap (obj a) (pNode2 0 a b) .zero)
    (matchTag e 1 slot (matchTag e 2 (nullary 2 number) (matchTag e 3 (unary 3 number number)
    (matchTag e 4 (binary 4 number number) (matchTag e 5 (binary 5 number number)
    (matchTag e 6 (binder 6 (obj (inc a))) (matchTag e 7 (nullary 7 fm)
    (matchTag e 8 (binary 8 fm number) (matchTag e 9 appl (matchTag e 10 (unary 10 fm fm)
    (matchTag e 11 (binary 11 fm fm) (matchTag e 12 (binder 12 fm) fail))))))))))))

def walk : PR 1 :=
  let state := PR.proj 0
  let todo := one second state
  let answer := one expandRequest (one pred (one headPR todo))
  let remain := one tailPR todo
  chooseZero (one first state) state
    (chooseZero todo state
      (chooseZero (one first answer) fail
        (accept (two StockRawAppend.appPR (one second answer) remain))))

def powTwo : PR 1 := .recN (inc .zero) (add (.proj 0) (.proj 0))
def budget {k : Nat} (word : PR k) : PR k := one powTwo (inc word)
def initial {k : Nat} (word K : PR k) : PR k := accept (pushPR (expect word .zero K) .zero)
def verifySort : PR 2 :=
  let s := PR.proj 0
  let w := PR.proj 1
  let finish := two (iterate walk) (budget w) (initial w (obj s))
  pAnd (one first finish) (pEq (one second finish) .zero)

#print axioms verifySort
end Aperture.PRA.StockD4TermSort
