import GradedClocks.Internal.ApertureWideMap

/-! Parameterized transition macros. At the current input each gives
exactly the old instruction, using the register's actual width. -/
namespace Aperture.Graded.Wide
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code (E unary one two left right pair hd tl inc pred constant consCode
  chooseZero eqIf neg sub remainder fifth revStep revMap mapCode iterate loop
  liveTest advance compareWords ltIf runOne runPair runTwo runChoose runInc
  runHd runTl runLt runConstant runIterate constEq varEq pairEq leftEq rightEq
  consEq tlEq hdEq incEq zeroEq ifEq predEq)
open Aperture.Graded.Code (V frame make makeGuard link box pool readPool
  prepend ret push guardedCall closureCall tag args block signal pin gapCode liftCode
  transportCode instr stack state retEq pushEq makeEq applyTwo)

def buildCode (d : E) (x k a p l : E) :=
  let q := one pred p
  let t := two remainder a (constant 5)
  chooseZero p (readPool l (two remainder a (left l)) k)
    (chooseZero t (readPool l (two remainder (one fifth a) (left l)) k)
      (eqIf t (constant 1) (ret (protect d (make 4 (pair q l))) k)
       (eqIf t (constant 2) (ret x (Code.push 1 (pair q l) (Code.push 2 (pair q l) k)))
        (eqIf t (constant 3)
          (ret x (Code.push 1 (pair q l) (Code.push 5 (constant 0)
            (Code.push 7 (pair d (pair (constant 0) (constant 0))) k))))
          (ret x (Code.push 1 (pair q l) (Code.push 5 (constant 0)
            (Code.push 6 (pair d (pair (constant (link (gap 1))) (constant 1))) k))))))))

theorem buildCodeSpec (d : E) (x k a p l : E) (s : Nat) :
    unary (buildCode d x k a p l) s =
    unary (Code.buildCode (unary d s) x k a p l) s := by
  simp only [buildCode,Code.buildCode,zeroEq,ifEq,retEq,pushEq,pairEq,protectSpec,constEq]

def arrowCall (d : E) (x k data : E) :=
  let u := left data
  let v := left (right data)
  let z := left (right (right data))
  let r := left (right (right (right data)))
  let g := right (right (right (right data)))
  ret x (Code.push 7 (pair u (pair z (neg r)))
    (Code.push 3 (protect d g) (Code.push 7 (pair v (pair z r)) k)))

theorem arrowCallSpec (d : E) (x k data : E) (s : Nat) :
    unary (arrowCall d x k data) s =
    unary (Code.arrowCall (unary d s) x k data) s := by
  simp only [arrowCall,Code.arrowCall,retEq,pushEq,protectSpec]

def callCode (d : E) (x k f : E) :=
  let t := tag f
  let u := args f
  eqIf t (constant 9) (guardedCall x k u)
    (eqIf t (constant 4) (closureCall x k u)
      (eqIf t (constant 5) (arrowCall d x k u)
        (chooseZero t (ret (protect d (signal x)) k)
          (eqIf t (constant 7) (ret (protect d (make 8 (pair (left u) x))) k)
            (eqIf t (constant 8) (ret x (Code.push 8 u k)) block)))))

theorem callCodeSpec (d : E) (x k f : E) (s : Nat) :
    unary (callCode d x k f) s =
    unary (Code.callCode (unary d s) x k f) s := by
  simp only [callCode,Code.callCode,ifEq,zeroEq,retEq,protectSpec,arrowCallSpec]

def openingCode (d : E) (x k : E) :=
  let t := tag x
  let u := args x
  let n := left u
  let data := right u
  let z := left data
  let r := left (right data)
  let g := right (right data)
  eqIf t (constant 9)
    (chooseZero n block (ret g (Code.push 4 (constant 0)
      (Code.push 6 (pair (one pred n) (pair (liftCode (constant 0) z) r)) k))))
    (eqIf t (constant 4)
      (ret x (Code.push 1 (pair n (movePool d data)) k))
      (eqIf t (constant 6)
        (ret (protect d g) (Code.push 4 (constant 0) (Code.push 7 (pair n (pair (inc z) r)) k)))
        (eqIf t (constant 7)
          (chooseZero data block (ret (protect d (make 7 (pair n (constant 0)))) k))
          block)))

theorem openingCodeSpec (d : E) (x k : E) (s : Nat) :
    unary (openingCode d x k) s =
    unary (Code.openingCode (unary d s) x k) s := by
  simp only [openingCode,Code.openingCode,ifEq,zeroEq,retEq,pushEq,pairEq,moveSpec,protectSpec]

def observeCode (d : E) (x k : E) :=
  let u := right (protect d x)
  let f := right (tl u)
  chooseZero u block (chooseZero (hd u) (chooseZero (left (tl u))
    (eqIf (tag f) (constant 1) (ret x (constant 0))
      (eqIf (tag f) (constant 2) (ret x (Code.push 10 (args f) k)) block))
    block) block)

theorem observeCodeSpec (d : E) (x k : E) (s : Nat) :
    unary (observeCode d x k) s =
    unary (Code.observeCode (unary d s) x k) s := by
  simp only [observeCode,Code.observeCode,zeroEq,ifEq,retEq,pushEq,tag,args,leftEq,rightEq,tlEq,hdEq,protectSpec]

def send (d : E) (c : E) (x k z : E) :=
  let g := makeGuard d (pin c z) (constant 1) x
  let data := consCode c (pair z g)
  ret (protect d (make 3 data data)) k

theorem sendSpec (d : E) (c : E) (x k z : E) (s : Nat) :
    unary (send d c x k z) s =
    unary (Code.send (unary d s) c x k z) s := by
  simp only [send,Code.send,retEq,protectSpec,Code.protectEq,makeEq,consEq,pairEq,makeGuard,constEq]


theorem pinFrame (d c z u : E) (s : Nat) :
    unary (makeGuard d (pin c z) (constant 0) u) s =
      frame 9 (encode (unary d s) (encode (unary (pin c z) s) (encode 0 (unary u s))))
        (Code.shifted (Code.pinAt (unary c s) (unary z s)) false (decode (unary u s)).2) := by
  rw [makeGuard,makeEq,Code.shiftExact (Code.pinEq c z s) (b := false) (constEq 0 s)]
  simp only [pairEq,rightEq,constEq]

def keepPayload (d : E) (c : E) (z k u : E) :=
  eqIf (tag u) (constant 1) block
    (eqIf (tag u) (constant 2) block
      (ret (makeGuard d (pin c z) (constant 0) u) k))

def receive (d : E) (c : E) (x k z : E) :=
  let a := right (protect d x)
  chooseZero a block (eqIf (hd a) c
    (eqIf (left (tl a)) z (keepPayload d c z k (right (tl a))) block) block)

theorem receiveSpec (d : E) (c : E) (x k z : E) (s : Nat) :
    unary (receive d c x k z) s =
    unary (Code.receive (unary d s) c x k z) s := by
  simp only [receive,Code.receive,keepPayload,Code.keepPayload,ifEq,zeroEq,retEq,pinFrame,constEq,tag,
    rightEq,leftEq,tlEq,hdEq,protectSpec]

def hitCode (d : E) (c x k z r : E) :=
  let go := chooseZero r (receive d c x k z) (send d c x k z)
  chooseZero c go (chooseZero z block go)

theorem hitCodeSpec (d : E) (c x k z r : E) (s : Nat) :
    unary (hitCode d c x k z r) s =
    unary (Code.hitCode (unary d s) c x k z r) s := by
  simp only [hitCode,Code.hitCode,zeroEq,receiveSpec,sendSpec]

def wireCode (g : Nat) (d : E) (x k w z r a : E) :=
  let u := one pred w
  let data := pair z (pair r x)
  let sendHit (j : E) := hitCode d (two remainder j (constant (g+1))) x k z r
  chooseZero a (ret (makeGuard d (gapCode z) (neg r) x) k)
    (chooseZero w (sendHit (one pred a))
      (eqIf a (constant 1) (ret (protect d (make 5 (pair u (pair u data)))) k)
        (eqIf a (constant 2) (ret (protect d (make 6 (pair u data))) k)
          (sendHit (sub a (constant 3))))))

theorem wireCodeSpec (g : Nat) (d : E) (x k w z r a : E) (s : Nat) :
    unary (wireCode g d x k w z r a) s =
    unary (Code.wireCode g (unary d s) x k w z r a) s := by
  simp only [wireCode,Code.wireCode,zeroEq,retEq,ifEq,makeGuard,makeEq,pairEq,constEq,protectSpec,hitCodeSpec]

def launchCode (d : E) (x k a : E) :=
  let initial := prepend (protect d (constant (box .dot))) (constant (pool []))
  ret x (Code.push 1 (pair a initial) (Code.push 9 (constant 0) k))

theorem launchCodeSpec (d : E) (x k a : E) (s : Nat) :
    unary (launchCode d x k a) s =
    unary (Code.launchCode (unary d s) x k a) s := by
  simp only [launchCode,Code.launchCode,retEq,pushEq,pairEq,prepend,consEq,protectSpec]

def continueCode (d : E) (x k u : E) :=
  ret x (Code.push 1 u (Code.push 3 (protect d x) k))

theorem continueCodeSpec (d : E) (x k u : E) (s : Nat) :
    unary (continueCode d x k u) s =
    unary (Code.continueCode (unary d s) x k u) s := by
  simp only [continueCode,Code.continueCode,retEq,pushEq,protectSpec]

def openCode (d : E) (x k : E) := ret (protect d x) (Code.push 4 (constant 0) k)

theorem openCodeSpec (d : E) (x k : E) (s : Nat) :
    unary (openCode d x k) s =
    unary (Code.openCode (unary d s) x k) s := by
  simp only [openCode,Code.openCode,retEq,protectSpec]

def loopCode (d : E) (x k u : E) :=
  chooseZero (left u) (ret x k)
    (ret x (Code.push 3 (protect d (right u)) (Code.push 8 (pair (one pred (left u)) (right u)) k)))

theorem loopCodeSpec (d : E) (x k u : E) (s : Nat) :
    unary (loopCode d x k u) s =
    unary (Code.loopCode (unary d s) x k u) s := by
  simp only [loopCode,Code.loopCode,zeroEq,retEq,pushEq,protectSpec]

def askCode (d : E) (k f a : E) :=
  ret (protect d (make 7 (pair a (constant 1))))
    (Code.push 3 (protect d f) (Code.push 9 (constant 0) k))

theorem askCodeSpec (d : E) (k f a : E) (s : Nat) :
    unary (askCode d k f a) s =
    unary (Code.askCode (unary d s) k f a) s := by
  simp only [askCode,Code.askCode,retEq,pushEq,protectSpec]

def dispatch (g : Nat) (d : E) (x k op a : E) :=
  let t := left op
  let u := right op
  eqIf t (constant 0) (launchCode d x k a)
    (eqIf t (constant 1) (buildCode d x k a (left u) (right u))
    (eqIf t (constant 2) (continueCode d x k u)
    (eqIf t (constant 3) (callCode d x k u)
    (eqIf t (constant 4) (openingCode d x k)
    (eqIf t (constant 5) (openCode d x k)
    (eqIf t (constant 6) (transportCode x k u)
    (eqIf t (constant 7) (wireCode g d x k (left u) (left (right u)) (right (right u)) a)
    (eqIf t (constant 8) (loopCode d x k u)
    (eqIf t (constant 9) (observeCode d x k)
      (askCode d k u a))))))))))

theorem dispatchSpec (g : Nat) (d : E) (x k op a : E) (s : Nat) :
    unary (dispatch g d x k op a) s =
    unary (Code.dispatch g (unary d s) x k op a) s := by
  simp only [dispatch,Code.dispatch,ifEq,launchCodeSpec,buildCodeSpec,continueCodeSpec,
    callCodeSpec,openingCodeSpec,openCodeSpec,wireCodeSpec,loopCodeSpec,observeCodeSpec,askCodeSpec]

end Aperture.Graded.Wide
