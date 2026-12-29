import SourceProofTransport.Source.StockEqSubstRealClass

/-! Private unrun symbolic proof of the actual Stock induction leaf for
phi(i)=R(i). No external numeral or finite unroll. -/
namespace StockIndMemberSymbolic
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF impT rightF leftT natOuter testBody invMatrix
  stepBody numberFrom numberZero)
open StockPALeavesSymbolicSix (stepRaw)

/-- A bare typed Eq(a,b) is not +Rel_N(a,b). Use actual +N(a) for
both numerical premises, retaining the independently oriented line. -/
def linkedRel (a b : E) (d : Line) (C : Br) : Tree :=
  let na := E.number a
  let nb := E.number b
  let e := E.eq a b
  .andF na (.conj nb e) (StockCanonicalSpec.identity na (neg na :: C))
    (.andF nb e (numberFrom (neg nb :: neg (.conj nb e) :: C) a b d)
      (.clashE d))

def moveMember (R a b : E) (d : Line) (C : Br) : Tree :=
  StockEqSubstRealClass.forward .nat R a b C (linkedRel a b d)

def wBody (R : E) : E := .conj (E.number (.slot 0)) (.ap (R.up 0) (.slot 0))
def oldStepBody (R : E) : E :=
  E.arr (E.number (.slot 0))
    (E.arr (.ap (R.up 0) (.slot 0)) (.ap (R.up 0) (.succ (.slot 0))))

/-- One selected signed direction of the negative Inv(W) branch. -/
def invDir (R a b : E) (d : Line) (C : Br) : Tree :=
  let body := wBody R
  let W := E.abs 0 body
  let wa := E.ap W a
  let wb := E.ap W b
  let na := E.number a
  let nb := E.number b
  let pa := E.ap R a
  let pb := E.ap R b
  let G := rightF wa wb C
  let F := [neg (.conj nb pb),pos na,pos pa,pos (.conj na pa)] ++ G
  impF wa wb (.betaT 0 body a (.andT na pa
    (.betaF 0 body b (.andF nb pb
      (numberFrom (neg nb :: F) a b d)
      (moveMember R a b d (neg pb :: F))))))

def invProof (R : E) (C : Br) : Tree :=
  let W := E.abs 0 (wBody R)
  let m := invMatrix W
  let n := bound C
  let a := E.p 0 n
  let m' := E.plug a 1 m
  let D := neg (.all 0 m') :: C
  let j := bound D
  let b := E.p 0 j
  let f := E.arr (.ap W a) (.ap W b)
  let g := E.arr (.ap W b) (.ap W a)
  let e := E.eq a b
  let I := E.conj f g
  let F := rightF e I (neg (E.arr e I) :: D)
  .fresh 0 (.all 0 m) n (.fresh 0 m' j
    (impF e I (.andF f g
      (invDir R a b (.hyp a b) (neg f :: F))
      (invDir R b a (.sym (.hyp a b)) (neg g :: F)))))

def useOldStep (R a : E) (C : Br) : Tree :=
  let n := E.number a
  let p := E.ap R a
  let q := E.ap R (.succ a)
  let D := pos (E.arr n (E.arr p q)) :: C
  let g := StockCanonicalSpec.identity n (leftT n (E.arr p q) D)
  .allT 0 (oldStepBody R) a (impT n (E.arr p q) g
    (impT p q (.clash R a) (.clash R (.succ a))))

def indProof (R : E) (C : Br) : Tree :=
  let body := wBody R
  let W := E.abs 0 body
  let z := E.ap W .zero
  let G := neg (stepBody W) :: C
  let j := bound G
  let a := E.p 0 j
  let wa := E.ap W a
  let waS := E.ap W (.succ a)
  let n := E.number a
  let p := E.ap R a
  let ns := E.number (.succ a)
  let ps := E.ap R (.succ a)
  let F := [neg (.conj ns ps),pos n,pos p,pos (.conj n p)] ++
    rightF wa waS (neg (E.arr wa waS) :: G)
  let doneZ := numberZero
    (neg (E.number .zero) :: neg (.conj (E.number .zero) (.ap R .zero)) :: neg z :: C)
  let doneN := StockScopedNumber.number (StockScopedNumber.openNat names a)
    (.succ (.var 0)) (neg ns :: F)
  .andF z (stepBody W)
    (.betaF 0 body .zero (.andF (E.number .zero) (.ap R .zero) doneZ (.clash R .zero)))
    (.fresh 0 (stepRaw W) j
      (impF wa waS (.betaT 0 body a (.andT n p (.betaF 0 body (.succ a)
        (.andF ns ps doneN (useOldStep R a (neg ps :: F))))))))

def kit (R : E) (C : Br) : Tree :=
  let wx := wBody R
  let W := E.abs 0 wx
  let z := E.ap R .zero
  let raw := E.ap (R.up 0) (.slot 0)
  let out := E.all 0 (E.arr (E.number (.slot 0)) raw)
  let step := E.all 0 (oldStepBody R)
  let D := rightF z (E.arr step out) C
  let F := rightF step out D
  let i := E.invariant W
  let j := E.induct W
  let G := E.conj i j
  impF z (E.arr step out) (impF step out (natOuter F raw (fun a H =>
    let m := E.ap W a
    let B := leftT G m (pos (E.arr G m) :: H)
    let guard := Tree.andF i j (invProof R (neg i :: B)) (indProof R (neg j :: B))
    let main := Tree.betaT 0 wx a (.andT (E.number a) (.ap R a) (.clash R a))
    .allT 1 (testBody a) W (impT G m guard main))))

namespace Smoke

def c : Ctx := [0,1]
def R : E := names .real 0
def phi : Fm := .memN (.var 0) 0
def source : Pf := .ind phi
def q : Seq := ⟨[],[indFormula phi]⟩
def C : Br := translate c q
#guard infer c source == some q
#guard (kit R C).audit 2 C
#guard StockPALeavesSymbolicThree.tally (kit R C) == (578,19)

def noOwner : Br := [neg (form names (indFormula phi))]
#guard !((kit R noOwner).audit 2 noOwner)

end Smoke
end StockIndMemberSymbolic
