import SourceProofTransport.Source.StockPALeavesSymbolicSix

/-! Private unrun syntax-directed Number, Nat EqRefl and the Nat
membership-atom case of EqSubst. No semantic evaluation or Raw execution. -/
namespace StockScopedNumber
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody stepBody)
open StockPALeavesSymbolicSix (Program base shift scale fromOldNumber rightT)

def program (ν : Names) (t : NumTm) : Program :=
  match t with
  | .var i => fromOldNumber (ν .nat i)
  | .zero => fun q C done => q.start C done
  | .succ a => fun q C done =>
      program ν a q C (fun D => q.step (num ν a) D done)
  | .add a b => fun q C done =>
      program ν b (shift q (num ν a) (program ν a q)) C done
  | .mul a b => fun q C done =>
      program ν b (scale q (num ν a) (program ν a)) C done
termination_by structural t

def number (ν : Names) (t : NumTm) (C : Br) : Tree :=
  let v := num ν t
  let n := bound C
  let w := E.p 1 n
  let i := E.invariant w
  let j := E.induct w
  let G := E.conj i j
  let z := E.ap w .zero
  let M := E.ap w v
  let F := [pos z,pos (stepBody w),pos i,pos j] ++ rightF G M (neg (E.arr G M) :: C)
  let q := base w
  .fresh 1 (testBody v) n
    (impF G M (.andT i j (.andT z (stepBody w)
      (program ν t q F (fun _ => StockPALeavesSymbolicSix.close q v)))))

def uses : NumTm → List Nat
  | .var i => [i]
  | .zero => []
  | .succ a => uses a
  | .add a b | .mul a b => uses a ++ uses b

/-- A source-side lookup gate, not a proof of the original-frame
association of a caller-chosen equal printed port. The real caller must
supply the finite layout from the original scope replay. -/
def hasOrderedSupports (ν : Names) (t : NumTm) (C : Br)
    (physical : List Nat) : Bool :=
  (uses t).all fun i =>
    match physical[i]? with
    | none => false
    | some j => decide (C[j]? = some (pos (E.number (ν .nat i))))

def openNat (ν : Names) (x : E) : Names :=
  fun s i => if s = SortTy.nat then
    match i with
    | 0 => x
    | j+1 => ν SortTy.nat j
  else ν s i

/-- Endpoints are translations under openNat ν a / openNat ν b when the
supplied line d has exactly (a,b). Pure syntactic congruence. -/
def liftLine (ν : Names) (d : Line) : NumTm → Line
  | .var 0 => d
  | .var (i+1) => .refl (ν .nat i)
  | .zero => .refl .zero
  | .succ a => .succ (liftLine ν d a)
  | .add a b => .add (liftLine ν d a) (liftLine ν d b)
  | .mul a b => .mul (liftLine ν d a) (liftLine ν d b)

def refuteNatEq (νa νb : Names) (u v : NumTm) (d : Line) (C : Br) : Tree :=
  let a := num νa u
  let b := num νb v
  let na := E.number a
  let nb := E.number b
  let r := E.eq a b
  .andF na (.conj nb r) (number νa u (neg na :: C))
    (.andF nb r (number νb v (neg nb :: neg (.conj nb r) :: C)) (.clashE d))

def eqRefl (ν : Names) (t : NumTm) (C : Br) : Tree :=
  refuteNatEq ν ν t t (.refl (num ν t)) C

def realMatrix (Q : E) : E :=
  E.arr (E.equality .nat (.slot 1) (.slot 0))
    (E.iff (.ap Q.up2 (.slot 1)) (.ap Q.up2 (.slot 0)))

/-- Fixed observer Q. Its guaranteed old +Good(Q) supplies the
actual relational methods for these exact symbolic arguments. -/
def moveReal (Q : E) (νa νb : Names) (t : NumTm) (d : Line) (C : Br) : Tree :=
  let a := num νa t
  let b := num νb t
  let aa := E.ap Q a
  let bb := E.ap Q b
  let ab := E.arr aa bb
  let ba := E.arr bb aa
  let pair := E.conj ab ba
  let rel := E.equality .nat a b
  let m := realMatrix Q
  let m' := E.plug a 1 m
  let D := pos (E.arr rel pair) :: pos (E.all 0 m') :: C
  .allT 0 (.all 0 m) a
    (.allT 0 m' b (impT rel pair (refuteNatEq νa νb t t d (leftT rel pair D))
      (.andT ab ba (impT aa bb (.clash Q a) (.clash Q b)))))

/-- Nat EqSubst for the authored matrix R(t), at its literal inferred
roof. Only the negative challenge line is reversed by wrongLine. -/
def eqSubstMember (ν : Names) (a b t : NumTm) (observer : Nat)
    (C : Br) (wrongLine : Bool := false) : Tree :=
  let A := num ν a
  let B := num ν b
  let nA := E.number A
  let nB := E.number B
  let e := E.eq A B
  let F := [pos nB,pos e,pos nA,pos (.conj nB e)] ++ C
  let d := liftLine ν (.hyp A B) t
  .andT nA (.conj nB e) (.andT nB e
    (moveReal (ν .real observer) (openNat ν A) (openNat ν B) t
      (if wrongLine then .sym d else d) F))

namespace Smoke

def x : E := .p 0 31
def captured : E := .add x .zero
def capturedNames : Names := openNat names captured
def captureRoof : Br := [neg (E.number captured),pos (E.number captured)]

-- The source variable's actual Number support is at the composite
-- tagged value; no guard for its proper target subterm occurs.
#guard (number capturedNames (.var 0) captureRoof).audit 2 captureRoof
#guard !((StockPALeavesSymbolicSix.number captureRoof captured).audit 2 captureRoof)
#guard hasOrderedSupports capturedNames (.var 0) captureRoof [1]
#guard !(hasOrderedSupports capturedNames (.var 0) captureRoof [0])

def c : Ctx := [2,1]
def a : NumTm := .add (.var 0) .zero
def b : NumTm := .var 1
def t : NumTm := .add (.var 0) (.succ (.var 1))
def phi : Fm := .memN t 0
def pa : Tm := .num a
def pb : Tm := .num b
def eqSource : Pf := .eqSubst .nat pa pb phi
def eqSequent : Seq := ⟨[.eq .nat pa pb,phi.subst .nat 0 pa],[phi.subst .nat 0 pb]⟩
def eqRoof : Br := translate c eqSequent
def reflSequent : Seq := ⟨[],[Fm.eq .nat pa pa]⟩
def reflRoof : Br := translate c reflSequent

#guard infer c eqSource == some eqSequent
#guard infer c (.eqRefl .nat pa) == some reflSequent
#guard (eqRefl names a reflRoof).audit c.length reflRoof
#guard (eqSubstMember names a b t 0 eqRoof).audit c.length eqRoof
#guard !((eqSubstMember names a b t 0 eqRoof true).audit c.length eqRoof)

end Smoke
end StockScopedNumber
