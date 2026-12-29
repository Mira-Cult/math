import SourceProofTransport.Source.StockCanonicalSpec
import GuardedSequent.CutProof.InternalCheck

/-! Private unrun candidate: one source PA leaf admits three independently
checked symbolic target trees. StockCanonicalSpec.identity is used only
for ordinary signed structural identity on a guard, not for readback of
source PA. Do not interpret these declarations as checked externally. -/
namespace StockPALeavesSymbolicThree
open Z3Source RichGentzen RichGentzen.Signed

def impF (a b : E) (p : Tree) : Tree :=
  .notF (.conj a (.neg b)) (.andT a (.neg b) (.notT b p))

def impT (a b : E) (left right : Tree) : Tree :=
  .notT (.conj a (.neg b)) (.andF a (.neg b) left (.notF b right))

def rightF (a b : E) (C : Br) : Br :=
  [neg b, pos a, pos (.neg b), pos (.conj a (.neg b))] ++ C

def leftT (a b : E) (C : Br) : Br :=
  [neg a, neg (.conj a (.neg b))] ++ C

def testBody (b : E) : E :=
  E.arr (E.conj (E.invariant (.slot 0)) (E.induct (.slot 0)))
    (.ap (.slot 0) (b.up 0))

def invMatrix (Q : E) : E :=
  E.arr (.eq (.slot 1) (.slot 0))
    (E.iff (.ap Q.up2 (.slot 1)) (.ap Q.up2 (.slot 0)))

def stepBody (Q : E) : E :=
  .all 0 (E.arr (.ap (Q.up 0) (.slot 0))
    (.ap (Q.up 0) (.succ (.slot 0))))

/-- Exact positive invariant from old tester Q and input member Q(a);
the actual left challenge equation is discharged by the supplied Line. -/
def moveClose (Q a b : E) (d : Line) : Tree :=
  let Ma := E.ap Q a
  let Mb := E.ap Q b
  let f := E.arr Ma Mb
  let r := E.arr Mb Ma
  .allT 0 (.all 0 (invMatrix Q)) a
    (.allT 0 (E.plug a 1 (invMatrix Q)) b
      (impT (.eq a b) (.conj f r) (.clashE d)
        (.andT f r (impT Ma Mb (.clash Q a) (.clash Q b)))))

/-- Num(b) with genuine current +Num(a) and a fixed oriented certified
Line(a,b); specializes at the current tester, not at a numeral value. -/
def numberFrom (C : Br) (a b : E) (d : Line) : Tree :=
  let n := bound C
  let Q := E.p 1 n
  let i := E.invariant Q
  let j := E.induct Q
  let G := E.conj i j
  let m := E.ap Q b
  let F := pos i :: pos j :: rightF G m (neg (E.arr G m) :: C)
  let old := E.ap Q a
  let ready := pos (E.arr G old) :: F
  let guardProof := StockCanonicalSpec.identity G (leftT G old ready)
  .fresh 1 (testBody b) n
    (impF G m (.andT i j
      (.allT 1 (testBody a) Q (impT G old guardProof (moveClose Q a b d)))))

/-- Num(b) from tester's own base Q(0), then one exact arithmetic move. -/
def numberFromZero (C : Br) (b : E) (d : Line) : Tree :=
  let n := bound C
  let Q := E.p 1 n
  let i := E.invariant Q
  let j := E.induct Q
  let G := E.conj i j
  let m := E.ap Q b
  .fresh 1 (testBody b) n
    (impF G m (.andT i j
      (.andT (.ap Q .zero) (stepBody Q) (moveClose Q .zero b d))))

def numberZero (C : Br) : Tree :=
  let n := bound C
  let Q := E.p 1 n
  let i := E.invariant Q
  let j := E.induct Q
  let G := E.conj i j
  let m := E.ap Q .zero
  .fresh 1 (testBody .zero) n
    (impF G m (.andT i j
      (.andT m (stepBody Q) (.clash Q .zero))))

/-- One actual guarded source Nat binder. The callback sees the number
guard and the negative instantiated axiom body in its exact order. -/
def natOuter (C : Br) (raw : E) (body : E → Br → Tree) : Tree :=
  let n := bound C
  let x := E.p 0 n
  let g := E.number x
  let a := E.plug x 0 raw
  .fresh 0 (E.arr (E.number (.slot 0)) raw) n
    (impF g a (body x (rightF g a (neg (E.arr g a) :: C))))

def succNe (C : Br) : Tree :=
  let raw := E.neg (E.equality .nat (.succ (.slot 0)) .zero)
  natOuter C raw (fun x _ =>
    let a := E.succ x
    let e := E.eq a .zero
    .notF (E.equality .nat a .zero)
      (.andT (E.number a) (.conj (E.number .zero) e)
        (.andT (E.number .zero) e (.impossible x (.hyp a .zero)))))

/-- The Boolean controls a deliberately wrong equality direction only.
The symbolic Number branches are otherwise unchanged. -/
def addZ (C : Br) (wrongLine : Bool := false) : Tree :=
  let raw := E.equality .nat (.add (.slot 0) .zero) (.slot 0)
  natOuter C raw (fun x D =>
    let a := E.add x .zero
    let nx := E.number x
    let na := E.number a
    let r := E.eq a x
    let d := Line.addZ x
    let zeroBranch := numberFrom (neg na :: D) x a (.sym d)
    let xBranch := StockCanonicalSpec.identity nx (neg nx :: neg (.conj nx r) :: D)
    let eqBranch := Tree.clashE (if wrongLine then .sym d else d)
    .andF na (.conj nx r) zeroBranch (.andF nx r xBranch eqBranch))

def mulZ (C : Br) (wrongLine : Bool := false) : Tree :=
  let raw := E.equality .nat (.mul (.slot 0) .zero) .zero
  natOuter C raw (fun x D =>
    let a := E.mul x .zero
    let nz := E.number .zero
    let na := E.number a
    let r := E.eq a .zero
    let d := Line.mulZ x
    let left := numberFromZero (neg na :: D) a (.sym d)
    let right := numberZero (neg nz :: neg (.conj nz r) :: D)
    let eqBranch := Tree.clashE (if wrongLine then .sym d else d)
    .andF na (.conj nz r) left (.andF nz r right eqBranch))

def kit (C : Br) : PAAxiom → Option Tree
  | .succNeZero => some (succNe C)
  | .addZero => some (addZ C)
  | .mulZero => some (mulZ C)
  | _ => none

def sourceCtx : Ctx := Ctx.empty 2
def sourceSeq (ax : PAAxiom) : Seq := ⟨[], [ax.formula]⟩
def roof (ax : PAAxiom) : Br := RichGentzen.translate sourceCtx (sourceSeq ax)

/-- Independently audit the literal Tree in the public translated bracket;
no source semantic interpretation constructs the term. -/
def accepts (ax : PAAxiom) : Bool :=
  match kit (roof ax) ax with
  | none => false
  | some t => t.audit sourceCtx.length (roof ax)

def lineNodes : Line → Nat
  | .hyp _ _ | .refl _ | .addZ _ | .addS _ _ | .mulZ _ | .mulS _ _ => 1
  | .sym d | .succ d | .inj _ _ d => 1 + lineNodes d
  | .trans d e | .add d e | .mul d e => 1 + lineNodes d + lineNodes e

def tally : Tree → Nat × Nat
  | .bot | .clash _ _ => (1,0)
  | .clashE d | .impossible _ d => (1,lineNodes d)
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p
  | .betaT _ _ _ p | .betaF _ _ _ p =>
    let s := tally p
    (1 + s.1,s.2)
  | .andF _ _ p q =>
    let a := tally p
    let b := tally q
    (1 + a.1 + b.1,a.2 + b.2)

example : infer sourceCtx (.pa .succNeZero) = some (sourceSeq .succNeZero) := by decide
example : infer sourceCtx (.pa .addZero) = some (sourceSeq .addZero) := by decide
example : infer sourceCtx (.pa .mulZero) = some (sourceSeq .mulZero) := by decide

example : accepts .succNeZero = true := by decide
example : accepts .addZero = true := by decide
example : accepts .mulZero = true := by decide

example : (addZ (roof .addZero) true).audit 2 (roof .addZero) = false := by decide
example : (mulZ (roof .mulZero) true).audit 2 (roof .mulZero) = false := by decide

#guard tally (succNe (roof .succNeZero)) == (8,1)
#guard tally (addZ (roof .addZero)) == (125,5)
#guard tally (mulZ (roof .mulZero)) == (32,3)

end StockPALeavesSymbolicThree
