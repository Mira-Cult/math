import SourceProofTransport.Source.StockScopedNumber

/-! Private unrun linked source Number support for Ind covariance.
A written variable uses either its exact own Number port or an actual
earlier source Number port and an oriented literal Line. -/
namespace StockScopedLinkedNumber
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF rightF testBody stepBody)
open StockPALeavesSymbolicSix (Program base shift scale fromOldNumber)

structure Basis where
  atSource : E
  port : Nat
  toTarget : Line

abbrev Layout := List Basis

def usable (k : Nat) (ν : Names) (L : Layout) (C : Br) (i : Nat) : Bool :=
  match L[i]? with
  | none => false
  | some b =>
    decide (C[b.port]? = some (pos (E.number b.atSource)) ∧
      b.toTarget.ends = (b.atSource,ν .nat i)) && b.toTarget.check k C

def guarded (k : Nat) (ν : Names) (L : Layout) (C : Br) (t : NumTm) : Bool :=
  (StockScopedNumber.uses t).all (usable k ν L C)

def program (ν : Names) (L : Layout) (t : NumTm) : Program :=
  match t with
  | .var i =>
    match L[i]? with
    | none => fun _ _ _ => .bot -- cannot be reached by prepareNumber
    | some b => fun q C done =>
      if b.atSource = ν .nat i then fromOldNumber b.atSource q C done
      else fromOldNumber b.atSource q C (fun D =>
        q.move b.atSource (ν .nat i) b.toTarget D done)
  | .zero => fun q C done => q.start C done
  | .succ a => fun q C done =>
    program ν L a q C (fun D => q.step (num ν a) D done)
  | .add a b => fun q C done =>
    program ν L b (shift q (num ν a) (program ν L a q)) C done
  | .mul a b => fun q C done =>
    program ν L b (scale q (num ν a) (program ν L a)) C done
termination_by structural t

def prepareNumber (k : Nat) (ν : Names) (L : Layout) (t : NumTm)
    (C : Br) : Option Tree := do
  if !(guarded k ν L C t) then none else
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
  let p := Tree.fresh 1 (testBody v) n
    (impF G M (.andT i j (.andT z (stepBody w)
      (program ν L t q F (fun _ => StockPALeavesSymbolicSix.close q v)))))
  if p.audit k C then some p else none

namespace Smoke
def a : E := .p 0 32
def b : E := .p 0 33
def t : NumTm := .mul (.succ (.var 0)) (.var 0)
def ν : Names := StockScopedNumber.openNat names b
def C : Br := [neg (.number (num ν t)),pos (.number a),pos (.eq a b)]
def L : Layout := [⟨a,1,.hyp a b⟩]
#guard (prepareNumber 2 ν L t C).isSome
#guard !(prepareNumber 2 ν [⟨a,1,.sym (.hyp a b)⟩] t C).isSome
#guard !(prepareNumber 2 ν [⟨a,2,.hyp a b⟩] t C).isSome
#guard !((StockScopedNumber.number ν t C).audit 2 C)
end Smoke

end StockScopedLinkedNumber
