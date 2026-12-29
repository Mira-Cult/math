import SourceProofTransport.Source.StockIndMatrixEnvelope
import SourceProofTransport.Source.StockGroundApplications

/-! Private unrun exact original Ind frame. Header proof checks the
two real positional correlation requests; the term naturality lemmas
do not perform a bounded numerical induction or a runtime call. -/
namespace StockIndCovFrameWitness
open Z3Source RichGentzen RichGentzen.Signed StockIndMatrixEnvelope
open StockPALeavesSymbolicThree (rightF)
open StockGroundTarget StockGroundSource StockGroundApplications

def dirCov (r : StockTheoryLeafEnvelope.Request) (φ : Fm) (P a b e₁ e₂ : E)
    (rev : Bool) (C : Br) : Cov :=
  let W := E.abs 0 (WBody P)
  let u := instBody P a
  let v := instBody P b
  let ga := E.number a
  let gb := E.number b
  ⟨r,φ,P,a,b,e₁,e₂,rev,
    [neg v,neg (.conj gb v),pos ga,pos u,pos (.conj ga u)] ++
     rightF (.ap W a) (.ap W b) C⟩

theorem directionOwnsExactHole (r : StockTheoryLeafEnvelope.Request) (φ : Fm)
    (P a b e₁ e₂ : E) (rev : Bool) (C : Br) :
    (invDirection r φ P a b e₁ e₂ rev C).holes =
      [⟨[0,0,0,0,0,0,1],dirCov r φ P a b e₁ e₂ rev C⟩] := rfl

def pairCtx (P a b : E) (rev : Bool) (C : Br) : Br :=
  let W := E.abs 0 (WBody P)
  let f := E.arr (.ap W a) (.ap W b)
  let g := E.arr (.ap W b) (.ap W a)
  let z := E.eq a b
  let I := E.conj f g
  neg (if rev then g else f) :: rightF z I (neg (E.arr z I)::C)

theorem trueDirectionalHeader (k : Nat) (r : StockTheoryLeafEnvelope.Request)
    (φ : Fm) (P a b : E) (rev : Bool) (C : Br) :
    (dirCov r φ P (if rev then b else a) (if rev then a else b) a b rev
      (pairCtx P a b rev C)).valid k = true := by
  cases rev <;>
    simp [dirCov,pairCtx,rightF,Cov.valid,Cov.line,Line.ends,Line.check,
      instBody]

theorem groundBase (ν : Names) (ground : ∀ s i, ClosedAt 0 (ν s i)) (φ : Fm) :
    instBody (form (enter ν .nat) φ) .zero =
      form ν (φ.subst .nat 0 (.num .zero)) :=
  formInstantiate ν ground (.num .zero) rfl φ

theorem groundStep (ν : Names) (ground : ∀ s i, ClosedAt 0 (ν s i))
    (a : E) (ha : ClosedAt 0 a) (φ : Fm) :
    let P := form (enter ν .nat) φ
    let S := form (enter ν .nat) φ.substSucc
    instBody (E.arr (.number (.slot 0)) (E.arr P S)) a =
      E.arr (.number a) (E.arr (instBody P a) (instBody P (.succ a))) := by
  dsimp only
  have n : E.plug a 0 (E.number (.slot 0)) = E.number a := by
    simpa [plugAction,E.plug] using mapNumber (plugAction a ha) 0 (.slot 0)
  have e := indSuccGround ν ground a ha φ
  calc
    _ = E.arr (E.plug a 0 (.number (.slot 0)))
        (E.arr (E.plug a 0 (form (enter ν .nat) φ))
          (E.plug a 0 (form (enter ν .nat) φ.substSucc))) := rfl
    _ = _ := by rw [n,e] <;> rfl

end StockIndCovFrameWitness
