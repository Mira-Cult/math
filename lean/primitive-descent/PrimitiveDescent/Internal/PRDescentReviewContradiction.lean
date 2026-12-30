import PrimitiveDescent.Internal.PRDescentProofCode
import ArithmeticCalculus.Support

/-! An arithmetic contradiction is often written as ⊢ 0=1 rather than ⊢.
    The adapters are fixed finite trees with one occurrence of their input.
    No semantic argument or normalization is used. -/
namespace DescentReview
open Z3Source Aperture.Bridge Aperture.Batch Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary pair constant)

def zz := Fm.eqN .zero .zero
def zo := Fm.eqN .zero (.succ .zero)
def oz := Fm.eqN (.succ .zero) .zero

def turn : Pf :=
  .cut zz
    (.wkL zo (.unfocusR 1 (.wkR oz (.eqRefl .nat (.num .zero)))))
    (.unfocusL 1 (.eqSubst .nat (.num .zero) (.num (.succ .zero)) (.eqN (.var 0) .zero)))

def deny : Pf :=
  .cut PAAxiom.succNeZero.formula
    (.wkL oz (.pa .succNeZero))
    (.allL .nat (.neg (.eqN (.succ (.var 0)) .zero)) (.num .zero) (.negL (.id oz)))

def close10 (p : Pf) : Pf := .cut oz p deny
def close01 (p : Pf) : Pf := close10 (.cut zo (.unfocusR 1 (.wkR oz p)) turn)

theorem turn_ok : infer Ctx.z1 turn = some ⟨[zo],[oz]⟩ := by decide
theorem deny_ok : infer Ctx.z1 deny = some ⟨[oz],[]⟩ := by decide

variable {p : Pf} {g : Nat}
theorem close10_ok (e : infer (Ctx.empty (g+2)) p = some ⟨[],[oz]⟩) :
    infer (Ctx.empty (g+2)) (close10 p) = some ⟨[],[]⟩ := by
  have a := Support.liftCheck (i:=1) deny_ok (j:=g+2) (by omega)
  have b : oz.wf (Ctx.empty (g+2)) = true := by simp [oz,Fm.eqN,Fm.wf,Tm.has,Tm.wf,Tm.ty,NumTm.wf,Ctx.empty,Ctx.allows,SortTy.level]
  simp only [close10,infer,e,a,b]
  simp

theorem close01_ok (e : infer (Ctx.empty (g+2)) p = some ⟨[],[zo]⟩) :
    infer (Ctx.empty (g+2)) (close01 p) = some ⟨[],[]⟩ := by
  apply close10_ok
  have a := Support.liftCheck (i:=1) turn_ok (j:=g+2) (by omega)
  have b : oz.wf (Ctx.empty (g+2)) = true := by simp [oz,Fm.eqN,Fm.wf,Tm.has,Tm.wf,Tm.ty,NumTm.wf,Ctx.empty,Ctx.allows,SortTy.level]
  have c : zo.wf (Ctx.empty (g+2)) = true := by simp [zo,Fm.eqN,Fm.wf,Tm.has,Tm.wf,Tm.ty,NumTm.wf,Ctx.empty,Ctx.allows,SortTy.level]
  simp [infer,e,a,b,c,insertAt?]

def put (r d : Nat) (x : E) (q : Nat) : E :=
  pair (constant r) (pair (constant d) (pair x (constant q)))

def push10 (x : E) := put 9 (Walk.form oz) x (Walk.proof deny)
def push01 (x : E) := push10 (put 9 (Walk.form zo) (put 8 1 (put 4 (Walk.form oz) x 0) 0) (Walk.proof turn))

theorem put_ok (r d : Nat) (x : E) (q z : Nat) :
    unary (put r d x q) z = Walk.node r d (unary x z) q := by
  simp only [put,Walk.node,clock_code]

theorem push10_ok {x : E} {z : Nat} (h : unary x z = Walk.proof p) :
    unary (push10 x) z = Walk.proof (close10 p) := by
  rw [push10,put_ok,h,close10,Walk.proof]

theorem push01_ok {x : E} {z : Nat} (h : unary x z = Walk.proof p) :
    unary (push01 x) z = Walk.proof (close01 p) := by
  apply push10_ok
  simp only [put_ok,h,Walk.proof]

#print axioms close01_ok
#print axioms push01_ok
end DescentReview
