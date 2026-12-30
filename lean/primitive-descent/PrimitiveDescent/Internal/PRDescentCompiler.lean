import PrimitiveDescent.Internal.PRDescentEmitterA
import PrimitiveDescent.Internal.PRDescentEmitterB
import PrimitiveDescent.Internal.PRDescentEmitterC
import PrimitiveDescent.Internal.PRDescentEmitterD
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope
import PrimitiveDescent.Internal.PRDescentStamp

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source Z3Source.OpenWf

/- The scan is needed by emission only at implication right. -/
set_option maxHeartbeats 1800000 in
theorem compiled (G : Nat) {p : Pf} {q : Seq} {c : Ctx} (e : infer c p = some q) :
    Compiled G c p := by
  induction p generalizing c q with
  | id a =>
    exact emitId
  | botL =>
    exact emitBotL
  | wkL a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact emitWkL (i h)
  | wkR a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact emitWkR (i h)
  | ctrL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    exact emitCtrL (i h)
  | ctrR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    exact emitCtrR (i h)
  | unfocusL r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    exact emitUnfocusL (i h)
  | unfocusR r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    exact emitUnfocusR (i h)
  | cut u p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨wf,g,rfl⟩ := e
    obtain ⟨⟨⟨ga,gb⟩,gu⟩,gv⟩ := g
    subst a b xs ys
    exact emitCut (i h) (j h2)
  | negL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    exact emitNegL (i h)
  | negR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    exact emitNegR (i h)
  | impL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs ys
    exact emitImpL (i h) (j h2)
  | impR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    exact emitImpR (i h) h
  | andL1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact emitAndL1 (i h)
  | andL2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact emitAndL2 (i h)
  | andR p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases ys2 with _|⟨b,ys2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    exact emitAndR (i h) (j h2)
  | orL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    exact emitOrL (i h) (j h2)
  | orR1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact emitOrR1 (i h)
  | orR2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    exact emitOrR2 (i h)
  | allL s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    exact emitAllL (i h)
  | allR s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    exact emitAllR (i h)
  | exR s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    exact emitExR (i h)
  | exL s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    exact emitExL (i h)
  | comp s x =>
    exact emitComp
  | ext s =>
    exact emitExt
  | ind x =>
    exact emitInd
  | eqRefl s u =>
    exact emitEqRefl
  | eqSubst s u w z =>
    exact emitEqSubst
  | pa a =>
    exact emitPa

def printBody (G x : E) := run emitter.walk (four x)
  (pair x (portsP G (constant 0) (constant 0) (constant 0) (constant 1)))

def budget (x : E) := add (left (scan x)) (constant 16)

/-- One numeral-program on arbitrary inputs, including malformed ones.
    The correctness premise is exactly stock proof-checker acceptance. -/
def buildCode : E :=
  let G := left arg
  let x := right arg
  stamp G (budget x) (printBody G x)

theorem bodySpec {G x : E} {s : Nat} {p : Pf} {q : Seq}
    (h : unary G s = g) (k : unary x s = proof p)
    (e : infer (Ctx.empty (g+2)) p = some q) :
    unary (printBody G x) s = prog (Source.code g p) :=
  runSpec (compiled g e [] [] [] 1) (by simp only [clock_code,k])
    (by simp only [portsP,ports,Aperture.KB.pack,clock_code,h,k])

theorem budgetSpec {x : E} {s : Nat} {p : Pf} {q : Seq}
    (k : unary x s = proof p) (e : infer (Ctx.empty (g+2)) p = some q) :
    unary (budget x) s = Syntax.reserve g p := by
  have i := scanSpec g e k
  simp only [budget,Syntax.reserve,clock_code,i,snap]

theorem buildSpec {p : Pf} {q : Seq} (e : infer (Ctx.empty (g+2)) p = some q) :
    unary buildCode (input g p) = Syntax.startSeed g p := by
  have h : unary (left arg) (input g p) = g := by simp only [input,clock_code]
  have k : unary (right arg) (input g p) = proof p := by simp only [input,clock_code]
  exact stampSpec h (budgetSpec k e) (bodySpec h k e)

#print axioms compiled
#print axioms buildSpec

end Aperture.Graded.PrimitiveDescent.Walk