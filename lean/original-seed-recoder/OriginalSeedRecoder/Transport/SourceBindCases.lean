import OriginalSeedRecoder.Transport.SourceBindPlan
import OriginalSeedRecoder.Transport.SourceDisplace
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)

open Quantifier
open View (enter hNeg hQuant hWk wkNeg wkQuant)
variable {s i j k t e f g a v d n z m x y b r l D : M}
open View (qH vNeg hArr wkArr)
open Checker (wfM pushM)
variable {c X Y w u p q : M}

open BinderBox

/-! Universal transport consumes the input *here*, then replays it
inside a child computation. Existential transport consumes the input
after precisely one ordinary extension and supplies a fresh witness
to that child. In both cases the child may delay that request by an
arbitrary number of further ordinary binders. -/

theorem universalT (child : Permit v d (pushM c t) (nBound t z n) f r
    (underB b t) (allChild b z t a) a (allInput b z t a) y) :
    Permit v d c n f r b z (bin 7 t a) w (allCert b z t a w y) := by
  intro q input
  have hx := originGood q.2.2.2.2.2.2.2.1 b (bin 7 t a)
  have hy := targetGood q.2.2.2.2.2.2.2.1 b (bin 7 t a)
  have k := threeToOne q.2.2.2.1
  have dep : S (height (origin b z (bin 7 t a))) ≤ₚ d := by rw [origin,sideHeight];exact k
  have m : S (height (target b z (bin 7 t a))) ≤ₚ d := by rw [target,sideHeight];exact k
  have h := underGuard (leR (lit 7)) q hx
  let z' := allChild b z t a
  let b' := underB b t
  have en : Normal (scope z') := h.2.2.2.2.2.2.2.1
  have ok : Clean (ports z') := h.2.2.2.2.2.2.1
  have shape : ports z' = ctxB t (PA.plus (ports z) (origin b z (bin 7 t a))) := by
    rw [show z' = allChild b z t a from rfl,allChild,bindPorts,portsGrow]
  have keep := sinkVar b' z' a en ok
  rw [shape] at keep
  have number (e : t = Z) : Numeric (ghost (sink b' z' a)) (variableN (offset b' a)) := by
    apply sinkNumeric b' z' a en
    rw [show z' = allChild b z t a from rfl,allChild,bindDepth,ghostB,e,condZ]
    exact numFresh _
  have cost : height (origin b' z' a) ≤ₚ d := by
    rw [origin,sideHeight]
    exact leTrans (principalDepth (leR (lit 7)) ..) (leTrans (leStep _) k)
  have arg := Binder.inputT (v:=v) (originGood en b' a) cost (allSlot b z t a)
    keep number (widthPlus ..)
  have eq := arg.2.1
  rw [←sinkShift b' z' a en] at arg
  rw [←eq] at arg
  have p := child h arg
  rw [sinkWidth b' z' a en] at eq
  dsimp only [b',z'] at eq
  change program (allInput b z t a) = _ at eq
  rw [Output,eq,allWidth,upOrd,upIndex] at p
  rw [Input,sinkAll] at input
  rw [Output,congrAll]
  apply allParent q.2.2.2.2.2.2.1 hx hy (allTarget ..) (targetGood en b' a) dep m input
  simpa only [allChild,bindDepth,bindPorts,ghostGrow,portsGrow,nBound,offset,upOrd,upIndex] using p

theorem exInputCode (h : Normal (scope (exChild b z t a))) :
    program (exInput b z t a) =
      useN (S (newLN t (S (width (ports z)))) ⊕ₚ offset (underB b t) a)
        (newLN t (S (width (ports z)))) := by
  rw [exInput,fetchAt,program,variableAt,box,sndPair,fstPair,sinkWidth _ _ _ h]
  have n : width (ports (exChild b z t a)) = S (width (ports (exBound b z t a))) := by
    rw [exChild]
    exact widthGrow ..
  rw [n,exWidth];rfl

theorem existentialT (h : lit 8 ≤ₚ u)
    (child : Permit v d (pushM c t) (nBound t z n) f r
      (underB b t) (exChild b z t a) a (exInput b z t a) y) :
    Permit v d c n f r b z (pairN u (pairN t a)) w (exCert b z t a w y) := by
  intro q input
  have hx := boxGood (scope z) (A b) (I b) (J b) t a
  have hy : Good (existential b z t a) := boxGood ..
  have h0 : Enforce v d (pushM c t) (nBound t z n) f r (underB b t) (exBound b z t a) a :=
    underGuard (leTrans (leStep _) h) q hy
  have en := h0.2.2.2.2.2.2.2.1
  have ux := originGood en (underB b t) a
  have uy := targetGood en (underB b t) a
  have h1 : Enforce v d (pushM c t) (nBound t z n) f r (underB b t) (exChild b z t a) a :=
    growGuard h0 ux
  have es := h1.2.2.2.2.2.2.2.1
  have arg := sinkGiven (d:=d) (v:=v) es (exSlot b z t a)
  have p := child h1 arg
  rw [Output,exInputCode es,upOrd,upIndex] at p
  have dep := leTrans (leParts ..) q.2.2.2.1
  rw [View.depthQuant (leTrans (leStep _) h),fstPair,sndPair,View.binderH,
    eqvMiss _ _ (ltNe (show lit 7 <ₚ u from h)).symm] at dep
  have hx' : height (exBox (scope z) (A b) (I b) (J b) t a) ≤ₚ d := by
    rw [exBoxH];exact leTrans (leStep _) dep
  have hy' : S (height (existential b z t a)) ≤ₚ d := by rw [existential,exBoxH];exact dep
  rw [Input,sinkEx' h,ghostGrow,portsGrow,origin,scopeGrow,sideEx h,←exBoxWk] at input
  rw [Output,congrEx' _ _ _ _ _ _ _ _ h,target,sideEx h]
  apply exParent q.2.2.2.2.2.2.1 hx hy (exOrigin ..) (exTarget ..) ux uy hx' hy' input
  have len : width (ports (exChild b z t a)) = S (newLN t (S (width (ports z)))) := by
    rw [exChild];change width (ports (grow _ _)) = _;rw [widthGrow,exWidth]
  rw [len] at p
  simpa only [exChild,exBound,bindDepth,bindPorts,ghostGrow,portsGrow,nBound,offset,
    upOrd,upIndex,targetGrow] using p

#print axioms universalT
#print axioms existentialT
end Relay
end Aperture.PRA.Finite.Expr.Plain
