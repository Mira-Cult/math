import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceQuantBind
import OriginalSeedRecoder.Transport.OmegaSetDefs
import OriginalSeedRecoder.Transport.OmegaSlots
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

open View (quant hWk vWk vArrow)
variable {c f e A : M}

open View (interp depth neg qH hNeg hInterp hQuant wkInterp wkNeg)
open Checker (hasM substM pushM L R infer wfM)
variable {s l h : M}
open Quantifier

/-! Opening a quantifier against an explicit number or a named set.
The number arm validates the canonical encoding before invoking the
term compiler. The positive arm receives a single local span, never a
claim of source or target normalization. -/
namespace Quantifier

def wires (f v s a : M) := cond f (markN v s Z a) (noWire (markN v s Z a))
def applyPack (f v e g n s a x t : M) :=
  cond (F x) (callAt (num e (G x)) t (numPacket v e g n (G x)))
    (insertAt (port f e (substM s Z x a)) (View.forward (P s) e (G x)) (wires f v s a) t)

declare_model_quote qWires for wires [f, v, s, a]

@[omega_quote] theorem qApplyPack (f v e g n s a x t : PR 1) (u : M) :
    at1 (applyPack f v e g n s a x t) u =
      applyPack (at1 f u) (at1 v u) (at1 e u) (at1 g u) (at1 n u)
        (at1 s u) (at1 a u) (at1 x u) (at1 t u) := by
  simp only [applyPack,omega_quote]

theorem payload (j : pairN (F h) (pairN (Checker.normF (F (G h)))
    (Checker.normT (G (G h)))) = h) :
    Checker.normT (G (G h)) = G (G h) := by
  have r := congrArg (fun z => G (G z)) j
  simp only [sndPair] at r;exact r

theorem boundNum (hx : hasM c Z x ≠ Z) (hx' : Checker.normT x = x) :
    Checker.normN (G x) = G x := by
  have h := (ByEquality.numerical hx).1
  have z : Checker.normT (pairN Z (G x)) = pairN Z (G x) := by rw [←h,hx']
  rw [Checker.normTermM,condZ,Checker.pairEq] at z;exact z.2

theorem joinNum (hx : hasM c Z x ≠ Z) (en : View.Normal e)
    (u : Numeric D (num e (G x))) (a f : M) :
    opened (port f (enter e Z) a) (num e (G x)) = port f e (substM Z Z x a) := by
  rcases Checker.peel f with rfl|⟨j,rfl⟩
  · rw [portL,portL,ByEquality.numericalOpen hx en u]
  · rw [port,port,condS,condS,ByEquality.numericalOpen hx en u,opened,View.plugNeg];rfl

theorem useNum (ok : Clean g) (en : View.Normal e) (k : lit 6 ≤ₚ d)
    (ns : Nums c e D g n) (hx : hasM c Z x ≠ Z) (hx' : Checker.normT x = x)
    (h : Proves nativeB v d D g t q (quant Z (port f (enter e Z) a))) :
    Proves nativeB v d D g (applyPack f v e g n Z a x t)
      (applyN v n (width g) x q (wires f v Z a)) (port f e (substM Z Z x a)) := by
  have wf := (ByEquality.numerical hx).2
  have t := numberT (v:=v) ok k ns wf (boundNum hx hx')
  have z := ns.numeric wf
  have arg : Proves nativeB v d D g (numPacket v e g n (G x))
      (numberN v n (width g) (G x)) (opened (numeral (variableN Z)) (num e (G x))) := by
    rw [numOpen z.normal];exact t
  rw [View.quantZero] at h
  rw [applyPack,applyN,Checker.typeOf hx,condZ,condZ,←joinNum hx en z]
  exact h.apply arg z

def Marked (v d s e j a : M) :=
  View.Span v d (markN v (S s) Z a) Z (opened (interp (enter e (S s)) a) (View.forward s e j))
    (interp e (substM (S s) Z (pairN (S s) j) a))

theorem routeSet (m : Marked v d s e j a) (f : M) :
    View.Span v d (wires f v (S s) a) Z (opened (port f (enter e (S s)) a) (View.forward s e j))
      (port f e (substM (S s) Z (pairN (S s) j) a)) := by
  rcases Checker.peel f with rfl|⟨i,rfl⟩
  · rw [portL,portL,wires,condZ];exact m
  · rw [port,port,wires,condS,condS,condS,opened,View.plugNeg];exact View.Span.neg m

theorem boundPort (e a f : M) : height (port f e a) ≤ₚ S (depth a) := by
  rcases Checker.peel f with rfl|⟨i,rfl⟩
  · rw [portL,hInterp];exact leStep _
  · rw [port,condS,hNeg (View.vInterp ..),hInterp];exact leR _

theorem useSet (en : View.Normal e) (k : S (depth a) ≤ₚ d)
    (m : Marked v d s e j a)
    (h : Proves nativeB v d D g t q (quant (S s) (port f (enter e (S s)) a))) :
    Proves nativeB v d D g (applyPack f v e g n (S s) a (pairN (S s) j) t)
      (applyN v n (width g) (pairN (S s) j) q (wires f v (S s) a))
      (port f e (substM (S s) Z (pairN (S s) j) a)) := by
  rw [View.quantSucc] at h
  rw [applyPack,applyN,fstPair,sndPair,condS,condS,predS]
  refine h.wire (View.forwardNormal en s j) ((routeSet m f).finish ?_ ?_)
  · have z : valid (port f (enter e (S s)) a) := by
      rcases Checker.peel f with rfl|⟨i,rfl⟩
      · rw [portL];exact View.vInterp ..
      · rw [port,condS];exact View.vNeg (View.vInterp ..)
    rw [hOpened z];exact leTrans (boundPort ..) k
  · refine leTrans (boundPort ..) ?_
    rw [View.depthSub];exact k

def Seals (M : Type) [Ops M] :=
  ∀ {s v c a e j d : M}, s ≤ₚ v → wfM (pushM c (S s)) a ≠ Z →
    View.Normal e → Marked v d s e j a

theorem applyChecked (sealTerm : Seals M)
    (ok : Clean g) (en : View.Normal e) (r : Room s a p d)
    (ns : Nums c e D g n) (k : F c = S (S v)) (hs : s <ₚ F c)
    (wf : wfM (pushM c s) a ≠ Z) (hx : hasM c s x ≠ Z) (hx' : Checker.normT x = x)
    (h : Proves nativeB v d D g t q (quant s (port f (enter e s) a))) :
    Proves nativeB v d D g (applyPack f v e g n s a x t)
      (applyN v n (width g) x q (wires f v s a)) (port f e (substM s Z x a)) := by
  rcases Checker.peel s with rfl|⟨i,rfl⟩
  · exact useNum ok en r.number ns hx hx' h
  rw [k] at hs
  have marked : Marked v d i e (G x) a := sealTerm (lePred (lePred hs)) wf en
  have budget := r.simple
  rw [qH,condS] at budget
  have z : pairN (S i) (G x) = x := by rw [←Checker.typeOf hx,pair_decode]
  rw [←z]
  exact useSet en budget marked h

end Quantifier

#print axioms Quantifier.useNum
#print axioms Quantifier.useSet
#print axioms Quantifier.applyChecked
end Aperture.PRA.Finite.Expr.Plain
