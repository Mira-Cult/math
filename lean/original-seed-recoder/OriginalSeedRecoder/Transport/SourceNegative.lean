import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceGuards
import OriginalSeedRecoder.Transport.SourceAtomZero

/-! Polarity reversal is a literal exchange of the two equality ports.
    Nothing is decided about whether the arguments denote sets. -/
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


variable {b z a x v d c n f r i l w : M}

def retreat (b z x i : M) := fetchAt (ports (sink (reverse b) z x)) i
def tower (b z x : M) := grow z (target b z x)
def negPacket (b z x w l : M) := lamAt (target b z x) (appAt w l)

declare_model_quote qSourceretreat for retreat [b, z, x, i]
declare_model_quote qSourcetower for tower [b, z, x]
declare_model_quote qSourcenegPacket for negPacket [b, z, x, w, l]


theorem revA (b : M) : A (reverse b) = A b := fstPair ..
theorem revI (b : M) : I (reverse b) = I b := by
  simp only [I,reverse,order,fstPair,sndPair]

theorem ticket (b z x : M) : Var (ports (tower b z x)) (width (ports z)) (target b (tower b z x) x) := by
  rw [tower,portsGrow,targetGrow,PA.plus]
  simpa only [weakLength] using Var.here (weak (ports z)) (wk (target b z x))

theorem backRun
    (ih : Permit v d c n r f (reverse b) z x (retreat b z x i) l)
    (en : Enforce v d c n f r b z x)
    (h : Var (ports z) i (target b z x)) :
    Proves nativeB v d (ghost z) (ports z)
      l (congrN v (A b) x (I b) n r f (width (ports z))
        (useN (width (ports z) ⊕ₚ offset b x) i)) (origin b z x) := by
  obtain ⟨hc,k,m,g,u,t,p⟩ := en
  change Place c n f r b z at p
  have hf : Var (ports z) i (origin (reverse b) z x) := by rw [originFlip];exact h
  have o := ih ⟨hc,by rw [revA];exact k,by rw [revA];exact m,g,u,t,p.flip⟩
    (sinkGiven p.2.1 hf)
  rw [Output,revA,revI,targetFlip,retreat,fetchAt,variableAt,program,box,sndPair,fstPair,
    sinkWidth _ _ _ p.2.1,offsetFlip] at o
  exact o

theorem baseT : Permit v d c n f r b z (pairN (lit 0) a) w w := by
  intro _ u
  rw [Input,sinkZero] at u
  exact zeroT u

theorem negativeT
    (ih : Permit v d c n r f (reverse b) (tower b z x) x
      (retreat b (tower b z x) x (width (ports z))) l) :
    Permit v d c n f r b z (pairN (lit 3) x) w (negPacket b z x w l) := by
  rintro ⟨hc,k,m,h,wf,can,p⟩ src
  change Place c n f r b z at p
  have o := p.2.1
  have gt := targetGood o b x
  have nht : height (neg (target b z x)) ≤ₚ d := by
    rw [View.hNeg gt.validity,target,sideHeight,←View.depthNeg]
    exact leTrans (leParts _ _) h
  rw [View.depthNeg] at h
  rw [Checker.wfNeg] at wf
  have a := backRun ih ⟨hc,k,m,leTrans (leAddRight (leStep _) _) h,wf,normNeg can,p.next gt⟩
    (ticket b z x)
  rw [Input,sinkNeg,origin,sideNeg] at src
  have bdy := Proves.app src a (originGood (growNormal ..) b x).1 PA.normalBot
  rw [Output,congrNeg,target,sideNeg,negPacket]
  rw [tower,widthGrow,offset,portsGrow,ghostGrow] at bdy
  exact PA.abstractNeg bdy p.1.1 gt.validity nht

#print axioms backRun
#print axioms negativeT
end Relay
end Aperture.PRA.Finite.Expr.Plain
