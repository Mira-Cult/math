import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceNegative

/-! At an implication the input packet flows down the consequent's spine.
    The contravariant argument must therefore be printed *in that future
    environment*; it is not enough to shift just the outer slot. -/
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


variable {b z x y v d c n f r l w j : M}

def alcove (b z x y : M) := sink b (tower b z x) y
def before (b z x y : M) := retreat b (alcove b z x y) x (width (ports z))
def arrowPacket (b z x j : M) := lamAt (target b z x) j
declare_model_quote qSourcealcove for alcove [b, z, x, y]
declare_model_quote qSourcebefore for before [b, z, x, y]
declare_model_quote qSourcearrowPacket for arrowPacket [b, z, x, j]


theorem delayedTicket (b z x y : M) :
    Var (ports (alcove b z x y)) (width (ports z)) (target b (alcove b z x y) x) := by
  have en : Normal (scope (tower b z x)) := growNormal ..
  have h := shiftSlot b (tower b z x) y en _ _ (targetGood en b x).1 (ticket ..)
  have q : target b (alcove b z x y) x =
      machine.shift (target b (tower b z x) x) Z (offset b y) := by
    rw [alcove,target,target,sinkScope _ _ _ en,side,side,←View.chInterp,changeShift]
  rw [q];exact h

theorem depthImp (x y : M) :
    depth (bin 4 x y) = S (supN (depth x) (depth y)) := by
  rw [bin,View.depthPair (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide)),
    View.connH,fstPair,sndPair,eqvHit _ _ rfl]

theorem viaArrow
    (ih : Permit v d c n r f (reverse b) (alcove b z x y) x (before b z x y) l)
    (en : Enforce v d c n f r b z (bin 4 x y))
    (src : Input v d b z (bin 4 x y) w) :
    Input v d b (tower b z x) y (appAt w l) ∧
    program (appAt w l) = feedN (program w)
      (congrN v (A b) x (I b) n r f (S (width (ports z)) ⊕ₚ offset b y)
        (useN ((S (width (ports z)) ⊕ₚ offset b y) ⊕ₚ offset b x) (width (ports z)))) := by
  obtain ⟨hc,k,m,h,wf,can,p⟩ := en
  change Place c n f r b z at p
  have o := p.2.1
  have place := p.next (targetGood o b x)
  have room : depth x ⊕ₚ lit 3 ≤ₚ d := by
    rw [depthImp] at h
    exact leTrans (leAddRight (leTrans (supLe.mp (leR _)).1 (leStep _)) _) h
  have ok := (Checker.wfBinary (ltLit (show 3 < 4 by decide))
    (ltLit (show 4 < 7 by decide)) c x y).mp wf
  have a := backRun ih ⟨hc,k,m,room,ok.1,(normImp can).1,place.delay y⟩
    (delayedTicket b z x y)
  rw [Input,sinkImp,origin,sideImp] at src
  have ao : Normal (scope (alcove b z x y)) := sinkNormal _ _ _ (growNormal ..)
  have bdy := Proves.app src a (originGood ao b x).1 (originGood ao b y).1
  have eq := bdy.2.1
  simp only [alcove,tower,sinkWidth _ _ _ (growNormal ..),widthGrow] at eq
  refine ⟨?_,eq⟩
  rw [← bdy.2.1] at bdy
  exact bdy

theorem arrowT
    (ih : Permit v d c n r f (reverse b) (alcove b z x y) x (before b z x y) l)
    (jh : Permit v d c n f r b (tower b z x) y (appAt w l) j) :
    Permit v d c n f r b z (bin 4 x y) w (arrowPacket b z x j) := by
  intro en src
  obtain ⟨bdy,eq⟩ := viaArrow ih en src
  obtain ⟨hc,k,m,h,wf,can,p⟩ := en
  change Place c n f r b z at p
  have o := p.2.1
  have gx := targetGood o b x
  have gy := targetGood o b y
  have ht : height (arr (target b z x) (target b z y)) ≤ₚ d := by
    rw [View.hArr gx.validity gy.validity,target,target,sideHeight,sideHeight,←depthImp]
    exact leTrans (leParts _ _) h
  have room : depth y ⊕ₚ lit 3 ≤ₚ d := by
    rw [depthImp] at h
    exact leTrans (leAddRight (leTrans (supLe.mp (leR _)).2 (leStep _)) _) h
  have ok := (Checker.wfBinary (ltLit (show 3 < 4 by decide))
    (ltLit (show 4 < 7 by decide)) c x y).mp wf
  have a := jh ⟨hc,k,m,room,ok.2,(normImp can).2,p.next gx⟩ bdy
  rw [Output,eq,tower,widthGrow,targetGrow,portsGrow,ghostGrow] at a
  rw [Output,congrImp,target,sideImp,arrowPacket]
  exact a.lam p.1.1 gx.validity gy.validity ht

#print axioms delayedTicket
#print axioms arrowT
end Relay
end Aperture.PRA.Finite.Expr.Plain
