import OriginalSeedRecoder.Transport.PortCanonical
import OriginalSeedRecoder.Transport.PortNat
import OriginalSeedRecoder.Transport.PortRefl
import OriginalSeedRecoder.Transport.PortViews
import OriginalSeedRecoder.Transport.OmegaSetOpen
import OriginalSeedRecoder.Transport.OmegaTwice
import OriginalSeedRecoder.Transport.OmegaUnbox

/-! Validity and height of the comprehension receiver. Weakening the syntax context for a name does not allocate a numerical port. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (wkScope part edge pt older over point equal fresh quant arr double inside scopeBox
  specialized component interp enter depth eH hInterp hDouble hArr hEqual hEquiv hWk
  normalPush normalScope normalEnter nEqual)
open Checker (ContextOK pushM)

variable {c e s g D n d x y a : M}

theorem Good.atAge (h : Good a) (i : M) : Good (ageShift i a) := by
  refine ⟨?_,ageMobile h.2 _⟩
  change machine.shift (ageShift i a) Z Z = _
  have k : mobile i a := by
    rcases Checker.peel i with p|⟨j,p⟩
    · rw [p];exact h.2
    · rw [p,mobileSucc];exact h.validity
  rw [ageDeBruijn k,h.1]

theorem Good.boxed (h : Good a) : Good (uni a) := by
  rw [← View.quantSucc Z]
  exact h.quant _

theorem Nums.addSet (h : Nums c e D g n) (hc : ContextOK c) (s : M) :
    Nums (pushM c (S s)) e D g n := by
  rw [Nums,Checker.depthMiss hc (Equations.nz s)]
  exact h

theorem Nums.place (h : Nums c e D g n) (hc : ContextOK c) (s x : M) :
    Nums (pushM c (S s)) (View.push e (S s) x) D g n := by
  rw [Nums,Checker.depthMiss hc (Equations.nz s),View.pushS]
  simp only [View.numVar,fstPair]
  simp only [Nums,View.numVar] at h
  exact h

namespace Package
def cap (s a : M) := supN (eH s) (depth a)
theorem left (s a : M) : eH s ≤ₚ cap s a := (supLe.mp (leR (cap s a))).1
theorem right (s a : M) : depth a ≤ₚ cap s a := (supLe.mp (leR (cap s a))).2

theorem pay {y : M} (m : cap s a ⊕ₚ lit 16 ≤ₚ d) (u : y ≤ₚ cap s a) (j : Nat)
    (k : j ≤ 16) : y ⊕ₚ lit j ≤ₚ d :=
  leTrans (leAddRight u _) (leTrans (leAddLeft _ (leLiteral k)) m)

theorem room (m : cap s a ⊕ₚ lit 16 ≤ₚ d) (j : Nat) (k : j ≤ 16) : cap s a ⊕ₚ lit j ≤ₚ d :=
  pay m (leR _) j k

theorem partGood (s a : M) (h : View.Normal e) (u : machine.normal x) :
    Good (part s e a x) := interpGood (normalPush _ h u) a

theorem edgeGood (s : M) (u : machine.normal x) (w : machine.normal y) :
    Good (edge s x y) := by
  refine ⟨nEqual (S s) ?_ ?_,mEqual ..⟩
  · rw [older,point,sndPair,pt,point,sndPair];exact u
  · rw [pt,point,sndPair];exact w

theorem hereGood (s : M) (u : machine.normal x) :
    Good (equal (S s) (pt x) (pt x)) := by
  have h : machine.normal (G (pt x)) := by rw [pt,point,sndPair];exact u
  exact ⟨nEqual (S s) h h,mEqual ..⟩

theorem overGood (s x : M) : Good (equal (S s) (over (S s) (pt x)) fresh) := by
  refine ⟨nEqual (S s) ?_ ?_,mEqual ..⟩
  · rw [over,point,sndPair]; exact machine.normalShift ..
  · rw [fresh,point,sndPair]; exact PA.normalVar _

theorem insideGood (s e a x : M) : Good (inside s e a x) :=
  (overGood s x).arr (((interpGood (normalEnter e (S s)) a).atAge O).double)

theorem boxGood (s e a x : M) : Good (scopeBox s e a x) := (insideGood ..).boxed

theorem componentGood (e a s : M) : Good (component e a s) := by
  rcases Checker.peel s with h|⟨s,h⟩
  · rw [h,View.componentZero];exact (interpGood (normalEnter ..) _).double
  · rw [h,View.componentSet];exact boxGood ..

theorem specGood (e a s : M) : Good (specialized e a s) :=
  ((componentGood e a s).equiv (interpGood (normalEnter e s) a)).quant s

theorem partH (s e a x : M) : height (part s e a x) = depth a := hInterp ..
theorem edgeH (s x y : M) : height (edge s x y) = eH (S s) := hEqual ..

theorem boundEqDouble (s a : M) : supN (eH (S s)) (S (S (depth a))) ≤ₚ S (S (cap (S s) a)) :=
  supLe.mpr ⟨leTrans (left ..) (leTrans (leStep _) (leStep _)), leSucc (leSucc (right ..))⟩

theorem insideH (s e a x : M) : height (inside s e a x) ≤ₚ S (S (S (cap (S s) a))) := by
  have f := interpGood (normalEnter e (S s)) a
  rw [inside,hArr (overGood s x).validity (f.atAge O).double.validity,
    hEqual,hDouble (f.atAge O).validity,heightAge f.validity,hInterp]
  exact leSucc (boundEqDouble s a)

theorem boxH (s e a x : M) : height (scopeBox s e a x) ≤ₚ S (S (S (S (cap (S s) a)))) := by
  rw [scopeBox,heightUni]; exact leSucc (insideH ..)

theorem componentH (e a s : M) : height (component e a s) ≤ₚ S (S (S (S (cap s a)))) := by
  rcases Checker.peel s with h|⟨s,h⟩
  · rw [h,View.componentZero,hDouble (interpGood (normalEnter e Z) a).validity,hInterp]
    exact leSucc (leSucc (leTrans (right ..) (leTrans (leStep _) (leStep _))))
  · rw [h,View.componentSet];exact boxH ..

theorem specH (e a s : M) : height (specialized e a s) ≤ₚ cap s a ⊕ₚ lit 9 := by
  rw [specialized,View.hQuant,hEquiv (componentGood e a s).validity
    (interpGood (normalEnter e s) a).validity,hInterp,View.qHBig]
  simp only [lit,addS,addZ]
  apply leSucc;apply leSucc;apply leSucc;apply leSucc;apply leSucc
  exact supLe.mpr ⟨componentH e a s,leTrans (right ..)
    (leTrans (leStep _) (leTrans (leStep _) (leTrans (leStep _) (leStep _))))⟩

#print axioms specH
end Package
end Aperture.PRA.Finite.Expr.Plain
