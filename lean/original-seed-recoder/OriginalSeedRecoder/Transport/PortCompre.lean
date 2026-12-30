import OriginalSeedRecoder.Transport.PortSpec
import OriginalSeedRecoder.Transport.OmegaCompM

/-! All comprehension instances from the concrete two-binder transport interface. The printed term and its full type are fixed before any interaction. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (wkScope part edge pt older over point equal fresh quant arr double neg inside scopeBox
  specialized component interp enter depth eH hInterp hDouble hArr hEqual hEquiv hWk
  normalPush normalScope normalEnter nEqual witness alias)
open Checker (ContextOK pushM wfM normF)
variable {c e s g D n d x y a v i j u p : M}
namespace Package
open View (specFormula hNeg qHBig vInterp mH)
variable {T : Move M}

def testTy (e s a : M) := uni (neg (interp (View.enter e (S s)) (specFormula s a)))

def compCert (T : Move M) (v g e n s a : M) :=
  let b := testTy e s a
  let r := wkScope e
  let z := insertAt (neg (specialized r a s)) (witness s a r)
    (noWire (specWireN v s a)) (PA.last (wk b))
  lamAt b (appAt z (specCert T v (PA.plus g b) r n s a))

theorem testGood (e s a : M) : Good (testTy e s a) :=
  (interpGood (normalEnter e (S s)) (specFormula s a)).neg.boxed

theorem testW (e s a : M) : wk (testTy e s a) = testTy (wkScope e) s a := by
  rw [testTy,← View.chRaise,changeUni,View.chNeg,View.chInterp,View.chEnter];rfl

theorem compView (e s a : M) :
    interp e (Checker.comprehension s a) = neg (testTy e s a) := by
  rw [Checker.comprehension,Pairing.viewEx,View.quantSucc];rfl

theorem specDepth (s a : M) : depth (specFormula s a) ≤ₚ cap s a ⊕ₚ lit 7 := by
  have h : mH s ≤ₚ S (S (cap s a)) := by
    rcases Checker.peel s with rfl|⟨i,rfl⟩
    · rw [View.mHZero]
      exact leSucc (leSucc (leZ _))
    · rw [View.mHSucc];exact leSucc (leSucc (left ..))
  rw [← hInterp Z,specFormula,Pairing.viewAll,View.hQuant,View.interpBic,
    hEquiv (vInterp ..) (vInterp ..),Pairing.viewMember,View.hMem,hInterp,View.depthLift,qHBig]
  simp only [lit,addS,addZ]
  apply leSucc;apply leSucc;apply leSucc;apply leSucc;apply leSucc
  exact supLe.mpr ⟨h,leTrans (right ..) (leTrans (leStep _) (leStep _))⟩

theorem testH (e s a : M) : height (neg (testTy e s a)) ≤ₚ cap s a ⊕ₚ lit 10 := by
  rw [hNeg (testGood ..).validity,testTy,heightUni,hNeg (vInterp ..),hInterp]
  simpa only [lit,addS,addZ] using leSucc (leSucc (leSucc (specDepth s a)))

theorem wireT (en : View.Normal e) (k : s ≤ₚ v) (m : cap s a ⊕ₚ lit 16 ≤ₚ d)
    (w : wfM (pushM c s) a ≠ Z) :
    Wired nativeB v d (noWire (specWireN v s a))
      (opened (neg (interp (View.enter e (S s)) (specFormula s a))) (witness s a e))
      (neg (specialized e a s)) := by
  apply (View.sealComp en k w).finish
  · rw [opened,heightPlug (View.vNeg (vInterp ..)),hNeg (vInterp ..),hInterp]
    refine leTrans (leSucc (specDepth ..)) ?_
    simpa only [lit,addS,addZ] using room m 8 (by decide)
  · rw [hNeg (specGood ..).validity]
    refine leTrans (leSucc (specH ..)) ?_
    simpa only [lit,addS,addZ] using room m 10 (by decide)

theorem compT (move : Moves v d T) (ok : Clean g) (k : s ≤ₚ v)
    (m : cap s a ⊕ₚ lit 16 ≤ₚ d) (hc : ContextOK c)
    (w : wfM (pushM c s) a ≠ Z) (can : normF a = a) (ns : Nums c e D g n) :
    Proves nativeB v d D g (compCert T v g e n s a) (compreN v s a n (width g))
      (interp e (Checker.comprehension s a)) := by
  have h := testGood e s a
  have bound := leTrans (testH e s a) (room m 10 (by decide))
  let b := testTy e s a
  have o : Clean (PA.plus g b) := ok.next h.weaker
  have z := specT (e:=wkScope e) move o k m hc w can (ns.step _)
  rw [plusWidth] at z
  have p : Proves nativeB v d (consN O D) (PA.plus g b)
      (PA.last (wk b)) (varN Z) (testTy (wkScope e) s a) := by
    rw [← testW];exact PA.newest _ _
  have q := Proves.wire (a:=neg (interp (View.enter (wkScope e) (S s)) (specFormula s a))) p
    (View.witnessNormal s a (wkScope e)) (wireT (e:=wkScope e) (normalScope ..) k m w)
  rw [compView]
  refine Proves.lam (a:=b) (b:=bot) ?_ ok.1 h.validity botGood.validity bound
  rw [PA.wkBot]
  exact q.app z (specGood ..).1 botGood.1

#print axioms compT
end Package
end Aperture.PRA.Finite.Expr.Plain
