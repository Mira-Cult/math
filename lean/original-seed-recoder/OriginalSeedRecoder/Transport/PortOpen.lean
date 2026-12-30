import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortPackage

/-! Opening a higher-sort comprehension box via a genuine wire, reflexive equality, and stability. -/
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

def openSlotCert (v g s e a x p : M) :=
  let z := part s e a x
  let eq := equal (S s) (pt x) (pt x)
  appAt (stabCert v g (View.push e (S s) x) a)
    (appAt (insertAt (arr eq (double z)) (alias s Z x) (unboxWireN v (S s) a) p)
      (reflSetCert g s (pt x)))

def openBoxCert (v g s e a x : M) :=
  let b := scopeBox s e a x
  lamAt b (openSlotCert v (PA.plus g b) s (wkScope e) a (wk x) (PA.last (wk b)))

def openBoxN (v s a l : M) :=
  bindN (feedN (G (descN a)) (feedN
    (sealN (varN Z) (unboxWireN v (S s) a)) (reflN (S s) l)))

declare_model_quote qOpenSlotCert for openSlotCert [v, g, s, e, a, x, p] at z
declare_model_quote qOpenBoxCert for openBoxCert [v, g, s, e, a, x] at z
declare_model_quote qOpenBoxN for openBoxN [v, s, a, l] at z

theorem openSlotT (ok : Clean g) (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (w : wfM (pushM c (S s)) a ≠ Z) (en : View.Normal e) (nx : machine.normal x)
    (b : Proves nativeB v d D g p u (scopeBox s e a x)) (l : M) :
    Proves nativeB v d D g (openSlotCert v g s e a x p)
      (feedN (G (descN a)) (feedN (sealN u (unboxWireN v (S s) a)) (reflN (S s) l)))
      (part s e a x) := by
  have ug := partGood s a en nx
  have eq := hereGood s nx
  have wire := View.unboxWire (d:=d) k w en nx
  have h : Wired nativeB v d (unboxWireN v (S s) a)
      (opened (inside s e a x) (alias s Z x))
      (arr (equal (S s) (pt x) (pt x)) (double (part s e a x))) := by
    apply wire.finish
    · rw [opened,heightPlug (insideGood s e a x).validity]
      exact leTrans (insideH ..) (by simpa only [lit,addS,addZ] using room m 3 (by decide))
    · change height (arr _ (double (part s e a x))) ≤ₚ d
      rw [hArr eq.validity ug.double.validity,hEqual,hDouble ug.validity,partH]
      exact leTrans (leSucc (boundEqDouble s a)) (by simpa only [lit,addS,addZ] using room m 3 (by decide))
  have ref : Proves nativeB v d D g (reflSetCert g s (pt x)) (reflN (S s) l)
      (equal (S s) (pt x) (pt x)) := by
    have r : eH (S s) ≤ₚ d := by simpa only [lit,addZ] using pay m (left ..) 0 (by decide)
    have q := reflSetT (v:=v) (B:=nativeB) (D:=D) ok s (pt x) r
    rw [reflN,condS] at q ⊢;exact q
  have h' := Proves.wire (a:=inside s e a x) b (View.aliasNormal s Z nx) h
  have z := h'.app ref eq.1 ug.double.1
  exact (stableT ok (normalPush (S s) en nx) (pay m (right ..) 6 (by decide))).app z ug.double.1 ug.1

theorem boxPartH (s e a x : M) :
    supN (height (scopeBox s e a x)) (height (part s e a x)) ≤ₚ S (S (S (S (cap (S s) a)))) := by
  rw [partH]
  exact supLe.mpr ⟨boxH ..,leTrans (right ..)
    (leTrans (leStep _) (leTrans (leStep _) (leTrans (leStep _) (leStep _))))⟩

theorem openBoxT (ok : Clean g) (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (w : wfM (pushM c (S s)) a ≠ Z) (en : View.Normal e) (nx : machine.normal x) (l : M) :
    Proves nativeB v d D g (openBoxCert v g s e a x) (openBoxN v s a l)
      (arr (scopeBox s e a x) (part s e a x)) := by
  have hg := boxGood s e a x
  have ug := partGood s a en nx
  have size : height (arr (scopeBox s e a x) (part s e a x)) ≤ₚ d := by
    rw [hArr hg.validity ug.validity]
    exact leTrans (leSucc (boxPartH ..)) (by simpa only [lit,addS,addZ] using room m 5 (by decide))
  refine Proves.lam ?_ ok.1 hg.validity ug.validity size
  rw [View.partW]
  refine openSlotT (e:=wkScope e) (x:=wk x) (ok.next hg.weaker) k m w (normalScope ..) (machine.normalShift ..) ?_ l
  rw [← View.wkBox]
  exact PA.newest _ _

#print axioms openBoxT
end Package
end Aperture.PRA.Finite.Expr.Plain
