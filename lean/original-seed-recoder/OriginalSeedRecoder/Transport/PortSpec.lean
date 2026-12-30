import OriginalSeedRecoder.Transport.PortCloseSlot
import OriginalSeedRecoder.Transport.SourceSpecNum

/-! The two directions of the box-transport equivalence are checked at the same input context and output height. The numerical split uses the direct stability proof. -/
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
open View (equiv)
variable {T : Move M}

def setCert (T : Move M) (v g e n s a x : M) :=
  let L := arr (scopeBox s e a x) (part s e a x)
  let R := arr (part s e a x) (scopeBox s e a x)
  let b := Pairing.fork g L R
  Pairing.bothCert L R (openBoxCert v b s (wkScope e) a (wk x))
    (makeBoxCert T v b (wkScope e) n s a (wk x))

def specCert (T : Move M) (v g e n s a : M) :=
  cond s (specNumCert v g e a)
    (introU (setCert T v (lift (weak g)) (wkScope e) n (P s) a (variableN Z)))

theorem forkWidth (g a b : M) : width (Pairing.fork g a b) = S (width g) := plusWidth ..

theorem setT (move : Moves v d T) (ok : Clean g)
    (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (hc : ContextOK c) (w : wfM (pushM c (S s)) a ≠ Z) (can : normF a = a)
    (en : View.Normal e) (nx : machine.normal x) (ns : Nums c e D g n) :
    Proves nativeB v d D g (setCert T v g e n s a x)
      (Pairing.bothN (openBoxN v s a (S (S (width g)))) (makeBoxN v s a n (S (width g))))
      (equiv (scopeBox s e a x) (part s e a x)) := by
  let L := arr (scopeBox s e a x) (part s e a x)
  let R := arr (part s e a x) (scopeBox s e a x)
  have hg := boxGood s e a x
  have ug := partGood s a en nx
  have len : height (equiv (scopeBox s e a x) (part s e a x)) ≤ₚ d := by
    rw [hEquiv hg.validity ug.validity]
    exact leTrans (leSucc (leSucc (leSucc (leSucc (boxPartH ..)))))
      (by simpa only [lit,addS,addZ] using room m 8 (by decide))
  have h : Clean (Pairing.fork g L R) := Pairing.forkClean ok (hg.arr ug) (ug.arr hg)
  have p : Proves nativeB v d (consN O D) (Pairing.fork g L R)
      (openBoxCert v (Pairing.fork g L R) s (wkScope e) a (wk x))
      (openBoxN v s a (S (S (width g)))) (wk L) := by
    rw [show L = arr (scopeBox s e a x) (part s e a x) from rfl,View.wkArr,View.wkBox,View.partW]
    exact openBoxT h k m w (normalScope ..) (machine.normalShift ..) _
  have q := makeBoxT (x:=wk x) (e:=wkScope e) move h k m hc w can
    (normalScope ..) (machine.normalShift ..) (ns.step _)
  rw [forkWidth,← View.partW,← View.wkBox,← View.wkArr] at q
  exact Pairing.bothT (a:=L) (b:=R) ok (hg.arr ug) (ug.arr hg) len p q

theorem specT (move : Moves v d T) (ok : Clean g)
    (k : s ≤ₚ v) (m : cap s a ⊕ₚ lit 16 ≤ₚ d)
    (hc : ContextOK c) (w : wfM (pushM c s) a ≠ Z) (can : normF a = a)
    (ns : Nums c e D g n) :
    Proves nativeB v d D g (specCert T v g e n s a) (specN v s a n (width g))
      (specialized e a s) := by
  rcases Checker.peel s with h|⟨s,h⟩
  · subst_vars; rw [specCert,specN,condZ,condZ]
    exact specNumT ok (pay m (right ..) 7 (by decide))
  · subst_vars
    have size := leTrans (specH e a (S s)) (room m 9 (by decide))
    have z := (componentGood e a (S s)).equiv (interpGood (normalEnter e (S s)) a)
    rw [specialized,View.quantSucc,View.componentSet] at size
    rw [View.componentSet] at z
    rw [specCert,specN,condS,condS,predS,specialized,View.quantSucc,View.componentSet]
    refine Proves.bindU ?_ ok z.validity size
    have q := setT (e:=wkScope e) (x:=variableN Z) move ok.weaker.raised
      (leTrans (leStep _) k) m hc w can (normalScope ..) (PA.normalVar _) ns.name
    rw [liftLength,weakLength] at q
    exact q

#print axioms specT
end Package
end Aperture.PRA.Finite.Expr.Plain
