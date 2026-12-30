import OriginalSeedRecoder.Transport.PortInsert

/-! Closing uses two ordinary assumptions and the same inherited name. The two equalities of absolute port addresses are explicit. -/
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
variable {T : Move M}

def closeSlotCert (T : Move M) (v g e n s a x y j : M) :=
  let h := edge s x y
  let b := wk (ageShift O (part s e a y))
  let g' := PA.plus (PA.plus g h) (neg b)
  lamAt h (PA.eta b (insertCert T v g' (wkScope (wkScope e)) n s a
    (wk (wk x)) (wk (wk y)) (width g) j))

def closeSlotN (v n s a l j : M) :=
  bindN (bindN (feedN (varN Z) (substN v (S s) a n (S (S l)) l j)))

theorem plusWidth (g a : M) : width (PA.plus g a) = S (width g) := by
  rw [PA.plus,widthCons,weakLength]

theorem newest (g a : M) : Var (PA.plus g a) (width g) (wk a) := by
  have h := Var.here (weak g) (wk a)
  rw [weakLength] at h;exact h

theorem closeSlotT (move : Moves v d T) (ok : Clean g)
    (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (hc : ContextOK c) (w : wfM (pushM c (S s)) a ≠ Z) (can : normF a = a)
    (en : View.Normal e) (nx : machine.normal x) (ny : machine.normal y)
    (ns : Nums c e D g n) (f : Var g j (ageShift Z (part s e a x))) :
    Proves nativeB v d D g (closeSlotCert T v g e n s a x y j)
      (closeSlotN v n s a (width g) j) (arr (edge s x y) (double (ageShift O (part s e a y)))) := by
  let H := edge s x y
  let J := ageShift O (part s e a y)
  let G1 := PA.plus g H
  let G2 := PA.plus G1 (neg (wk J))
  have h : Good H := edgeGood s nx ny
  have hy := partGood s a en ny
  have t : Good J := hy.atAge O
  have ok1 : Clean G1 := ok.next h.weaker
  have ok2 : Clean G2 := ok1.next t.weaker.neg.weaker
  have hj : height J = depth a := by rw [show J = ageShift O (part s e a y) from rfl,heightAge hy.validity,partH]
  have size : height (arr H (double J)) ≤ₚ d := by
    rw [hArr h.validity t.double.validity,hDouble t.validity,hj,show height H = _ from edgeH s x y]
    exact leTrans (leSucc (boundEqDouble s a)) (by simpa only [lit,addS,addZ] using room m 3 (by decide))
  have size2 : height (double (wk J)) ≤ₚ d := by
    rw [hDouble t.weaker.validity,hWk t.validity,hj]
    simpa only [lit,addS,addZ] using pay m (right ..) 2 (by decide)
  have h2 : Var G2 (width g) (edge s (wk (wk x)) (wk (wk y))) := by
    have z := (newest g (edge s x y)).next (wk (neg (wk J)))
    rw [View.edgeW,View.edgeW] at z;exact z
  have f2 := (f.next (wk H)).next (wk (neg (wk J)))
  rw [View.partShiftW s e a x Z,View.partShiftW s (wkScope e) a (wk x) Z] at f2
  have n2 := (ns.step (wk H)).step (wk (neg (wk J)))
  have r := insertTwiceT (g:=G2) (x:=wk (wk x)) (y:=wk (wk y)) (e:=wkScope (wkScope e))
    move ok2 k m hc w can (normalScope ..) (machine.normalShift ..) (machine.normalShift ..) n2 h2 f2
  have len : width G2 = S (S (width g)) := by rw [show G2 = PA.plus (PA.plus g H) (neg (wk J)) from rfl,
      plusWidth,plusWidth]
  rw [len,← View.partShiftW,← View.partShiftW] at r
  refine Proves.lam (a:=H) (b:=double J) ?_ ok.1 h.validity t.double.validity size
  rw [View.wkDouble]
  exact PA.etaProves ok1.1 t.weaker.validity size2 r

#print axioms closeSlotT

def closeBoxCert (T : Move M) (v g e n s a x j : M) :=
  introU (closeSlotCert T v (lift (weak g)) (wkScope e) n s a (wk x) (variableN Z) j)

def makeBoxCert (T : Move M) (v g e n s a x : M) :=
  let b := part s e a x
  lamAt b (closeBoxCert T v (PA.plus g b) (wkScope e) n s a (wk x) (width g))

def makeBoxN (v s a n l : M) := bindN (bindN (closeSlotN v n s a (S l) l))

theorem closeInside (s e a x : M) :
    inside s e a x =
      arr (edge s (wk x) (variableN Z)) (double (ageShift O (part s (wkScope e) a (variableN Z)))) := by
  simp only [inside,edge,part,View.enter,over,older,pt,point,fresh,View.moreSucc,fstPair,sndPair]

theorem closeBoxT (move : Moves v d T) (ok : Clean g)
    (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (hc : ContextOK c) (w : wfM (pushM c (S s)) a ≠ Z) (can : normF a = a)
    (ns : Nums c e D g n) (f : Var g j (part s e a x)) :
    Proves nativeB v d D g (closeBoxCert T v g e n s a x j)
      (bindN (closeSlotN v n s a (width g) j)) (scopeBox s e a x) := by
  have bound : height (scopeBox s e a x) ≤ₚ d :=
    leTrans (boxH ..) (by simpa only [lit,addS,addZ] using room m 4 (by decide))
  refine Proves.bindU (a:=inside s e a x) ?_ ok (insideGood ..).validity bound
  have q := f.poly
  rw [View.partW] at q
  have r := closeSlotT (x:=wk x) (y:=variableN Z) (e:=wkScope e) move ok.weaker.raised k m hc w can
    (normalScope ..) (machine.normalShift ..) (PA.normalVar _) ns.name q
  rw [liftLength,weakLength] at r
  rw [closeInside]
  exact r

theorem makeBoxT (move : Moves v d T) (ok : Clean g)
    (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (hc : ContextOK c) (w : wfM (pushM c (S s)) a ≠ Z) (can : normF a = a)
    (en : View.Normal e) (nx : machine.normal x) (ns : Nums c e D g n) :
    Proves nativeB v d D g (makeBoxCert T v g e n s a x)
      (makeBoxN v s a n (width g)) (arr (part s e a x) (scopeBox s e a x)) := by
  have hg := boxGood s e a x
  have ug := partGood s a en nx
  have size : height (arr (part s e a x) (scopeBox s e a x)) ≤ₚ d := by
    rw [hArr ug.validity hg.validity,View.supComm]
    exact leTrans (leSucc (boxPartH ..)) (by simpa only [lit,addS,addZ] using room m 5 (by decide))
  refine Proves.lam ?_ ok.1 ug.validity hg.validity size
  have u := newest g (part s e a x)
  rw [View.partW] at u
  have r := closeBoxT (g:=PA.plus g (part s e a x)) move (ok.next ug.weaker) k m hc w can
    (ns.step _) u
  rw [plusWidth] at r
  rw [View.wkBox]
  exact r

#print axioms makeBoxT
end Package
end Aperture.PRA.Finite.Expr.Plain
