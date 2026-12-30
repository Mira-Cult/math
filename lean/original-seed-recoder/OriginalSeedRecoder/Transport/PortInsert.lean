import OriginalSeedRecoder.Transport.PortOpen

/-! The two consecutive fresh names of a higher-sort comprehension, separated from the implementation of the set transport packet. All requests are explicit. -/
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

abbrev Move (α : Type) := α → α → α → α → α → α → α → α → α → α → α

def Moves (v d : M) (T : Move M) : Prop :=
  ∀ {c e s g D n a i j p q : M},
    Clean g → View.Normal e → eH (S s) ⊕ₚ lit 12 ≤ₚ d → s ≤ₚ v →
    Nums c e D g n → ContextOK c → wfM c a ≠ Z → normF a = a →
    depth a ⊕ₚ lit 3 ≤ₚ d →
    Var g p (equal (S s) (View.lookup s i (G e)) (View.lookup s j (G e))) →
    Var g q (interp e (Checker.substM (S s) Z (pairN (S s) i) a)) →
    Proves nativeB v d D g (T v g e n s i j a p q) (substN v (S s) a n (width g) p q)
      (interp e (Checker.substM (S s) Z (pairN (S s) j) a))

def twiceTerm (s a : M) := Checker.liftM (S s) O (Checker.liftM (S s) O a)
def twiceScope (s e x y : M) := View.push (View.push e (S s) x) (S s) y
def insertCert (T : Move M) (v g e n s a x y i j : M) :=
  T v g (twiceScope s e x y) n s O Z (twiceTerm s a) i j

theorem insertEdge (s e x y : M) :
    equal (S s) (View.lookup s O (G (twiceScope s e x y))) (View.lookup s Z (G (twiceScope s e x y))) =
      edge s x y := by
  simp only [twiceScope,View.pushS,sndPair,O,View.lookupSame,View.lookupHere,edge,pt]

theorem insertTwiceT {T : Move M} (move : Moves v d T)
    (ok : Clean g) (k : s ≤ₚ v) (m : cap (S s) a ⊕ₚ lit 16 ≤ₚ d)
    (hc : ContextOK c) (w : wfM (pushM c (S s)) a ≠ Z) (can : normF a = a)
    (en : View.Normal e) (nx : machine.normal x) (ny : machine.normal y)
    (ns : Nums c e D g n) (h : Var g i (edge s x y))
    (f : Var g j (ageShift Z (part s e a x))) :
    Proves nativeB v d D g (insertCert T v g e n s a x y i j)
      (substN v (S s) a n (width g) i j) (ageShift O (part s e a y)) := by
  have h1 := Checker.ctxOK hc (S s)
  have h2 := Checker.ctxOK h1 (S s)
  have h3 := Checker.ctxOK h2 (S s)
  have f1 := Checker.liftWf (S s) O h1 w
  have f2 := Checker.liftWf (S s) O h2 f1
  have w2 := normLiftSet s O (normLiftSet s O can)
  have m1 := pay m (left ..) 12 (by decide)
  have m2 : depth (twiceTerm s a) ⊕ₚ lit 3 ≤ₚ d := by
    rw [twiceTerm,View.depthLift,View.depthLift];exact pay m (right ..) 3 (by decide)
  have n2 := ((ns.place hc s x).place h1 s y).addSet h2 s
  have n' : View.Normal (twiceScope s e x y) := normalPush _ (normalPush _ en nx) ny
  have u := View.insertTwice0 e x y w
  have b := View.insertTwice1 e x y w
  rw [← insertEdge s e x y] at h
  rw [part,← u] at f
  have z := move (i:=O) (j:=Z) (a:=twiceTerm s a) ok n' m1 k n2 h3 f2 w2 m2 h f
  rw [twiceTerm,substLift,substLift] at z
  rw [part,← b]
  exact z

#print axioms insertTwiceT
end Package
end Aperture.PRA.Finite.Expr.Plain
