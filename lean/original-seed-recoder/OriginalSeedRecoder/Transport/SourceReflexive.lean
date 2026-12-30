import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceSlices
import OriginalSeedRecoder.Transport.PortViews
import OriginalSeedRecoder.Transport.PortNumeric
import OriginalSeedRecoder.Transport.SourcePABase

/-! Equality introduction uses a zero-slot calculation for the numerical
    sort and a quantified pair of identities for positive sorts. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open PA (eta etaProves plus revRefl addVar)


def zeroReflCert (g x : M) :=
  eta (Expr.eqt x x) (castAt (wk (Expr.eqt x x)) (revRefl (wk x)) (fetchAt (PA.plus g (View.neg (Expr.eqt x x))) Z))

def reflCert (g e s x : M) :=
  cond s (zeroReflCert g (View.num e (G x))) (reflSetCert g (P s) (View.tm e x))

declare_model_quote qReflCert for reflCert [g, e, s, x] at y unfolding [reflCert, zeroReflCert]

theorem zeroReflT {v d D g x : M} (k : lit 16 ≤ₚ d) (ok : Clean g)
    (o : Var g Z token) (h : Numeric D x) :
    Proves nativeB v d D g (zeroReflCert g x) (outerN (width g)) (View.double (Expr.eqt x x)) := by
  have y : Var (PA.plus g (View.neg (Expr.eqt x x))) Z token := addVar o _
  have r := (y.get (B:=nativeB) (v:=v) (d:=d) (D:=consN O D)).cvt (PA.reflexive (numericWeak h O))
  rw [←PA.wkEq] at r
  have w : height (View.double (Expr.eqt x x)) ≤ₚ d := by
    rw [View.hDouble (View.vEqt ..),View.hEqt];exact PA.size2 k
  have t := etaProves ok.1 (View.vEqt x x) w r
  simp only [PA.plus,widthCons,weakLength] at t
  exact t

theorem reflT {c e v d D g n s x : M} (k : View.eH s ⊕ₚ lit 16 ≤ₚ d) (ok : Clean g)
    (o : Var g Z token) (n0 : Nums c e D g n) (hx : Checker.hasM c s x ≠ Z) :
    Proves nativeB v d D g (reflCert g e s x) (reflN s (width g))
      (View.interp e (Checker.equality s x x)) := by
  change Proves _ _ _ _ _ _ _ (View.interp e (pairN O (pairN s (pairN x x))))
  rw [View.interpEq]
  rcases Checker.peel s with rfl|⟨b,rfl⟩
  · rw [reflCert,condZ,reflN,condZ,ByEquality.numericalEquality hx hx]
    exact zeroReflT (leTrans (leParts' ..) k) ok o (n0.numeric (ByEquality.numerical hx).2)
  · rw [reflCert,condS,predS]
    exact reflSetT ok _ _ (leTrans (leParts ..) k)


def part27 : Slice where
  glue := joint (fun _ _ _ h _ _ _ _ e _ g _ _ b =>
    appAt (fetchAt g (head b)) (reflCert g e (F h) (G h)))

theorem step27 (M : Type) [Ops M] [Model M] : Step M 27 part27 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨_,_,bound,ok,en,tok,num,_,suc⟩ := ready
  obtain ⟨⟨_,hx⟩,r⟩ := (Checker.rule27 c h p q _).mp (pos good.2).symm
  rw [restrictR r] at suc
  rw [costEq (scan27 h p q)] at bound
  rw [Done,emit27]
  simp only [part27,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  refine Proves.app suc.topR.get ?_ (interpGood en _).1 botGood.1
  exact reflT bound ok tok num hx

#print axioms step27
end Aperture.PRA.Finite.Expr.Plain
