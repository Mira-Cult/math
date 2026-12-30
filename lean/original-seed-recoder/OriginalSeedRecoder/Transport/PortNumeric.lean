import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortTransport
import OriginalSeedRecoder.Transport.SourceTransportQuote

/-! Transport at the numerical sort. This module only takes the explicit stability packet at the substituted environment as an input to the translation; it does not assume validity of the emitted derivation. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (arr neg double equal tm num interp push enter depth nDouble hInterp hDouble)
open Checker (nWf hasM substM)

namespace ByEquality

variable {c e D g ns x y a i j d v stage : M}

theorem numerical {c x : M} (h : hasM c Z x ≠ Z) : x = pairN Z (G x) ∧ nWf c (G x) ≠ Z := by
  have k : hasM c Z (pairN (F x) (G x)) ≠ Z := by rw [pair_decode];exact h
  rcases Checker.peel (F x) with u|⟨s,u⟩
  · rw [u,Checker.hasNum] at k
    exact ⟨by rw [←u,pair_decode],k.1⟩
  · rw [u,Checker.hasSet] at k;exact False.elim (Equations.nz _ k.2)

theorem numericalEquality (hx : hasM c Z x ≠ Z) (hy : hasM c Z y ≠ Z) (e : M) :
    equal Z (tm e x) (tm e y) = double (eqt (View.num e (G x)) (View.num e (G y))) := by
  conv => lhs;rw [(numerical hx).1,(numerical hy).1,View.tmNum,View.tmNum,
    equal,condZ,View.point,View.point,sndPair,sndPair]

theorem numericalSub (hx : hasM c Z x ≠ Z) (e a : M) :
    interp e (substM Z Z x a) = interp (View.push e Z (View.num e (G x))) a := by
  conv => lhs;rw [(numerical hx).1,View.subN]

theorem numericalOpen (hx : hasM c Z x ≠ Z) (en : View.Normal e) (u : Numeric D (View.num e (G x))) (a : M) :
    interp e (substM Z Z x a) = opened (interp (enter e Z) a) (View.num e (G x)) := by
  rw [numericalSub hx,View.openInterp en u.normal]

def target (e y : M) := View.push e Z (View.num e (G y))
def cert (stage e g x y a i j : M) :=
  appAt stage (packet g (interp (enter e Z) a) (View.num e (G x)) (View.num e (G y)) i j)

declare_model_quote qTarget for target [e, y]

@[omega_quote] theorem qCert (s e g x y a i j : PR 1) (u : M) :
    at1 (cert s e g x y a i j) u = cert (at1 s u) (at1 e u) (at1 g u)
      (at1 x u) (at1 y u) (at1 a u) (at1 i u) (at1 j u) := by
  simp only [cert,omega_quote]

theorem height2 {a d : M} (k : a ⊕ₚ lit 16 ≤ₚ d) : S (S a) ≤ₚ d := by
  have q := leTrans (leAddLeft a (PA.size2 (leR (lit 16)))) k
  rw [addS,addS,addZ] at q;exact q

theorem checked (ok : Clean g) (en : View.Normal e) (k : depth a ⊕ₚ lit 16 ≤ₚ d)
    (n : Nums c e D g ns) (hx : hasM c Z x ≠ Z) (hy : hasM c Z y ≠ Z)
    (h : Var g i (equal Z (tm e x) (tm e y)))
    (t : Var g j (interp e (substM Z Z x a)))
    (stable : Proves nativeB v d D g stage (G (descN a))
      (arr (double (interp (target e y) a)) (interp (target e y) a))) :
    Proves nativeB v d D g (cert stage e g x y a i j)
      (substN v Z a ns (width g) i j) (interp e (substM Z Z y a)) := by
  have u := n.numeric (numerical hx).2
  have w := n.numeric (numerical hy).2
  have good := interpGood (View.normalPush Z en w.normal) a
  rw [numericalEquality hx hy] at h
  rw [numericalOpen hx en u] at t
  rw [substN,condZ,numericalSub hy]
  unfold cert
  refine stable.app ?_ good.double.1 good.1
  unfold target
  rw [←View.openInterp en w.normal] at good ⊢
  refine transportJ ok (leTrans (leParts' _ _) k) u w ?_ good h t
  rw [hDouble good.validity,View.openInterp en w.normal,hInterp]
  exact height2 k

#print axioms checked
end ByEquality

def transportNatWith (stab : M → M → M → M → M) (v e g _ns x y a i j : M) :=
  ByEquality.cert (stab v g (ByEquality.target e y) a) e g x y a i j

theorem transportNatBy {c e D g ns x y a i j d v : M} (stab : M → M → M → M → M)
    (stable : ∀ r : M, View.Normal r → depth a ⊕ₚ lit 6 ≤ₚ d →
      Proves nativeB v d D g (stab v g r a) (G (descN a))
        (arr (double (interp r a)) (interp r a)))
    (ok : Clean g) (en : View.Normal e) (k : depth a ⊕ₚ lit 16 ≤ₚ d)
    (n : Nums c e D g ns) (hx : hasM c Z x ≠ Z) (hy : hasM c Z y ≠ Z)
    (h : Var g i (equal Z (tm e x) (tm e y)))
    (t : Var g j (interp e (substM Z Z x a))) :
    Proves nativeB v d D g (transportNatWith stab v e g ns x y a i j)
      (substN v Z a ns (width g) i j) (interp e (substM Z Z y a)) := by
  refine ByEquality.checked ok en k n hx hy h t
    (stable _ (View.normalPush Z en (n.numeric (ByEquality.numerical hy).2).normal) ?_)
  exact leTrans (leAddLeft _ (Exec.ltLit (show 5 < 16 by decide))) k

#print axioms transportNatBy
end Aperture.PRA.Finite.Expr.Plain
