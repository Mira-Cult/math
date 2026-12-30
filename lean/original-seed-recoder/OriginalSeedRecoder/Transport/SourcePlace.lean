import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceDisplace

/-! Environments are transported as arithmetic data, not as a universally
    quantified property about all future binders. -/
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


def Place (c n f r b z : M) :=
  Clean (ports z) ∧ Normal (scope z) ∧ Nums c (scope z) (ghost z) (ports z) n ∧
  Var (ports z) f (relation (scope z) (A b) (J b) (K b)) ∧ Var (ports z) r (opposed b z)
def placeN (c n f r b z : M) :=
  both (tidyN (ports z)) (both (BoolCode.test (View.chScope (raising Z Z) (scope z)) (scope z))
    (both (numsN c (scope z) (ghost z) (ports z) n)
      (both (knowsN (ports z) f (relation (scope z) (A b) (J b) (K b)))
            (knowsN (ports z) r (opposed b z)))))

declare_model_quote qSourceplaceN for placeN [c, n, f, r, b, z] unfolding [placeN, raising]

variable {c n f r b z t : M}

theorem placeIff : placeN c n f r b z = O ↔ Place c n f r b z := by
  simp only [placeN,Place,View.Normal,BoolCode.both_iff,BoolCode.test_iff,cleanIff,numsIff,varIff]
theorem Place.next (h : Place c n f r b z) (ht : Good t) :
    Place c n f r b (grow z t) := by
  obtain ⟨o,_,u,a,v⟩ := h
  simp only [Place,portsGrow,scopeGrow,ghostGrow,opposed,← relationWk]
  exact ⟨o.next ht.weaker,View.normalScope ..,u.step _,a.next _,v.next _⟩
theorem Place.flip (h : Place c n f r b z) : Place c n r f (reverse b) z := by
  obtain ⟨o,e,u,a,v⟩ := h
  simp only [Place,opposed,reverse,A,I,J,K,order,fstPair,sndPair]
  exact ⟨o,e,u,v,a⟩
theorem originFlip (b z x : M) : origin (reverse b) z x = target b z x := by
  simp only [origin,target,reverse,A,I,J,K,order,fstPair,sndPair]
theorem targetFlip (b z x : M) : target (reverse b) z x = origin b z x := by
  simp only [origin,target,reverse,A,I,J,K,order,fstPair,sndPair]
theorem offsetFlip (b x : M) : offset (reverse b) x = offset b x := by
  simp only [offset,reverse,A,I,order,fstPair,sndPair]

def readPlace {α : Sort _} (p : M → M → M → M → M → M → α) (z _i a : M) :=
  p (F a) (F (G a)) (F (G (G a))) (F (G (G (G a)))) (G (G (G (G a)))) z

theorem Place.delay (h : Place c n f r b z) (x : M) : Place c n f r b (sink b z x) := by
  have k : checks (M:=M) (readPlace Place) :=
    ⟨readPlace placeN (F sym) Z (G (G sym)),by
      intro u;simp only [readPlace,omega_quote,placeIff]⟩
  have j := carry (readPlace Place) k (by intro w i a t _ o p;exact Place.next p o)
    x b z Z (pairN c (pairN n (pairN f (pairN r b)))) h.2.1
  simp only [readPlace,fstPair,sndPair] at j
  exact j h

theorem originHere (b z x : M) :
    Var (ports (grow z (origin b z x))) (width (ports z)) (origin b (grow z (origin b z x)) x) := by
  rw [portsGrow,originGrow,PA.plus]
  simpa only [weakLength] using Var.here (weak (ports z)) (wk (origin b z x))

#print axioms Place.delay
end Relay
end Aperture.PRA.Finite.Expr.Plain
