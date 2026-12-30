import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceSpine

/-! The input can flow through the right spine. At the first different
    connective, zero, one or two more ordinary binders are needed.
    The same expression acts on ordinary and nonstandard formula codes. -/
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



def chosen (b x : M) := chosenN (S (A b)) (I b) x
def opposed (b z : M) := relation (scope z) (A b) (K b) (J b)
def joined (b z x y : M) := arr (target b z x) (neg (target b z y))
def orZone (b z x y : M) :=
  grow (grow z (neg (target b z x))) (wk (neg (target b z y)))
def existential (b z t x : M) := exBox (scope z) (A b) (I b) (K b) t x
def finalZone (t d b z : M) :=
  let x := F d
  let y := G d
  eqv t (lit 1) (cond (chosen b (F y)) z (grow z (opposed b z)))
   (eqv t (lit 3) (grow z (target b z d))
   (eqv t (lit 5) (grow z (joined b z x y))
   (eqv t (lit 6) (orZone b z x y)
   (less (lit 7) t (grow z (existential b z x y)) z))))
def sink (b z x : M) :=
  let out := drift x b z
  finalZone (F (F out)) (G (F out)) (F (G out)) (G (G out))

declare_model_quote qSourcechosen for chosen [b, x]
declare_model_quote qSourceopposed for opposed [b, z]
declare_model_quote qSourcejoined for joined [b, z, x, y]
declare_model_quote qSourceorZone for orZone [b, z, x, y]
declare_model_quote qSourceexistential for existential [b, z, t, x]
declare_model_quote qSourcefinalZone for finalZone [t, d, b, z]
declare_model_quote qSourcesink for sink [b, z, x]


theorem sinkImp (b z x y : M) :
    sink b z (bin 4 x y) = sink b (grow z (target b z x)) y := by
  simp only [sink,driftRight]
theorem sinkHere {t : M} (h : t ≠ lit 4) (b z d : M) :
    sink b z (pairN t d) = finalZone t d b z := by
  have n : F (pairN t d) ≠ lit 4 := by rw [fstPair];exact h
  simp only [sink,driftHere n,pack,fstPair,sndPair]

theorem sinkZero (b z d : M) :
    sink b z (pairN (lit 0) d) = z := by
  rw [sinkHere (ltNe (ltLit (show 0 < 4 by decide))),finalZone]
  simp (config:={decide:=true}) only [large (leLiteral (show 0 ≤ 7 by decide)),eqvLit,ite_false]
theorem sinkEq (b z t x y : M) :
    sink b z (bin 1 t (pairN x y)) = cond (chosen b x) z (grow z (opposed b z)) := by
  rw [bin,sinkHere (ltNe (ltLit (show 1 < 4 by decide))),finalZone]
  simp (config:={decide:=true}) only [eqvLit,ite_true,fstPair,sndPair]
theorem sinkMem (b z t x y : M) :
    sink b z (bin 2 t (pairN x y)) = z := by
  rw [bin,sinkHere (ltNe (ltLit (show 2 < 4 by decide))),finalZone]
  simp (config:={decide:=true}) only [large (leLiteral (show 2 ≤ 7 by decide)),eqvLit,ite_false]
theorem sinkNeg (b z a : M) :
    sink b z (pairN (lit 3) a) = grow z (target b z a) := by
  rw [sinkHere (ltNe (ltLit (show 3 < 4 by decide))),finalZone]
  simp (config:={decide:=true}) only [eqvLit,ite_true,ite_false]
theorem sinkAnd (b z x y : M) :
    sink b z (bin 5 x y) = grow z (joined b z x y) := by
  rw [bin,sinkHere (ltNe (ltLit (show 4 < 5 by decide))).symm,finalZone]
  simp (config:={decide:=true}) only [eqvLit,ite_true,ite_false,fstPair,sndPair]
theorem sinkOr (b z x y : M) :
    sink b z (bin 6 x y) = orZone b z x y := by
  rw [bin,sinkHere (ltNe (ltLit (show 4 < 6 by decide))).symm,finalZone]
  simp (config:={decide:=true}) only [eqvLit,ite_true,ite_false,fstPair,sndPair]
theorem sinkAll (b z t a : M) :
    sink b z (bin 7 t a) = z := by
  rw [bin,sinkHere (ltNe (ltLit (show 4 < 7 by decide))).symm,finalZone]
  simp (config:={decide:=true}) only [large (leLiteral (show 7 ≤ 7 by decide)),eqvLit,ite_false]

theorem sinkEx' {r : M} (h : lit 8 ≤ₚ r) (b z t a : M) :
    sink b z (pairN r (pairN t a)) = grow z (existential b z t a) := by
  have k (n : Nat) (g : n < 8) : r ≠ lit n := (ltNe (leTrans (ltLit g) h)).symm
  rw [sinkHere (k 4 (by decide)),finalZone]
  simp only [eqvMiss _ _ (k 1 (by decide)),eqvMiss _ _ (k 3 (by decide)),eqvMiss _ _ (k 5 (by decide)),
    eqvMiss _ _ (k 6 (by decide)),small (show lit 7 <ₚ r from h),fstPair,sndPair]

#print axioms sinkImp
#print axioms sinkEq
end Relay
end Aperture.PRA.Finite.Expr.Plain
