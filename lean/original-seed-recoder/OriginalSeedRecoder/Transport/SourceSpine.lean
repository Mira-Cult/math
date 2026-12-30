import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceZone

/-! The only unbounded part of an input displacement is the right
    implication spine. Its cursor is total after S(formula code) steps
    even in a nonstandard model. -/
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


def pack (x b z : M) := pairN x (pairN b z)
def advanceD (x b z : M) :=
  eqv (F x) (lit 4) (pack (G (G x)) b (grow z (target b z (F (G x))))) (pack x b z)
def turn : PR 1 := advanceD (F sym) (F (G sym)) (G (G sym))
def drift (x b z : M) := run turn (S x) (pack x b z)
declare_model_quote qSourcepack for pack [x, b, z]
declare_model_quote qSourceadvanceD for advanceD [x, b, z]
declare_model_quote qSourcedrift for drift [x, b, z]

theorem turnEq (x b z : M) :
    at1 turn (pack x b z) = advanceD x b z := by
  simp only [turn,pack,omega_quote,fstPair,sndPair]
theorem turnStop {x : M} (h : F x ≠ lit 4) (b z : M) :
    at1 turn (pack x b z) = pack x b z := by rw [turnEq,advanceD,eqvMiss _ _ h]
theorem turnRight (a y b z : M) : at1 turn (pack (bin 4 a y) b z) =
    pack y b (grow z (target b z a)) := by
  rw [turnEq,advanceD,bin,fstPair,sndPair,sndPair,fstPair,eqvHit _ _ rfl]
theorem turnShort (x : M) : at1 turn x = x ∨ F (at1 turn x) <ₚ F x := by
  obtain ⟨x,b,z,rfl⟩ : ∃ x' b z, x = pack x' b z :=
    ⟨F x,F (G x),G (G x),by rw [pack,pair_decode,pair_decode]⟩
  by_cases h : F x = lit 4
  · right
    have a : G (G x) <ₚ x :=
      leTrans (leSucc (fieldR _)) (strictData (by rw [h];exact leLiteral (show 1 ≤ 4 by decide)))
    rw [turnEq,advanceD,eqvHit _ _ h,pack,pack,fstPair,fstPair]
    exact a
  · exact .inl (turnStop h b z)

theorem turnBound (x n : M) :
    at1 turn (run turn n x) = run turn n x ∨ F (run turn n x) ⊕ₚ n ≤ₚ F x := by
  refine Model.induction
    (fun i => at1 turn (run turn i x) = run turn i x ∨ F (run turn i x) ⊕ₚ i ≤ₚ F x)
    (by pra_matrix) ?_ ?_ n
  · right;rw [runZ,addZ];exact leR _
  · intro i prev
    rw [runS]
    rcases turnShort (run turn i x) with u|u
    · left;rw [u,u]
    · rcases prev with p|p
      · rw [p] at u;exact False.elim (notLT _ u)
      · right;rw [addS,←addSucc];exact leTrans (leAddRight u _) p

theorem driftStop (x b z : M) : at1 turn (drift x b z) = drift x b z := by
  refine (turnBound (pack x b z) (S x)).resolve_right ?_
  intro h
  rw [pack,fstPair] at h
  exact notLT x (leTrans (leParts' _ _) h)

theorem driftHere {x : M} (h : F x ≠ lit 4) (b z : M) :
    drift x b z = pack x b z := runStable (turnStop h b z) _

theorem driftRight (a y b z : M) :
    drift (bin 4 a y) b z = drift y b (grow z (target b z a)) := by
  have k : S y ≤ₚ bin 4 a y := by
    have d := Checker.smaller (d:=pairN a y) (leLiteral (show 3 ≤ 4 by decide))
    exact leTrans (leSucc (by simpa only [sndPair] using fieldR (pairN a y))) d
  unfold drift
  rw [←show O ⊕ₚ bin 4 a y = S (bin 4 a y) from by rw [O,addSucc,addZero],
    runPlus,O,runS,runZ,turnRight]
  exact pad rfl (driftStop y b _) k

#print axioms driftRight
end Relay
end Aperture.PRA.Finite.Expr.Plain
