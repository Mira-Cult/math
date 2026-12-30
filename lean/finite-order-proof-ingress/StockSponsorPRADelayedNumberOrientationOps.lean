import StockSponsorPRADelayedNumberLineOnce
import SourceProofTransport.Sponsor.StockSponsorTester

/-! Exact lockstep numerical Gauge argument/Line orientation. Both
term tracks and the Line track consume one and the same packed column.
An arbitrary model can verify the invariant by quantifier-free
induction over the common real number of steps. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberLocal
open Aperture.PRA
open Aperture.Bridge (PR)
open StockSponsor.Static (Rep foldStep)
open StockSponsor.Static.Numerals (Action Gauge)
open StockIndexedUnifiedPRRawRoles (lenPR)
open RichGentzen (E Line)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def A := Rep.ofInput (id : Action × E → Action × E)
def L := Rep.ofInput (id : Action × Line → Action × Line)
def argPR := (A.first.first.ifBit (A.first.second.E_mul A.second)
  (A.first.second.E_add A.second)).out.pr
def linePR := (L.first.first.ifBit (L.first.second.Line_refl.Line_mul L.second)
  (L.first.second.Line_refl.Line_add L.second)).out.pr

theorem arg_eval (row x : M) : at1 argPR (pairN row x) = argOnce row x := by
  unfold argPR Rep.ifBit A argOnce
  rw [Calc_change_M,Calc_pick_M]
  simp only [Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,Calc_K_M,lit_zero,
    Rep_E_mul_M,Rep_E_add_M]
  by_cases h : F row = Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

private theorem refl_word {X : Type} {u : X → Nat} {a : X → E}
    (p : Rep u a) (w : M) :
    at1 p.Line_refl.out.pr w = lnReflM (at1 p.out.pr w) := by
  unfold Rep.Line_refl lnReflM
  rw [args1_M]

private theorem add_word {X : Type} {u : X → Nat} {d e : X → Line}
    (p : Rep u d) (q : Rep u e) (w : M) :
    at1 (p.Line_add q).out.pr w = lnAddM (at1 p.out.pr w) (at1 q.out.pr w) := by
  unfold Rep.Line_add lnAddM
  rw [args2_M]

private theorem mul_word {X : Type} {u : X → Nat} {d e : X → Line}
    (p : Rep u d) (q : Rep u e) (w : M) :
    at1 (p.Line_mul q).out.pr w = lnMulM (at1 p.out.pr w) (at1 q.out.pr w) := by
  unfold Rep.Line_mul lnMulM
  rw [args2_M]

theorem line_eval (row d : M) : at1 linePR (pairN row d) = lineOnce row d := by
  unfold linePR Rep.ifBit L lineOnce
  rw [Calc_change_M,Calc_pick_M]
  simp only [Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,Calc_K_M,lit_zero,
    refl_word,add_word,mul_word]
  by_cases h : F row = Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

#print axioms arg_eval
#print axioms line_eval
end StockSponsor.PRA.Delayed.NumberLocal
