import StockSponsorPRADelayedNumberOrientationOps

/-! Same actual old Gauge folds, common model column and exact result. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberLocal
open Aperture.PRA
open Aperture.Bridge (PR)
open StockSponsor.Static (Rep foldStep)
open StockSponsor.Static.Numerals (Action Gauge aug transport)
open StockIndexedUnifiedPRRawRoles (lenPR)
open RichGentzen (E Line)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem fold_one (p : PR 1) (xs a : M) :
    at1 (foldStep p) (pairN xs a) = pairN (tail xs) (at1 p (pairN (Aperture.PRA.head xs) a)) := by
  unfold at1 foldStep
  have head0 : push (pairN xs a) Fin.elim0 (0 : Fin 1) = pairN xs a := rfl
  simp only [pairE,tailE,leftE,rightE,oneE,headE,Equations.proj,head0,fstPair,sndPair] <;> rfl

def score (p : PR 1) (k xs a : M) := run (foldStep p) k (pairN xs a)

theorem score_succ (p : PR 1) (k xs a : M) :
    let v := score p k xs a
    score p (S k) xs a = pairN (tail (F v)) (at1 p (pairN (Aperture.PRA.head (F v)) (G v))) := by
  intro v
  unfold score
  rw [runS]
  change at1 (foldStep p) v = _
  conv => lhs; arg 2; rw [← StockPairRaw.pair_eta v]
  exact fold_one ..

def agree (a b p C : M) : Prop :=
  F a = F b ∧ F a = F p ∧ lineCheckM (G p) C = O ∧ lineEndsM (G p) = pairN (G a) (G b)

theorem every (xs x y d C : M) (initial : lineCheckM d C = O)
    (ends : lineEndsM d = pairN x y) (k : M) :
    agree (score argPR k xs x) (score argPR k xs y) (score linePR k xs d) C := by
  refine Model.induction (fun k => agree (score argPR k xs x) (score argPR k xs y)
    (score linePR k xs d) C) ?_ ?_ ?_ k
  · unfold agree score lineCheckM lineEndsM pairN tri
    pra_matrix
  · simp only [agree,score,runZ,fstPair,sndPair,eq_self,true_and]
    exact ⟨initial,ends⟩
  · intro i h
    unfold agree at h
    obtain ⟨e,f,proof,output⟩ := h
    simp only [score_succ,agree,fstPair,sndPair,← e,← f,eq_self,true_and,arg_eval,line_eval]
    exact line_once _ _ _ _ _ proof output

private def argAction : Rep StockSponsor.Static.code
    (fun z : Action × E => aug z.1 z.2) :=
  A.first.first.ifBit (A.first.second.E_mul A.second) (A.first.second.E_add A.second)

private def lineAction : Rep StockSponsor.Static.code
    (fun z : Action × Line => transport z.1 z.2) :=
  L.first.first.ifBit (L.first.second.Line_refl.Line_mul L.second)
    (L.first.second.Line_refl.Line_add L.second)

private theorem gauge_arg_word {X : Type} {u : X → Nat} {p : X → Gauge} {x : X → E}
    (pR : Rep u p) (xR : Rep u x) (w : M) :
    let c := at1 pR.Gauge_column.out.pr w
    at1 (pR.Gauge_arg xR).out.pr w =
      G (score argPR (at1 lenPR c) c (at1 xR.out.pr w)) := by
  dsimp only
  change at1 (Rep.foldLeft aug argAction pR.Gauge_column xR).out.pr w = _
  exact Rep_foldLeft_M aug argAction pR.Gauge_column xR w

private theorem gauge_orient_word {X : Type} {u : X → Nat} {p : X → Gauge} {d : X → Line}
    (pR : Rep u p) (dR : Rep u d) (w : M) :
    let c := at1 pR.Gauge_column.out.pr w
    at1 (pR.Gauge_orient dR).out.pr w =
      G (score linePR (at1 lenPR c) c (at1 dR.out.pr w)) := by
  dsimp only
  change at1 (Rep.foldLeft transport lineAction pR.Gauge_column dR).out.pr w = _
  exact Rep_foldLeft_M transport lineAction pR.Gauge_column dR w

theorem orientation {X : Type} {u : X → Nat} {p : X → Gauge} {x y : X → E} {d : X → Line}
    (pR : Rep u p) (xR : Rep u x) (yR : Rep u y) (dR : Rep u d) (w C : M)
    (ok : lineCheckM (at1 dR.out.pr w) C = O)
    (ends : lineEndsM (at1 dR.out.pr w) = pairN (at1 xR.out.pr w) (at1 yR.out.pr w)) :
    lineCheckM (at1 (pR.Gauge_orient dR).out.pr w) C = O ∧
      lineEndsM (at1 (pR.Gauge_orient dR).out.pr w) =
        pairN (at1 (pR.Gauge_arg xR).out.pr w) (at1 (pR.Gauge_arg yR).out.pr w) := by
  rw [gauge_orient_word pR dR w,gauge_arg_word pR xR w,gauge_arg_word pR yR w]
  let c := at1 pR.Gauge_column.out.pr w
  exact (every c _ _ _ C ok ends (at1 lenPR c)).2.2

#print axioms every
#print axioms orientation
end StockSponsor.PRA.Delayed.NumberLocal
