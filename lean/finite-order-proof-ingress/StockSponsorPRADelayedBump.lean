import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedKeyRoster

/-!
**Search terms** · context pushPR | exact sorted depth | inherited guard key
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Roster
open Static (Rep)

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelOrderedCat (size len_map)
open StockRawAppend (app app_cons app_zero)
open Numeric (mergeList merge_eval)
open Static (binary)
variable {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx}

open StockIndexedSourcePRContext (pushStep)
open StockIndexedUnifiedPRTable (tablePR)

def bumped (c s : M) := at1 StockIndexedSourcePRContext.pushPR (pairN c s)

theorem bump_eval {s : X → Z3Source.SortTy} (z : Rep u c) (t : Rep u s) (w : M) :
    at1 (z.Ctx_push t).out.pr w = bumped (at1 z.out.pr w) (at1 t.out.pr w) := by
  unfold Rep.Ctx_push
  rw [Calc_map_M,Calc_zip_M]; rfl

theorem bump_empty (s : M) : bumped Z s = Z := by
  rw [bumped,StockIndexedSourcePRContext.pushPR,appendPR_eq]
  unfold at2 pushStep
  rw [chooseE,oneE,Equations.proj,fE]
  change cond (F (pairN Z s)) _ _ = _
  rw [fstPair,condZ,Equations.zero]

theorem bump_cons (a c s : M) :
    bumped (consN a c) s =
      cond s (consN (S a) c) (consN a (bumped c (Aperture.PRA.P s))) := by
  rw [bumped,StockIndexedSourcePRContext.pushPR,appendPR_eq]
  let k := pairN (consN a c) s
  let v := push k (push (at1 (tablePR pushStep) k) Fin.elim0)
  have e : v 0 = pairN (consN a c) s := rfl
  have d : v 1 = at1 (tablePR pushStep) k := rfl
  change eval pushStep v = _
  unfold pushStep
  have ha : F (Aperture.PRA.P (consN a c)) = a := headCons _ _
  have hb : G (Aperture.PRA.P (consN a c)) = c := tailCons _ _
  have nz : consN a c ≠ Z := Equations.nz _
  simp only [chooseE,oneE,Equations.proj,e,d,fE,gE,fstPair,sndPair,condNZ nz,
    incE,pushE,predE,ha,hb,priorE,pairE]
  by_cases z : s = Z
  · rw [z,condZ,condZ]
  rw [condNZ z,condNZ z]
  have le : Aperture.PRA.P s ≤ₚ s := leTrans (leStep _) (by rw [pos z]; exact leR _)
  have lt := Numeric.pair_drop (consGrows a c) le
  exact congrArg (consN a) (priorM_tableM pushStep lt)

theorem bump_zero (a c : M) : bumped (consN a c) Z = consN (S a) c := by
  rw [bump_cons,condZ]

theorem bump_next (a c s : M) : bumped (consN a c) (S s) = consN a (bumped c s) := by
  rw [bump_cons,condS,predS]

theorem bump_size (c s : M) : size (bumped c s) = size c := by
  let p := fun w : M => size (bumped (F w) (G w)) = size (F w)
  have all : ∀ w, p w := by
    apply strongQF
    · unfold p size bumped F G pairN tri; pra_matrix
    intro w ih
    obtain ⟨c,s,rfl⟩ : ∃ c s, w = pairN c s := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold p at *
    rw [fstPair,sndPair]
    by_cases z : c = Z
    · rw [z,bump_empty]
    obtain ⟨a,t,rfl⟩ : ∃ a t, c = consN a t := ⟨_,_,(cons_eta c z).symm⟩
    by_cases sz : s = Z
    · rw [sz,bump_zero,StockModelOrderedCat.size_cons,StockModelOrderedCat.size_cons]
    obtain ⟨j,rfl⟩ : ∃ j, s = S j := ⟨_,(pos sz).symm⟩
    have sub := ih _ (Numeric.pair_drop (consGrows _ _) (leStep j))
    rw [fstPair,sndPair] at sub
    rw [bump_next,StockModelOrderedCat.size_cons,StockModelOrderedCat.size_cons,sub]
  have h := all (pairN c s)
  unfold p at h
  rwa [fstPair,sndPair] at h

#print axioms bump_size
end Roster
end StockSponsor.PRA.Delayed
