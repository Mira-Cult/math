import StockSponsorPRADelayedThin

/-!
**Search terms** · unfocus | insertion inversion | split prefix | nonstandard position | ordered suffix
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

open StockIndexedSourcePRInsert (insertPR step)
open StockIndexedUnifiedPRTableAt (tableAt)
open StockModelOrderedCat (size size_cons size_zero scanAt scan_at_succ rev_seed rev_cons)
open StockModelStaticList2 (rev_nil scan_step)
open StockSponsor.Graph.Numeric (rev)
open StockRawAppend (app)

def ins (X j a : M) := at2 insertPR (pairN X j) a

theorem ins_eval (X j a : M) :
    ins X j a =
      let q := valAtM (pairN X j ⊖ₚ S (pairN (tail X) (Aperture.PRA.P j)))
        (at2 (tableAt step) (pairN X j) a)
      Aperture.PRA.cond j (S (consN a X))
        (Aperture.PRA.cond X Z (Aperture.PRA.cond q Z
          (S (consN (Aperture.PRA.head X) (Aperture.PRA.P q))))) := by
  unfold ins insertPR
  rw [appendAt_eq]
  let v := push (pairN X j) (push (at2 (tableAt step) (pairN X j) a) (push a Fin.elim0))
  have h0 : v 0 = pairN X j := rfl
  have h1 : v 1 = at2 (tableAt step) (pairN X j) a := rfl
  have h2 : v 2 = a := rfl
  change eval step v = _
  simp only [step,chooseE,incE,pushE,pairE,oneE,predE,fE,gE,priorE,Equations.proj,
    Equations.zero,h0,h1,h2,fstPair,sndPair]
  rfl

theorem ins_step (X j a : M) (ok : ins X (S j) a ≠ Z) :
    X ≠ Z ∧ ins (tail X) j a ≠ Z ∧
      ins X (S j) a = S (consN (Aperture.PRA.head X) (Aperture.PRA.P (ins (tail X) j a))) := by
  have e := ins_eval X (S j) a
  dsimp only at e
  rw [condS,predS] at e
  have live : X ≠ Z := by
    intro z; rw [e,z,condZ] at ok; exact ok rfl
  have lt : S (tail X) ≤ₚ X := leTrans (leSucc (leParts' _ _)) (StockPairRaw.head_tail_fit X live)
  have h : tail X ⊕ₚ j <ₚ X ⊕ₚ S j := by
    rw [addS]
    exact leSucc (leAddRight (leTrans (leStep _) lt) j)
  have gap := triGap_M h
  rw [O,addS,addZ] at gap
  have low : pairN (tail X) j <ₚ pairN X (S j) :=
    leTrans (leSucc (leAddLeft _ (leParts' _ _))) (leTrans gap (leParts _ _))
  rw [condNZ live,priorM_tableAtM step a low] at e
  have nz : ins (tail X) j a ≠ Z := by
    intro z
    unfold ins insertPR at z
    rw [e,z,condZ] at ok; exact ok rfl
  exact ⟨live,nz,e.trans (condNZ nz _ _)⟩

theorem ins_split (X j a : M) (ok : ins X j a ≠ Z) :
    ∃ U V, size U = j ∧ X = app U V ∧
      Aperture.PRA.P (ins X j a) = app U (consN a V) := by
  let out := Aperture.PRA.P (ins X j a)
  have all : ∀ i : M, i ≤ₚ j →
      let s := scanAt X Z i
      let t := ins (Aperture.PRA.F s) (j ⊖ₚ i) a
      t ≠ Z ∧ size (at2 rev (G s) Z) = i ∧
      X = at2 rev (G s) (Aperture.PRA.F s) ∧ out = at2 rev (G s) (Aperture.PRA.P t) := by
    refine Model.induction _ ?_ ?_ ?_
    · dsimp only; unfold LEq size scanAt run ins; pra_matrix
    · intro _
      dsimp only
      rw [scanAt,runZ,fstPair,sndPair,subZ,rev_nil,rev_nil,rev_nil,size_zero]
      exact ⟨ok,rfl,rfl,rfl⟩
    · intro i ih h
      obtain ⟨nz,len,old,new⟩ := ih (leTrans (leStep _) h)
      rw [sub_pred_of_lt h] at nz new
      obtain ⟨live,shorter,eq⟩ := ins_step _ _ _ nz
      let s := scanAt X Z i
      have next : scanAt X Z (S i) = pairN (tail (Aperture.PRA.F s))
          (consN (Aperture.PRA.head (Aperture.PRA.F s)) (G s)) := by
        rw [scan_at_succ,← StockPairRaw.pair_eta (scanAt X Z i)]
        conv => lhs; arg 2; arg 1; rw [← cons_eta _ live]
        exact scan_step _ _ _
      dsimp only
      rw [next,fstPair,sndPair,rev_cons,rev_cons,rev_cons,cons_eta _ live]
      refine ⟨shorter,?_,old,?_⟩
      · rw [rev_seed,StockModelOrderedCat.len_app,size_cons,size_zero,addS,addZ,len]
      · rw [eq,predS] at new
        exact new
  obtain ⟨nz,len,old,new⟩ := all j (leR _)
  rw [subSelf,ins_eval] at new
  dsimp only at new
  rw [condZ,predS,rev_seed] at new
  rw [rev_seed] at old
  exact ⟨_,_,len,old,new⟩

#print axioms ins_split
end StockSponsor.PRA.Delayed
