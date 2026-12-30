import StockSponsorPRADelayedFocus

/-!
**Search terms** · unfocus | original insertion index | signed append | rerooted child fields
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

open StockModelOrderedCat (size len_app)
open StockRawAppend (app app_zero app_cons appPR app_exact)
open StockWordFields (nth const_model field_model)
open StockModelCutInference (seqM)
open StockModelCutInferRow (input4)
open StockIndexedSourcePRInferLocal (seqPR localPR orRefuse)
open StockLegacyInitGate (equalEval)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockD4SourceRoofFactor (posList negList)
open StockModelCutFirstCall (src)
open Aperture.Code (left right)

theorem map_app (f : PR 2) (X Y w : M) :
    at2 (mapVec f) (app X Y) w = app (at2 (mapVec f) X w) (at2 (mapVec f) Y w) := by
  let y : PR 2 := one Aperture.Code.first (.proj 1)
  let a : PR 2 := one Aperture.Code.second (.proj 1)
  let l := two (mapVec f) (two appPR (.proj 0) y) a
  let r := two appPR (two (mapVec f) (.proj 0) a) (two (mapVec f) y a)
  have eq (x : M) : at2 l x (pairN Y w) = at2 (mapVec f) (app x Y) w ∧
      at2 r x (pairN Y w) = app (at2 (mapVec f) x w) (at2 (mapVec f) Y w) := by
    let v := push x (push (pairN Y w) Fin.elim0)
    have v0 : v 0 = x := rfl
    have v1 : v 1 = pairN Y w := rfl
    change eval l v = _ ∧ eval r v = _
    simp only [l,r,a,y,oneE,twoE,Equations.proj,v0,v1,fE,gE,fstPair,sndPair,app_exact,and_self]
  rw [← (eq X).1,← (eq X).2]
  apply list_induction_eq
  · rw [(eq _).1,(eq _).2,app_zero,StockModelPackedMap.nil,app_zero]
  · intro a x ih
    rw [(eq _).1,(eq _).2] at ih ⊢
    rw [app_cons,StockModelPackedMap.cons,StockModelPackedMap.cons,app_cons,ih]

def Exchange (s : Bool) (p L D : M) : Prop :=
  ∃ a X Y B, size X = nth p 1 ∧
    D = (if s then seqM B (app X (consN a Y)) else seqM (app X (consN a Y)) B) ∧
    nth L 0 = (if s then B else consN a (app X Y)) ∧
    nth L 1 = (if s then consN a (app X Y) else B)

set_option linter.unusedSimpArgs false in
theorem exchange_infer (p c L R : M) (s : Bool) (tag : Aperture.PRA.head p = lit (6 + s.toNat))
    (nz : p ≠ Z) (live : eval localPR (input4 p c L R) ≠ Z) :
    Exchange s p L (eval localPR (input4 p c L R)) := by
  let v := input4 p c L R
  have v2 : v 2 = L := rfl
  have tg : eval (StockIndexedSourcePRScope.srcTag (.proj 0)) v = lit (6 + s.toNat) :=
    StockD4InferStrict.tag4 p c L R _ tag nz
  have ar : eval (StockIndexedSourcePRScope.srcField (.proj 0) 0) v = nth p 1 := by
    have eq := StockD4SourceHeight.field_raw (.proj 0) 0 v (by rw [Equations.proj]; exact nz)
    rw [Equations.proj] at eq
    exact eq
  change eval localPR v ≠ Z at live
  change Exchange s p L (eval localPR v)
  unfold localPR at live ⊢
  cases s <;>
    simp (config := {decide := true}) only [StockIndexedSourcePRScope.testTag,equalEval,tg,const_model,
      StockStackGo.lit_eq,ite_true,ite_false,Bool.toNat] at live ⊢
  all_goals
    have q := (read_body _ _ _ live).2
    rw [q] at live ⊢
    obtain ⟨ne,q'⟩ := read_body _ _ _ live
    rw [q'] at live ⊢
    obtain ⟨ok,e⟩ := read_body _ _ _ live
    rw [e]
    simp only [seqPR,pushE,oneE,twoE,pairE,ar,read_head,read_tail,field_model,Equations.proj,
      v2,Equations.zero,predE] at ok ne ⊢
    obtain ⟨U,V,sz,old,new⟩ := ins_split _ _ _ ok
    have x := (cons_eta _ ne).symm
    rw [old] at x
    unfold ins at new
    rw [new]
  · exact ⟨_,U,V,_,sz,rfl,x,rfl⟩
  · exact ⟨_,U,V,_,sz,rfl,rfl,x⟩

#print axioms exchange_infer
#print axioms map_app
end StockSponsor.PRA.Delayed
