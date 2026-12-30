import StockD4InferChildEquation

/-! Paired actual old compiler and context-indexed inference child selection.
Same-lexical cases never rebuild a context or nominal list from erasure. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4SourceAsked
open Bridge Code StockSponsor.PRA
open StockModelSourceGrammar (Parsed cannot_zero)
open StockModelCompilerMenu (tag_parsed)
open StockModelCompilerAtlas (askAt)
open StockModelCompilerArm (same unarySlot leftSlot rightSlot)
open StockD4SourceHeight (chosen left right tag_head)
open StockIndexedSourcePRRoute (childPtr stateChildPR nextCtx)
open StockIndexedSourcePRBounds (srcTag)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem same_ctx (p c : M) (j : Nat) (t : head p = lit j) (live : p ≠ Z)
    (old : j ≠ 20 ∧ j ≠ 22) :
    at2 nextCtx p c = c := by
  let v := push p (push c Fin.elim0)
  have v0 : v 0 = p := rfl
  have v1 : v 1 = c := rfl
  have tag : eval (srcTag (.proj 0)) v = lit j := by rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,tag_head p live,t]
  have h : j ∉ [20,22] := by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using old
  change eval nextCtx v = _
  unfold nextCtx
  rw [StockModelCutRoutes.group _ _ _ _ _ tag,ite_eq_right h,Equations.proj,v1]
 
theorem sameState (p c : M) (j : Nat) (t : head p = lit j) (live : p ≠ Z)
    (old : j ≠ 20 ∧ j ≠ 22) (b : Bool) (k : Nat) (sel : chosen j b = some k)
    (owned : Parsed .proof (nth p k)) :
    at2 stateChildPR (pairN c p) (if b then O else Z) = S (pairN c (nth p k)) := by
  have ptr := StockD4SourceHeight.pointer p j t live b
  rw [sel] at ptr
  change at2 childPtr p (if b then O else Z) = nth p k at ptr
  rw [StockD4SourceHeight.state_model,ptr,same_ctx p c j t live old]
  rw [condNZ (fun e => cannot_zero (e ▸ owned))]
 
theorem unary_layout (j : Nat) (h : StockModelCompilerOne.unaryTag j) :
    left j = some (unarySlot j) ∧ right j = none := by
  unfold StockModelCompilerOne.unaryTag at h
  have ts : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨
    j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by omega
  rcases ts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem binary_layout (j : Nat) (h : StockModelCompilerTwo.binaryTag j) :
    left j = some (leftSlot j) ∧ right j = some (rightSlot j) := by
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem deck (p c b a x : M) (parse : Parsed .proof p)
    (old : head p ≠ lit 20 ∧ head p ≠ lit 22)
    (bit : a = Z ∨ a = O)
    (ask : at2 askAt (pairN p (pairN c b)) a = S x) :
    ∃ j k : Nat, j < 29 ∧ head p = lit j ∧
      (chosen j (if a = Z then false else true) = some k) ∧
      x = pairN (nth p k) (pairN c b) ∧
      Parsed .proof (nth p k) ∧ at2 stateChildPR (pairN c p) a = S (pairN c (nth p k)) := by
  let w := pairN p (pairN c b)
  have live : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨j,v,tag,picked,rule⟩ := tag_parsed p parse
  obtain ⟨j',mem,eq⟩ := StockModelSourceGrammar.pick_list _ _ _ picked
  have agree : j = j' := StockStackGo.lit_eq.mp (tag.symm.trans eq)
  have bound : j < 29 := by
    rw [agree]
    exact (of_decide_eq_true ((List.all_eq_true).mp StockD4SourceHeight.catalogue (j',v) mem)).1
  have tg : at1 StockSponsor.Static.Rules.opcode w = lit j :=
    (StockModelCompilerZero.opcode p c b).trans tag
  have h20 : j ≠ 20 := fun e => old.1 (e ▸ tag)
  have h22 : j ≠ 22 := fun e => old.2 (e ▸ tag)
  rcases rule with terminal|⟨unary,kp⟩|⟨binary,kL,kR⟩
  · have absent := StockModelCompilerAtlas.arityZero w j terminal tg
    rcases bit with e|e
    · rw [e,absent.1] at ask
      exact False.elim (StockModelCompilerMenu.no_hit _ ask)
    · rw [e,absent.2] at ask
      exact False.elim (StockModelCompilerMenu.no_hit _ ask)
  · let k := unarySlot j
    have childOK : Parsed .proof (nth p k) :=
      StockModelCompilerMenu.field_owned p parse k (StockModelCompilerMenu.positiveUnary j) v picked kp
    obtain ⟨br,z,found,l,r⟩ := StockModelCompilerArm.unary_same j unary h20 h22
    have one := StockModelCompilerAtlas.arityOne w j br tg found (same k) z l r
    rcases bit with e|e
    · rw [e,one.1,StockModelCompilerArm.same_value] at ask
      have where' := (Equations.inj _ _ ask).symm
      have slot : chosen j false = some k := (unary_layout j unary).1
      refine ⟨j,k,bound,tag,?_,where',childOK,?_⟩
      · rw [e,ite_eq_left rfl]
        exact slot
      · rw [e]
        exact sameState p c j tag live ⟨h20,h22⟩ false k slot childOK
    · rw [e,one.2] at ask
      exact False.elim (StockModelCompilerMenu.no_hit _ ask)
  · obtain ⟨br,z,found,l,r⟩ := StockModelCompilerArm.binary_same j binary
    have two := StockModelCompilerAtlas.arityTwo w j br tg found (same (leftSlot j))
      (same (rightSlot j)) z l r
    rcases bit with e|e
    · let k := leftSlot j
      rw [e,two.1,StockModelCompilerArm.same_value] at ask
      have where' := (Equations.inj _ _ ask).symm
      have childOK := StockModelCompilerMenu.field_owned p parse k (StockModelCompilerMenu.positiveLeft j) v picked kL
      have slot : chosen j false = some k := (binary_layout j binary).1
      refine ⟨j,k,bound,tag,?_,where',childOK,?_⟩
      · rw [e,ite_eq_left rfl]; exact slot
      · rw [e]
        exact sameState p c j tag live ⟨h20,h22⟩ false k slot childOK
    · let k := rightSlot j
      rw [e,two.2,StockModelCompilerArm.same_value] at ask
      have where' := (Equations.inj _ _ ask).symm
      have childOK := StockModelCompilerMenu.field_owned p parse k (StockModelCompilerMenu.positiveRight j) v picked kR
      have slot : chosen j true = some k := (binary_layout j binary).2
      refine ⟨j,k,bound,tag,?_,where',childOK,?_⟩
      · rw [e,ite_eq_right oneNeZero]; exact slot
      · rw [e]
        exact sameState p c j tag live ⟨h20,h22⟩ true k slot childOK

#print axioms deck
end Aperture.PRA.StockD4SourceAsked
