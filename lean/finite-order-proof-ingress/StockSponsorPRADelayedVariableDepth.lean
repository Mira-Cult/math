import StockSponsorPRADelayedVariableKey

/-!
**Search terms** · termHasPR | variable depth | visible guard key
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

namespace Key
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockModelSourceGrammar (Parsed syntax_case syntax_nonzero)
open StockIndexedSourcePRScope (natPR natStep levelPR termPR testTag)
open StockIndexedSourcePRTermCheck (termHasPR allowed)
open StockLegacyInitGate (equalEval)
open Numeric (source_tag source_field level level_eval level_eq)
open StockWordFields (const_model)
open Roster (Visible)

theorem parsed_num (w : M) (ok : Parsed .term w) (t : fieldM w 0 = lit 0) :
    Parsed .numeral (fieldM w 1) := by
  obtain ⟨j,l,xs,mem,_,rfl,slots⟩ := syntax_case .term (by decide) w ok
  rw [fieldM_cons_zero] at t
  rw [fieldM_cons_succ,Template.field_nth]
  simp only [StockSponsorSourceWordCheck.clauses,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact slots.1
  · exact False.elim (lit_ne (by decide) t)

theorem depth_var (a : M) (t : fieldM a 0 = lit 0) :
    at1 natPR a = S (fieldM a 1) := by
  rw [natPR,appendPR_eq]
  unfold at2 natStep testTag
  rw [equalEval,source_tag,const_model,incE,source_field,Equations.proj]
  exact ite_eq_left t

noncomputable def need (w : M) :=
  if fieldM w 0 = lit 0 then at1 natPR (fieldM w 1) else S (fieldM w 2)

theorem limits (w s c : M) (typed : at3 termHasPR w s c = O) :
    s <ₚ at1 lenPR c ∧ need w ≤ₚ valAtM s c := by
  let v := push w (push s (push c Fin.elim0))
  have v0 : v 0 = w := rfl
  have v1 : v 1 = s := rfl
  have v2 : v 2 = c := rfl
  have eq := Numeric.has_level w s c typed
  have val : eval (termPR (.proj 0) (inc (inc (.proj 1)))) v = need w := by
    unfold termPR testTag
    simp only [equalEval,level_eval,incE,source_tag,source_field,oneE,Equations.proj,
      v0,v1,eq,Equations.zero,const_model,ite_true,Equations.nz]
    rw [ite_eq_right (fun h => Equations.nz _ (Equations.inj _ _ h))]
    rfl
  change eval termHasPR v = O at typed
  unfold termHasPR allowed at typed
  rw [equalEval,level_eval,Equations.proj,Equations.proj,v0,v1,eq,ite_eq_left rfl,
    chooseE,subE,val,StockRawAppend.value_model,chooseE,subE,incE,oneE,incE,
    Equations.proj,Equations.proj,v1,v2,Equations.zero] at typed
  change Aperture.PRA.cond (need w ⊖ₚ valAtM s c)
    (Aperture.PRA.cond (S s ⊖ₚ at1 lenPR c) O Z) Z = O at typed
  by_cases h : need w ⊖ₚ valAtM s c = Z
  · rw [h,condZ] at typed
    by_cases q : S s ⊖ₚ at1 lenPR c = Z
    · exact ⟨q,h⟩
    rw [condNZ q] at typed
    exact False.elim (Equations.nz _ typed.symm)
  rw [condNZ h] at typed
  exact False.elim (Equations.nz _ typed.symm)

theorem classify (w s c b : M) (ok : Parsed .term w) (typed : at3 termHasPR w s c = O) :
    (key w = Z ∧ s = Z ∧ fieldM w 0 = lit 0 ∧ Parsed .numeral (fieldM w 1) ∧
      fieldM (fieldM w 1) 0 ≠ lit 0) ∨
    ∃ i, key w = S (pairN s i) ∧ Visible c s i ∧ Numeric.term w b = Numeric.readName b s i := by
  obtain ⟨sort,depth⟩ := limits _ _ _ typed
  have e := (Numeric.has_level _ _ _ typed).symm
  rw [level_eq] at e
  rcases Numeric.term_tag w ok with t|t
  · have num := parsed_num _ ok t
    have nz : fieldM w 1 ≠ Z := fun h => syntax_nonzero .numeral (by decide) (h ▸ num)
    rw [ite_eq_left t] at e
    subst s
    rw [key_num _ t nz]
    by_cases var : fieldM (fieldM w 1) 0 = lit 0
    · rw [need,ite_eq_left t,depth_var _ var] at depth
      right
      refine ⟨_,ite_eq_left var,⟨sort,depth⟩,?_⟩
      rw [Numeric.term_numeric _ _ t,Numeric.num_step _ _ nz,ite_eq_left var]
    exact .inl ⟨ite_eq_right var,rfl,t,num,var⟩
  · have ne : fieldM w 0 ≠ lit 0 := by rw [t]; exact lit_ne (by decide)
    rw [ite_eq_right ne] at e
    subst s
    rw [need,ite_eq_right ne] at depth
    exact .inr ⟨_,key_set _ t,⟨sort,depth⟩,Numeric.term_set_eval _ _ t⟩

#print axioms classify
#print axioms limits
end Key
end StockSponsor.PRA.Delayed
