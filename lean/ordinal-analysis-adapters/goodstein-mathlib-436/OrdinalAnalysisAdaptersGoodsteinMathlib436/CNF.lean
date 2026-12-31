import OrdinalAnalysisAdaptersGoodsteinMathlib436.Readout

/-! The block readout is an actual well-formed expression of the
published PA repeated-summand CNF, with the very same comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open _root_.Ordinal
open scoped _root_.Ordinal
open BlockTerm

theorem prependCNF (e r : RawE0) (d : Nat) (he : e.isCNF=true) (hr : r.isCNF=true)
    (hsmall : r.value<ω^e.value) : (prepend e d r).isCNF=true := by
  induction d with
  | zero => exact hr
  | succ d ih =>
    cases d with
    | zero =>
      change (RawE0.cons e r).isCNF=true
      cases r with
      | zero => exact he
      | cons f s =>
        have hf := (E0.isCNF_tail hr).1
        have lt : f.value<e.value :=
          (opow_lt_opow_iff_right one_lt_omega0).mp ((RawE0.head_lower f s).trans_lt hsmall)
        have h : e.ltb f=false := by
          cases z : e.ltb f
          · rfl
          · exact False.elim (not_lt_of_gt lt ((RawE0.compare_cnf e f he hf).mp z))
        simp only [RawE0.isCNF,h,Bool.not_false,Bool.true_and,he,hr]
    | succ d =>
      change (RawE0.cons e (RawE0.cons e (prepend e d r))).isCNF=true
      have ih' : (RawE0.cons e (prepend e d r)).isCNF=true := ih
      simp only [RawE0.isCNF,RawE0.ltb_irrefl,Bool.not_false,Bool.true_and,he,ih']

theorem validRaw (b : Nat) (t : BlockTerm) (h : Valid b t) : t.raw.isCNF=true := by
  induction t with
  | zero => rfl
  | block e d r ie ir =>
    exact prependCNF e.raw r.raw d (ie h.1) (ir h.2.2.2.1) h.2.2.2.2

theorem readoutCNF (b n : Nat) (hb : 1<b) : (readout b n).raw.isCNF=true :=
  validRaw b _ (readoutCorrect b hb n).1

#print axioms readoutCNF
end OrdinalProperties.Goodstein
