import StockSponsorSourceWordCheck

/-! Reflection of the bounded six-lane validator against a structural
code grammar. The earlier-array lookup is used only for proper subcodes. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceWordGrammar
open StockSponsorSourceWordCheck
open Aperture.Bridge (PR test)
open Aperture.Code (unary one)
open Aperture.Batch (encode decode decoded encoded)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node decodeNode)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaintThin (constantExact)
open StockIndexedUnifiedPRArithmetic (fieldRun inspectWord inspectVec)
open StockIndexedUnifiedPRTable (OnTable courseCorrect vecSurj inVecStrict leEncodeLeft leEncodeRight priorEval)
open StockIndexedSourcePRBounds (packVec)

abbrev Pred := Kind → Nat → Prop

def SlotFits (P : Pred) : Slot → Nat → Prop
  | .scalar,_ => True
  | .paCode,w => w < 6
  | .child k,w => P k w

inductive Fits (P : Pred) : List Slot → List Nat → Prop
  | nil : Fits P [] []
  | cons {k a Ks As} : SlotFits P k a → Fits P Ks As → Fits P (k::Ks) (a::As)

theorem Fits.length {P : Pred} {Ks : List Slot} {As : List Nat} (h : Fits P Ks As) :
    As.length = Ks.length := by
  induction h <;> simp [*]

theorem fits_cons {P : Pred} {k : Slot} {w : Nat} {Ks : List Slot} {As : List Nat} :
    Fits P (k::Ks) (w::As) ↔ SlotFits P k w ∧ Fits P Ks As := by
  constructor
  · intro h
    cases h with | cons p q => exact ⟨p,q⟩
  · exact fun ⟨p,q⟩ => .cons p q

def Own (P : Pred) (w p : Nat) : Prop := ∀ k, inspectWord p k.index = 1 ↔ P k w

def Ast : Kind → Prop
  | .forms | .sequent => False
  | _ => True

structure Grammar (P : Pred) : Prop where
  zero : ∀ k, Ast k → ¬ P k 0
  node : ∀ k tag xs, Ast k →
    (P k (node tag xs) ↔ ∃ ss, pick tag (clauses k) = some ss ∧ Fits P ss xs)
  formZero : P .forms 0
  formCons : ∀ a b, P .forms (encode a b+1) ↔ P .formula a ∧ P .forms b
  seq : ∀ xs, P .sequent (vec xs) ↔ Fits P [.child .forms,.child .forms] xs

theorem old_slot {P : Pred} {w t x : Nat} (old : OnTable (Own P) w t) (h : x < w) (k : Kind) :
    earlierSlot k w x t = 1 ↔ P k x := old x h k

theorem slots_correct {P : Pred} {w t : Nat} (old : OnTable (Own P) w t)
    (xs : List Nat) (lower : ∀ a ∈ xs, a < w) (i : Nat) (ss : List Slot)
    (length : i+ss.length = xs.length) :
    allSlots w t (vec xs) i ss = true ↔ Fits P ss (xs.drop i) := by
  induction ss generalizing i with
  | nil =>
    have e : xs.drop i = [] := List.drop_eq_nil_of_le (by simp only [List.length_nil,Nat.add_zero] at length; omega)
    rw [e]
    exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons k ss ih =>
    have h : i < xs.length := by rw [← length,List.length_cons]; omega
    have nxt : i+1+ss.length = xs.length := by rw [← length,List.length_cons]; omega
    have read : inspectWord (vec xs) i = xs[i] := by
      rw [inspectVec,List.getElem?_eq_getElem h]
      rfl
    have sm := lower xs[i] (List.getElem_mem h)
    rw [List.drop_eq_getElem_cons h,fits_cons]
    cases k with
    | scalar => simp only [allSlots,ih (i+1) nxt,SlotFits,true_and]
    | paCode => simp only [allSlots,read,Bool.and_eq_true,decide_eq_true_eq,SlotFits,ih (i+1) nxt]
    | child c =>
      simp only [allSlots,read,Bool.and_eq_true,beq_iff_eq,old_slot old sm c,SlotFits,ih (i+1) nxt]

theorem gates_correct {P : Pred} {w t : Nat} (old : OnTable (Own P) w t)
    {n : Nat} (here tab payload : PR n) (g : Fin n → Nat)
    (hw : here.eval g = w) (ht : tab.eval g = t) (xs : List Nat) (hz : payload.eval g = vec xs)
    (lower : ∀ a ∈ xs, a < w) (ss : List Slot) :
    (gates here tab payload ss).eval g = 1 ↔ Fits P ss xs := by
  rw [gates_run here tab payload g xs hz ss,hw,ht]
  by_cases h : xs.length = ss.length
  · have e := slots_correct old xs lower 0 ss (by simpa using h.symm)
    rw [List.drop_zero] at e
    simp [h,e]
  · have nope : ¬ Fits P ss xs := fun hf => h hf.length
    simp [h,nope]

theorem dispatch_correct {P : Pred} {w t : Nat} (old : OnTable (Own P) w t)
    {n : Nat} (here tab tag payload : PR n) (g : Fin n → Nat)
    (hw : here.eval g = w) (ht : tab.eval g = t) (xs : List Nat) (hz : payload.eval g = vec xs)
    (lower : ∀ a ∈ xs, a < w) (cs : List Rule) :
    (dispatch here tab tag payload cs).eval g = 1 ↔
      ∃ ss, pick (tag.eval g) cs = some ss ∧ Fits P ss xs := by
  rw [dispatch_run here tab tag payload g xs hz cs,hw,ht]
  cases h : pick (tag.eval g) cs with
  | none => simp
  | some ss =>
    have gate := gates_correct old here tab payload g hw ht xs hz lower ss
    rw [gates_run here tab payload g xs hz ss,hw,ht] at gate
    rw [gate]
    simp

def env (w t : Nat) : Fin 2 → Nat :=
  Aperture.Bridge.cons w (Aperture.Bridge.cons t Fin.elim0)

@[simp] theorem env0 (w t : Nat) : env w t 0 = w := rfl
@[simp] theorem env1 (w t : Nat) : env w t 1 = t := rfl

def astCheck {n : Nat} (w t : PR n) (k : Kind) : PR n :=
  let p := one Aperture.Code.pred w
  Aperture.Code.chooseZero w .zero
    (dispatch w t (one Aperture.Code.first p) (one Aperture.Code.second p) (clauses k))

theorem ast_shape (w t : PR 2) (k : Kind) (h : Ast k) : checkAt w t k = astCheck w t k := by
  cases k <;> first | rfl | exact False.elim h

theorem ast_case {P : Pred} (S : Grammar P) (t : Nat) (k : Kind) (hk : Ast k)
    (w : Nat) (old : OnTable (Own P) w t) :
    (checkAt (.proj 0) (.proj 1) k : PR 2).eval (env w t) = 1 ↔ P k w := by
  rw [ast_shape _ _ _ hk]
  cases w with
  | zero => simpa [astCheck,Aperture.Code.runChoose,Aperture.Bridge.PR.eval] using S.zero k hk
  | succ w =>
    let tag := (decode w).1
    obtain ⟨xs,packEq⟩ := vecSurj (decode w).2
    have e : w+1 = node tag xs := by
      unfold node
      rw [packVec,packEq]
      exact congrArg (·+1) (encoded w).symm
    have sm (a : Nat) (m : a ∈ xs) : a < w+1 := by
      rw [e]
      exact Aperture.Tier.RigidLazyCompiler.SourceCodes.nodeArgSmaller m
    let s : PR 2 := one Aperture.Code.pred (.proj 0)
    let j : PR 2 := one Aperture.Code.first s
    let p : PR 2 := one Aperture.Code.second s
    have pay : p.eval (env (w+1) t) = vec xs := by
      simp only [p,s,env0,Aperture.Code.runOne,Aperture.Code.runSecond,Aperture.Code.runPred,
        Aperture.Bridge.PR.eval,Nat.add_sub_cancel]
      exact packEq.symm
    have tok : j.eval (env (w+1) t) = tag := by
      simp only [j,s,env0,Aperture.Code.runOne,Aperture.Code.runFirst,Aperture.Code.runPred,
        Aperture.Bridge.PR.eval,Nat.add_sub_cancel,tag]
    change (Aperture.Code.chooseZero (.proj 0) .zero
      (dispatch (.proj 0) (.proj 1) j p (clauses k))).eval (env (w+1) t) = 1 ↔ P k (w+1)
    rw [Aperture.Code.runChoose]
    change (if w+1=0 then 0 else _) = 1 ↔ _
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    rw [dispatch_correct old (.proj 0) (.proj 1) j p (env (w+1) t) rfl rfl xs pay sm,tok]
    have back := S.node k tag xs hk
    rw [← e] at back
    exact back.symm

theorem seq_case {P : Pred} (S : Grammar P) (w t : Nat) (old : OnTable (Own P) w t) :
    (checkAt (.proj 0) (.proj 1) .sequent : PR 2).eval (env w t) = 1 ↔ P .sequent w := by
  obtain ⟨xs,h⟩ := vecSurj w
  have smaller (a : Nat) (m : a ∈ xs) : a < w := h ▸ inVecStrict a xs m
  change (gates (.proj 0) (.proj 1) (.proj 0) [.child .forms,.child .forms]).eval (env w t) = 1 ↔ _
  have hz : (PR.proj 0).eval (env w t) = vec xs := h.symm
  rw [gates_correct old (.proj 0) (.proj 1) (.proj 0) (env w t) rfl rfl xs hz smaller,← h]
  exact (S.seq xs).symm

theorem forms_case {P : Pred} (S : Grammar P) (w t : Nat) (old : OnTable (Own P) w t) :
    (checkAt (.proj 0) (.proj 1) .forms : PR 2).eval (env w t) = 1 ↔ P .forms w := by
  cases w with
  | zero =>
    simp only [checkAt,Aperture.Code.runChoose,Aperture.Bridge.PR.eval,env0,constantExact,ite_true,
      true_iff]
    exact S.formZero
  | succ w =>
    let a := (decode w).1
    let b := (decode w).2
    have codeEq : encode a b+1 = w+1 := congrArg (·+1) (encoded w)
    have al : a < w+1 := by rw [← codeEq]; exact Nat.lt_succ_of_le (leEncodeLeft a b)
    have bl : b < w+1 := by rw [← codeEq]; exact Nat.lt_succ_of_le (leEncodeRight a b)
    simp only [checkAt,Aperture.Code.runChoose,Aperture.Code.runEq,constantExact,readChild,fieldRun,
      priorEval,Aperture.Code.runOne,Aperture.Code.runFirst,Aperture.Code.runSecond,Aperture.Code.runPred,
      Aperture.Bridge.PR.eval,env0,env1,Nat.add_sub_cancel,ite_eq_right (Nat.succ_ne_zero _)]
    change (if earlierSlot .formula (w+1) a t = 1 then
      (if earlierSlot .forms (w+1) b t = 1 then 1 else 0) else 0) = 1 ↔ P .forms (w+1)
    rw [show P .forms (w+1) ↔ P .formula a ∧ P .forms b from codeEq ▸ S.formCons a b]
    by_cases A : earlierSlot .formula (w+1) a t = 1 <;>
      by_cases B : earlierSlot .forms (w+1) b t = 1 <;>
      simp [A,B,← old_slot old al .formula,← old_slot old bl .forms]

theorem local_correct {P : Pred} (S : Grammar P) (w t : Nat) (old : OnTable (Own P) w t) :
    Own P w (test step w t) := by
  intro k
  rw [step_item]
  cases k
  case forms => exact forms_case S w t old
  case sequent => exact seq_case S w t old
  case numeral => exact ast_case S t .numeral trivial w old
  case term => exact ast_case S t .term trivial w old
  case formula => exact ast_case S t .formula trivial w old
  case proof => exact ast_case S t .proof trivial w old

theorem reflected {P : Pred} (S : Grammar P) (k : Kind) (w : Nat) :
    unary (parsePR k) w = 1 ↔ P k w := by
  rw [parse_run]
  exact (courseCorrect step (Own P) (local_correct S) w) k

#print axioms reflected
end StockSponsorSourceWordGrammar
