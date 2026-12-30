import NativeValueRoot
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem evalField (w : X) (i : Nat) : at1 (LX.field i).compile w = slot (lit i) w :=
  fieldModel w i

theorem evalLeft (w : X) (a : LX) : at1 (LX.left a).compile w = l (at1 a.compile w) := by
  change Aperture.PRA.eval (LPR a.compile) _ = _
  exact lModel _ _

theorem evalRawRight (w : X) (a : LX) :
    at1 (LX.rawRight a).compile w = r (at1 a.compile w) := by
  change Aperture.PRA.eval (RPR a.compile) _ = _
  exact rModel _ _

theorem evalRight (w : X) (a : LX) : at1 (LX.right a).compile w = l (r (at1 a.compile w)) := by
  change Aperture.PRA.eval (LPR (RPR a.compile)) _ = _
  rw [lModel,rModel]
  rfl

theorem evalTag (w : X) (a : LX) : at1 (LX.tag a).compile w = tagN (at1 a.compile w) := by
  change at1 (tagPR a.compile) w = tagN (at1 a.compile w)
  rw [tagN_eq]
  unfold at1 tagPR
  simp only [oneE,chooseE]
  rfl

theorem evalHalf (w : X) (a : LX) : at1 (LX.half a).compile w = half (at1 a.compile w) := by
  change Aperture.PRA.eval (one halfPR a.compile) _ = _
  rw [oneE]
  rfl

theorem evalPlus (w : X) (a b : LX) : at1 (LX.plus a b).compile w = at1 a.compile w ⊕ₚ at1 b.compile w := by
  change Aperture.PRA.eval (add a.compile b.compile) _ = _
  rw [addE]
  rfl

theorem evalNum (w : X) (k : Nat) : at1 (LX.num k).compile w = lit k :=
  ObjectProof.modelNum k w

theorem evalFork (w : X) (a b : LX) : at1 (LX.fork a b).compile w = forkN (at1 a.compile w) (at1 b.compile w) := by
  change Aperture.PRA.eval (two forkPR a.compile b.compile) _ = _
  rw [twoE]
  rfl

theorem evalPred (w : X) (a : LX) : at1 (LX.pred a).compile w = P (at1 a.compile w) := by
  change Aperture.PRA.eval (sub a.compile (numeralPR 1)) _ = _
  rw [subE,numeralModel]
  change (at1 a.compile w) ⊖ₚ S Z = _
  rw [subS,subZ]

theorem childStack (cs : List (List LX)) (w t : X) :
    at2 (pushPR cs) w t = (cs.map (fun es => packN (es.map (fun e => at1 e.compile w)))).foldr consN t := by
  induction cs with
  | nil => exact Equations.proj _ _
  | cons es cs ih =>
    unfold at2 pushPR
    rw [incE,pairE,packModel]
    simp only [List.map_cons,List.map_map,List.foldr_cons]
    rw [show Aperture.PRA.eval (pushPR cs) (push w (push t Fin.elim0)) = at2 (pushPR cs) w t from rfl,ih]
    congr 2
    apply congrArg packN
    apply List.map_congr_left
    intro e he
    change Aperture.PRA.eval (one e.compile (.proj 0)) (push w (push t Fin.elim0)) = _
    rw [oneE,Equations.proj]
    rfl

theorem packSlot (xs : List X) (i : Nat) (h : i < xs.length) :
    slot (lit i) (packN xs) = xs[i] := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs => exact slotZ _ _
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [packN,show (lit (i+1):X) = S (lit i) from rfl,slotS]
      exact ih xs (by simpa using h)

/-- A successful checker cannot reach a nonempty unfinished stack at its budget.
Hence the model's next guarded expansion exists at any recorded live prefix. -/
theorem nextAcceptedCase (v i : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v)
    (hn : run relWorkStepPR i (at1 initRelPR v) ≠ O) :
    let pre := run relWorkStepPR i (at1 initRelPR v)
    let w := head (P pre)
    let rest := tail (P pre)
    ∃ g ∈ [0,1,2,3,4,5,6,7], ∃ c ∈ relGroup g,
      at1 (fieldPR (.proj 0) 0) w = lit g ∧
      (∀ b ∈ c.guards, b.holdsModel w) ∧
      run relWorkStepPR (S i) (at1 initRelPR v) = S (at2 (pushPR c.children) w rest) := by
  apply sourceRelPrefixCase v i h _ hn
  rcases Exec.leOrLt (at1 budgetRelPR v) i with he|he
  · rcases ltOrEq hi with lt|eq
    · exact lt
    · exact False.elim (hn (eq ▸ (sourceRelModel v).mp h))
  · exact he
#print axioms childStack
#print axioms nextAcceptedCase
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]
def taskN (g : Nat) (a b s d : X) := packN [lit g,a,b,s,d,Z,Z,Z]
theorem taskField0 (g : Nat) (a b s d : X) : slot (lit 0) (taskN g a b s d) = lit g := by
  unfold taskN
  exact packSlot _ 0 (by change 0 < 8; decide)
theorem taskField1 (g : Nat) (a b s d : X) : slot (lit 1) (taskN g a b s d) = a := by
  unfold taskN
  exact packSlot _ 1 (by change 1 < 8; decide)
theorem taskField2 (g : Nat) (a b s d : X) : slot (lit 2) (taskN g a b s d) = b := by
  unfold taskN
  exact packSlot _ 2 (by change 2 < 8; decide)
theorem taskField3 (g : Nat) (a b s d : X) : slot (lit 3) (taskN g a b s d) = s := by
  unfold taskN
  exact packSlot _ 3 (by change 3 < 8; decide)
theorem taskField4 (g : Nat) (a b s d : X) : slot (lit 4) (taskN g a b s d) = d := by
  unfold taskN
  exact packSlot _ 4 (by change 4 < 8; decide)
theorem taskField5 (g : Nat) (a b s d : X) : slot (lit 5) (taskN g a b s d) = Z := by
  unfold taskN
  exact packSlot _ 5 (by change 5 < 8; decide)
theorem taskField6 (g : Nat) (a b s d : X) : slot (lit 6) (taskN g a b s d) = Z := by
  unfold taskN
  exact packSlot _ 6 (by change 6 < 8; decide)

theorem taskCase (v i : X) (g : Nat) (a b s d t : X)
    (h : at1 sourceRelPR v = O)
    (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN g a b s d) t)) :
    ∃ c ∈ relGroup g, (∀ q ∈ c.guards, q.holdsModel (taskN g a b s d)) ∧
      run relWorkStepPR (S i) (at1 initRelPR v) = S (at2 (pushPR c.children) (taskN g a b s d) t) := by
  have hn : run relWorkStepPR i (at1 initRelPR v) ≠ O := by
    rw [hp]; intro e; exact Equations.nz _ (Equations.inj _ _ e)
  obtain ⟨j,_,c,hc,hj,hguards,he⟩ := nextAcceptedCase v i h hi hn
  rw [hp,predS,headCons,fieldModel,taskField0] at hj
  have e := litInj hj
  subst j
  refine ⟨c,hc,?_,?_⟩
  · rwa [hp,predS,headCons] at hguards
  · rwa [hp,predS,headCons,tailCons] at he

theorem taskNextBound (v i : X) (g : Nat) (a b s d t : X)
    (h : at1 sourceRelPR v = O)
    (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN g a b s d) t)) :
    S i ≤ₚ at1 budgetRelPR v := by
  rcases ltOrEq hi with hlt|he
  · exact hlt
  · rw [he,(sourceRelModel v).mp h] at hp
    exact False.elim (Equations.nz _ (Equations.inj _ _ hp.symm))

macro "task_guards" : tactic =>
  `(tactic| simp only [LG.holdsModel,tagEq,opEq,atVar,aL,bL,sL,dL,deltaL,eL,epsL,v,n,zeroL,
    evalField,evalLeft,evalRight,evalTag,evalHalf,evalNum,evalPlus,evalPred,evalFork,
    taskField0,taskField1,taskField2,taskField3,taskField4,taskField5,taskField6] at *)
theorem stepRejectTask (v i a b s d t : X)
    (h : at1 sourceRelPR v = O)
    (hi : i ≤ₚ at1 budgetRelPR v)
    (hp : run relWorkStepPR i (at1 initRelPR v) = S (consN (taskN 7 a b s d) t))
    (hv : tagN a = lit 1 ∨ tagN a = lit 3) : False := by
  obtain ⟨c,hc,hg,_⟩ := taskCase v i 7 a b s d t h hi hp
  change c ∈ stepCases at hc
  obtain ⟨k,hk,hkg⟩ := stepCaseInputTag c hc
  have ht := hg _ hkg
  task_guards
  rcases hv with hv|hv <;> rw [hv] at ht <;> have he := litInj ht <;> subst k <;> simp at hk

#print axioms taskCase
#print axioms stepRejectTask
end NativeLongAsk.FinitePlan.Numeric
