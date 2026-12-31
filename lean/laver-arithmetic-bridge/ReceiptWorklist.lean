import NativeReceiptTasks

/-! The constructive direction of the numerical worklist checker.
A finite derivation using the *first* matching guarded rules gives an
actual accepted receipt if its number of task nodes fits the deployed
cubic budget. This does not yet supply that bound for every typed
selected step. -/
namespace NativeQuery.ReceiptWorklist
open NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.PRA.Rows
open Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress.Model

inductive FirstCase (w : Nat) : List LCase → LCase → Prop where
  | here {c cs} : (∀ g ∈ c.guards, LG.holdsModel w g) → FirstCase w (c::cs) c
  | later {c cs d} : (¬ ∀ g ∈ c.guards, LG.holdsModel w g) → FirstCase w cs d → FirstCase w (c::cs) d

theorem localForward {w t : Nat} {cs : List LCase} {c : LCase}
    (h : FirstCase w cs c) :
    at2 (localPR cs) w t = S (at2 (pushPR c.children) w t) := by
  induction h with
  | here hg =>
    unfold at2 localPR
    rw [eqIfSame]
    · rw [incE]
    · rw [oneE,numeralModel,Equations.proj]
      exact (guardsModel _ _).mpr hg
  | later hg h ih =>
    unfold at2 localPR
    rw [eqIfDiff]
    · exact ih
    · rw [oneE,numeralModel,Equations.proj]
      exact fun e => hg ((guardsModel _ _).mp e)

theorem dispatchForward (gs : List Nat) (w t g : Nat)
    (hg : g ∈ gs) (h : at1 (fieldPR (.proj 0) 0) w = lit g) :
    at2 (relDispatch gs) w t = at2 (localPR (relGroup g)) w t := by
  induction gs with
  | nil => simp at hg
  | cons j js ih =>
    have eq : at2 (relDispatch (j::js)) w t =
      if at1 (fieldPR (.proj 0) 0) w = lit j then at2 (localPR (relGroup j)) w t
      else at2 (relDispatch js) w t := by
      unfold at2
      rw [relDispatch,eqIfModel,numeralModel]
      have he : Aperture.PRA.eval (fieldPR (.proj 0) 0) (push w (push t Fin.elim0)) =
          at1 (fieldPR (.proj 0) 0) w := by
        unfold at1 fieldPR wordAt
        simp only [pra_eval,numeralModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero]
      rw [he]
      split <;> simp_all
    rw [eq]
    by_cases e : j = g
    · subst j; rw [h,ite_eq_left rfl]
    · have hne : at1 (fieldPR (.proj 0) 0) w ≠ lit j := by
        rw [h]
        have litNat (i : Nat) : (lit i : Nat) = i := by
          induction i with
          | zero => rfl
          | succ i ih =>
            change Nat.succ (lit i : Nat) = i+1
            rw [ih]
        rw [litNat,litNat]
        exact Ne.symm e
      rw [ite_eq_right hne]
      exact ih (List.mem_cons.mp hg |>.resolve_left (Ne.symm e))

def childWords (w : Nat) (c : LCase) : List Nat :=
  c.children.map (fun es => packN (es.map (fun e => at1 e.compile w)))

theorem workForward (w t g : Nat) (c : LCase)
    (hg : g ∈ [0,1,2,3,4,5,6,7])
    (h : at1 (fieldPR (.proj 0) 0) w = lit g)
    (hc : FirstCase w (relGroup g) c) :
    at1 relWorkStepPR (S (consN w t)) = S ((childWords w c).foldr consN t) := by
  have hz : S (consN w t) ≠ Z := Equations.nz _
  have ho : S (consN w t) ≠ O := by
    intro e
    have h := Equations.inj _ _ e
    have h' := consGrows w t
    rw [h] at h'
    exact noSuccZ _ h'
  rw [relWorkModel _ hz ho,predS,headCons,tailCons,relLocalPR,
    dispatchForward _ _ _ _ hg h,localForward hc,childStack]
  rfl


/-- A task certificate is independent of the parent's untouched stack.
This is the invariant needed for concatenating actual worklist runs. -/
def Clears (w fuel : Nat) : Prop :=
  ∀ t : Nat, run relWorkStepPR fuel (S (consN w t)) = S t

inductive ClearsList : List Nat → Nat → Prop where
  | nil : ClearsList [] 0
  | cons {w fuel ws total} : Clears w fuel → ClearsList ws total →
      ClearsList (w::ws) (fuel+total)

theorem runAddNat (i j x : Nat) :
    run relWorkStepPR (i+j) x = run relWorkStepPR j (run relWorkStepPR i x) := by
  induction j with
  | zero => exact (runZ _ _).symm
  | succ j ih =>
    change run relWorkStepPR (S (i+j)) x = run relWorkStepPR (S j) (run relWorkStepPR i x)
    rw [runS,runS,ih]

theorem clearList {ws fuel} (h : ClearsList ws fuel) (t : Nat) :
    run relWorkStepPR fuel (S (ws.foldr consN t)) = S t := by
  induction h with
  | nil => exact runZ _ _
  | cons hc hs ih =>
    rw [List.foldr_cons,runAddNat,hc]
    exact ih

theorem clearTask (w g : Nat) (c : LCase) (n : Nat)
    (hg : g ∈ [0,1,2,3,4,5,6,7])
    (h : at1 (fieldPR (.proj 0) 0) w = lit g)
    (hc : FirstCase w (relGroup g) c)
    (hs : ClearsList (childWords w c) n) : Clears w (1+n) := by
  intro t
  rw [runAddNat]
  have e : run relWorkStepPR 1 (S (consN w t)) =
      S ((childWords w c).foldr consN t) := by
    change run relWorkStepPR (S Z) _ = _
    rw [runS,runZ]
    exact workForward w t g c hg h hc
  rw [e]
  exact clearList hs t

/-- A finite worklist witness clears the actual source relation check
as soon as its node count fits the actual numerical fuel budget. -/
theorem acceptBounded (v w fuel : Nat)
    (hinit : at1 initRelPR v = S (consN w Z))
    (h : Clears w fuel)
    (hbudget : fuel ≤ₚ at1 budgetRelPR v) :
    at1 sourceRelPR v = O := by
  apply (sourceRelModel v).mpr
  apply pad (n := fuel) ?_ relFrozenOne hbudget
  rw [hinit,h]
  rfl

#print axioms clearTask
#print axioms acceptBounded
#print axioms localForward
#print axioms dispatchForward
#print axioms workForward
end NativeQuery.ReceiptWorklist
