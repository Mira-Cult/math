import GradedClocks.ArrowFloor.Semantics

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Aperture.Tree

noncomputable section

theorem nonPromptStep (d : Nat) (op : I) (x : V) (k : List I) (a : Nat)
    (h : Graded.prompt op=false) :
    step (arrowClock d) x k a op=step (arrowClock d) x k 0 op := by
  cases op <;> try rfl
  case launch=>contradiction
  case build=>contradiction
  case wire=>contradiction
  case ask=>contradiction
  case loop n f=>cases n <;> rfl

theorem Moves.targetAcc {d : Nat} {s t : S} (h : Moves d s t) (a : Acc (Edge (arrowClock d)) s) :
    Acc (Edge (arrowClock d)) t := by
  induction h with
  | refl=>exact a
  | step n h ih=>exact ih (a.inv (.move _ _ _ n))

theorem branchEq {d : Nat} (K : I→Bool) {s t : S} (e : s=t)
    (a : Acc (Edge (arrowClock d)) s) (b : Acc (Edge (arrowClock d)) t) :
    branch K s a=branch K t b := by cases e; rfl

theorem Moves.rankBound {d : Nat} {s t : S} (h : Moves d s t)
    (a : Acc (Edge (arrowClock d)) s) (full : Bool) :
    branch (fun op=>full || Graded.prompt op) t (h.targetAcc a) ≼
      branch (fun op=>full || Graded.prompt op) s a := by
  induction h with
  | refl=>exact Tree.refl _
  | @step x k op n t h ih=>
    let K := fun op : I=>full || Graded.prompt op
    have hn := ih (a.inv (.move x k op n))
    rw [unfoldBranch]
    by_cases keep : K op=true
    · rw [ite_eq_left keep]
      exact Tree.trans hn (child (fun i=>branch K _ (a.inv (.move x k op i))) n)
    · rw [ite_eq_right keep]
      have p : Graded.prompt op=false := by
        cases e : Graded.prompt op <;> simp [K,e] at keep ⊢
      have eq := nonPromptStep d op x k n p
      have e := branchEq K eq (a.inv (.move x k op n)) (a.inv (.move x k op 0))
      change branch K t (h.targetAcc (a.inv (.move x k op n))) ≼ _
      change _ ≼ branch K _ (a.inv (.move x k op 0))
      rw [←e]
      exact hn

/-- The actual gate and its numerical calls realize every semantic
child in the actual physical prompt tree (also in the full tree). -/
theorem groundRank (d : Nat) (T : Tree Nat) {v : V} (h : Ground d T v)
    (a : Acc (Edge (arrowClock d)) (.run v [.observe])) (full : Bool) :
    T ≼ branch (fun op=>full || Graded.prompt op) (.run v [.observe]) a := by
  induction T generalizing v with
  | leaf=>trivial
  | node f ih =>
    obtain ⟨g,hg,hn⟩:=h
    have observe : Graded.step (arrowClock d) v [] 0 .observe=.run v [.ask g] := by
      simp only [step,show (arrowClock d).d=d from rfl,hg]
    have path : Moves d (.run v [.observe]) (.run v [.ask g]) :=
      .step 0 (observe ▸ .refl _)
    apply Tree.trans _ (path.rankBound a full)
    rw [unfoldBranch]
    simp only [Graded.prompt,Bool.or_true,ite_true]
    intro n
    obtain ⟨y,hy,ry⟩:=hn n
    let s : S := step (arrowClock d) v [] n (.ask g)
    have path' : Moves d s (.run y [.observe]) := hy [.observe]
    let b := (path.targetAcc a).inv (.move v [] (.ask g) n)
    exact ⟨n,Tree.trans (ih n ry (path'.targetAcc b)) (path'.rankBound b full)⟩

#print axioms Moves.rankBound
#print axioms groundRank
end
end Aperture.Graded.ArrowFloor
