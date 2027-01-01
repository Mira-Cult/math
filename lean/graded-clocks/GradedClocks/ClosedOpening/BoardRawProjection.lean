import GradedClocks.ClosedOpening.BoardClockRank
namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw Aperture.Tree
set_option autoImplicit false
variable {n d : Nat}

/-- The entire decorated board tree is dominated by the independent
literal grade-zero raw clock at the same width. This is a coarse
comparison, not a conventional bound depending on the board's finite
ordinary-level mask. -/
theorem boardRawUpper {s : Position} (an : Acc (Edge (board n d)) s)
    (ac : Acc (Edge (clock 0 d)) (forget.state s)) (full : Bool) :
    branch (fun op=>full || boardPrompt op) s an ≼
      branch (fun op=>full || prompt op) (forget.state s) ac := by
  induction an with
  | intro s h ih=>
    cases s with
    | blocked=>cases ac; trivial
    | run x ks=>
      cases ks with
      | nil=>cases ac; trivial
      | cons op k=>
        change Acc (Edge (clock 0 d)) (.run (forget.box x) (forget.frame op::k.map forget.frame)) at ac
        change branch (fun op=>full || boardPrompt op) (.run x (op::k)) _ ≼
          branch (fun op=>full || prompt op) (.run (forget.box x) (forget.frame op::k.map forget.frame)) ac
        rw [unfoldBranch,unfoldBranch]
        let F:=fun a=>branch (fun op=>full || boardPrompt op)
          (step (board n d) x k a op) ((Acc.intro _ h).inv (.move x k op a))
        let G:=fun a=>branch (fun op=>full || prompt op)
          (step (clock 0 d) (forget.box x) (k.map forget.frame) a (forget.frame op))
          (ac.inv (.move (forget.box x) (k.map forget.frame) (forget.frame op) a))
        have sim : ∀ a,F a≼G (forced a op) := by
          intro a
          rcases forward n d x k a op with e|bad
          · have ha : Acc (Edge (clock 0 d)) (forget.state (step (board n d) x k a op)) := by
              rw [e]; exact ac.inv (.move _ _ _ _)
            have hl := ih _ (.move x k op a) ha
            rw [clockBranchTransport (d:=d) _ e ha (ac.inv (.move _ _ _ _))] at hl
            exact hl
          · unfold F
            have ha : Acc (Edge (board n d)) .blocked := by rw [←bad]; exact (Acc.intro _ h).inv (.move x k op a)
            rw [branchTransport (n:=n) (d:=d) _ bad _ ha]
            cases ha; trivial
        change (if full || boardPrompt op then Tree.node F else F 0) ≼
          (if full || boardPrompt op then Tree.node G else G 0)
        split
        · intro a; exact ⟨forced a op,sim a⟩
        · rename_i he
          have hp : prompt (forget.frame op)=false := by
            cases full <;> simp_all [boardPrompt]
          have e:=clockHiddenStep (d:=d) (forget.box x) (k.map forget.frame) (forget.frame op) (forced 0 op) hp
          have low:=sim 0
          unfold G at low
          rw [clockBranchTransport (d:=d) _ e _ (ac.inv (.move _ _ _ 0))] at low
          exact low

theorem boardRawCapUpper (n d : Nat) (full : Bool) :
    branch (fun op=>full || boardPrompt op) start (accessible (boardStops n d)) ≼ cap 0 d full :=
  boardRawUpper _ (accessible (clockStops 0 d)) full

#print axioms boardRawUpper
#print axioms boardRawCapUpper
end Aperture.Graded.Port
