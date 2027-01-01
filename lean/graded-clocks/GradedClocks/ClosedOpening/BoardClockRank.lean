import GradedClocks.ClosedOpening.BoardObservationRank
namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw Aperture.Tree
set_option autoImplicit false
variable {n d : Nat}

theorem boardShowsNotBlocked {s : Position} {t : Tree Nat}
    (h : BoardShows n d s t) : s≠.blocked := by
  intro e
  subst s
  cases h

theorem clockHiddenStep (x : Box Nat Nat) (k : List I) (op : I) (a : Nat)
    (h : prompt op=false) :
    step (clock 0 d) x k a op=step (clock 0 d) x k 0 op := by
  cases op with
  | loop q=>cases q <;> rfl
  | _=>first | rfl | contradiction

theorem clockBranchTransport (K : I→Bool) {s t : State Nat Nat}
    (e : s=t) (hs : Acc (Edge (clock 0 d)) s) (ht : Acc (Edge (clock 0 d)) t) :
    branch K s hs=branch K t ht := by cases e; rfl

/-- Every actual decorated physical query tree is below the original
literal grade-zero clock at the same width. The wire choice is the
actual forced digit of the checked projection; refused moves cannot
occur in an observed surviving branch. -/
theorem BoardShows.clockLower {s : Position} {t : Tree Nat}
    (h : BoardShows n d s t) (acc : Acc (Edge (clock 0 d)) (forget.state s)) (full : Bool) :
    t ≼ branch (fun op=>full || prompt op) (forget.state s) acc := by
  induction h with
  | done=>cases acc; exact Tree.refl _
  | @privateStep x k op a s t hid e h ih=>
    have hs : step (board n d) x k a op=s := by
      simp only [next] at e
      split at e
      · exact Option.some.inj e
      · contradiction
    have he : forget.state s=step (clock 0 d) (forget.box x) (k.map forget.frame)
        (forced a op) (forget.frame op) := by
      rcases forward n d x k a op with e|e
      · simpa [hs] using e
      · rw [hs] at e
        exact False.elim (boardShowsNotBlocked h e)
    change Acc (Edge (clock 0 d)) (.run (forget.box x) (forget.frame op::k.map forget.frame)) at acc
    change t ≼ branch (fun op=>full || prompt op)
      (.run (forget.box x) (forget.frame op::k.map forget.frame)) acc
    rw [unfoldBranch]
    split
    · let f:=fun z=>branch (fun op=>full || prompt op)
          (step (clock 0 d) (forget.box x) (k.map forget.frame) z (forget.frame op))
          (acc.inv (.move (forget.box x) (k.map forget.frame) (forget.frame op) z))
      change t ≼ Tree.node f
      have ha : Acc (Edge (clock 0 d)) (forget.state s) := by rw [he]; exact acc.inv (.move _ _ _ _)
      have hl:=ih ha
      have ht := clockBranchTransport (d:=d) (fun op=>full || prompt op) he ha
        (acc.inv (.move (forget.box x) (k.map forget.frame) (forget.frame op) (forced a op)))
      rw [ht] at hl
      exact Tree.trans hl (child f (forced a op))
    · rename_i e
      have hp : prompt (forget.frame op)=false := by cases full <;> simp_all
      have he0 := he.trans (clockHiddenStep (d:=d) _ _ _ _ hp)
      have ha : Acc (Edge (clock 0 d)) (forget.state s) := by rw [he0]; exact acc.inv (.move _ _ _ _)
      have hl:=ih ha
      rw [clockBranchTransport (d:=d) (fun op=>full || prompt op) he0 ha
        (acc.inv (.move (forget.box x) (k.map forget.frame) (forget.frame op) 0))] at hl
      exact hl
  | @ask x k f u s e h ih=>
    change Acc (Edge (clock 0 d)) (.run (forget.box x) (forget.frame (.ask f)::k.map forget.frame)) at acc
    change Tree.node u ≼ branch (fun op=>full || prompt op)
      (.run (forget.box x) (forget.frame (.ask f)::k.map forget.frame)) acc
    rw [unfoldBranch]
    have hp : (full || prompt (forget.frame (.ask f)))=true := by cases full <;> rfl
    rw [ite_eq_left hp]
    intro a
    refine ⟨a,?_⟩
    have hs : step (board n d) x k a (.ask f)=s a := Option.some.inj (e a)
    have he : forget.state (s a)=step (clock 0 d) (forget.box x) (k.map forget.frame)
        a (forget.frame (.ask f)) := by
      rcases forward n d x k a (.ask f) with e|e
      · simpa [hs,forced] using e
      · rw [hs] at e
        exact False.elim (boardShowsNotBlocked (h a) e)
    have ha : Acc (Edge (clock 0 d)) (forget.state (s a)) := by rw [he]; exact acc.inv (.move _ _ _ _)
    have hl:=ih a ha
    rw [clockBranchTransport (d:=d) (fun op=>full || prompt op) he ha
      (acc.inv (.move (forget.box x) (k.map forget.frame) (forget.frame (.ask f)) a))] at hl
    exact hl

theorem BoardShows.clockCapLower {t : Tree Nat} (h : BoardShows n d start t) (full : Bool) :
    t ≼ cap 0 d full := h.clockLower (accessible (clockStops 0 d)) full

#print axioms BoardShows.clockLower
#print axioms BoardShows.clockCapLower
end Aperture.Graded.Port

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw Aperture.Tree
set_option autoImplicit false
variable {n m d : Nat}

/-- Relaxing the finite ordinary-level bound preserves every
surviving actual board branch. Refused children only contribute leaves,
so the complete prompt/full tree is monotone at the same width. -/
theorem boardRiseLower (r : n≤m) {s : Position} (an : Acc (Edge (board n d)) s)
    (am : Acc (Edge (board m d)) s) (full : Bool) :
    branch (fun op=>full || boardPrompt op) s an ≼
      branch (fun op=>full || boardPrompt op) s am := by
  induction an with
  | intro s h ih =>
    cases s with
    | blocked=>cases am; trivial
    | run x ks=>
      cases ks with
      | nil=>cases am; trivial
      | cons op k=>
        rw [unfoldBranch,unfoldBranch]
        let F:=fun a=>branch (fun op=>full || boardPrompt op)
          (step (board n d) x k a op) ((Acc.intro _ h).inv (.move x k op a))
        let G:=fun a=>branch (fun op=>full || boardPrompt op)
          (step (board m d) x k a op) (am.inv (.move x k op a))
        have sim : ∀ a,F a≼G a := by
          intro a
          rcases rise (d:=d) r x k a op with e|bad
          · have ha : Acc (Edge (board m d)) (step (board n d) x k a op) := by
              rw [e]; exact am.inv (.move _ _ _ _)
            have hl := ih _ (.move x k op a) ha
            rw [branchTransport (n:=m) (d:=d) _ e ha (am.inv (.move x k op a))] at hl
            exact hl
          · unfold F
            -- The branch at the refused original child is the leaf.
            have ha : Acc (Edge (board n d)) .blocked := by rw [←bad]; exact (Acc.intro _ h).inv (.move x k op a)
            rw [branchTransport (n:=n) (d:=d) _ bad _ ha]
            cases ha; trivial
        change (if full || boardPrompt op then Tree.node F else F 0) ≼
          (if full || boardPrompt op then Tree.node G else G 0)
        split
        · intro a; exact ⟨a,sim a⟩
        · exact sim 0

theorem boardRootRiseLower (r : n≤m) (full : Bool) :
    branch (fun op=>full || boardPrompt op) start (accessible (boardStops n d)) ≼
      branch (fun op=>full || boardPrompt op) start (accessible (boardStops m d)) :=
  boardRiseLower r _ _ full

#print axioms boardRiseLower
#print axioms boardRootRiseLower
end Aperture.Graded.Port
