import GradedClocks.ClosedOpening.PhysicalAdequacy
import GradedClocks.Internal.ApertureGradedRank
namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
open Aperture.Tree
set_option autoImplicit false
variable {n d : Nat}

theorem boardStopsOfClock {u : State Nat Nat}
    (h : Stops (clock 0 d) u) :
    ∀ s : Position, forget.state s=u → Stops (board n d) s := by
  induction h with
  | blocked =>
    intro s hs
    cases s with
    | blocked=>exact .blocked
    | run x k=>contradiction
  | done x=>
    intro s hs
    cases s with
    | blocked=>contradiction
    | run y k=>cases k
               · exact .done _
               · simp [Relabel.state] at hs
  | @next x k op all ih=>
    intro s hs
    cases s with
    | blocked=>contradiction
    | run y ops=>
      cases ops with
      | nil=>simp [Relabel.state] at hs
      | cons f fs=>
        simp only [Relabel.state,List.map_cons,State.run.injEq,List.cons.injEq] at hs
        obtain ⟨rfl,rfl,rfl⟩:=hs
        apply Stops.next
        intro a
        rcases forward n d y fs a f with ok|bad
        · exact ih (forced a f) _ ok
        · rw [bad]; exact .blocked

theorem boardStops (n d : Nat) : Stops (board n d) (start : Position) :=
  boardStopsOfClock (clockStops 0 d) _ rfl

def boardPrompt (op : Frame) : Bool := prompt (forget.frame op)

theorem actualStep {s s' : Position} {a : Nat} (h : next n d a s=some s') :
    ∃ x k op, s=.run x (op::k) ∧ step (board n d) x k a op=s' := by
  cases s with
  | blocked=>contradiction
  | run x k=>cases k
             · contradiction
             · rename_i op k
               simp only [next] at h
               split at h
               · exact ⟨x,k,op,rfl,Option.some.inj h⟩
               · contradiction

theorem hiddenStep (x : Cell) (k : List Frame) (op : Frame) (a : Nat)
    (h : boardPrompt op=false) :
    step (board n d) x k a op=step (board n d) x k 0 op := by
  cases op with
  | loop q=>cases q <;> rfl
  | _=>first | rfl | contradiction

theorem branchTransport (K : Frame→Bool) {s t : Position}
    (e : s=t) (hs : Acc (Edge (board n d)) s) (ht : Acc (Edge (board n d)) t) :
    branch K s hs=branch K t ht := by cases e; rfl

/-- The selected physical query tree is below both of the actual
all-legal-choice board trees, counting all prompted moves or all moves. -/
theorem BoardShows.rankLower {s : Position} {t : Tree Nat}
    (h : BoardShows n d s t) (acc : Acc (Edge (board n d)) s) (full : Bool) :
    t ≼ branch (fun op=>full || boardPrompt op) s acc := by
  induction h with
  | done=>cases acc; exact Tree.refl _
  | @privateStep x k op a s t hid e h ih=>
    have hs : step (board n d) x k a op=s := by
      simp only [next] at e
      split at e
      · exact Option.some.inj e
      · contradiction
    subst s
    rw [unfoldBranch]
    split
    · let f := fun z=>branch (fun op=>full || boardPrompt op)
          (step (board n d) x k z op) (acc.inv (.move x k op z))
      change t ≼ Tree.node f
      exact Tree.trans (ih (acc.inv (.move x k op a))) (child f a)
    · rename_i e
      have hh : boardPrompt op=false := by cases full <;> simp_all
      have eq := hiddenStep (n:=n) (d:=d) x k op a hh
      have low := ih (acc.inv (.move x k op a))
      change t ≼ branch (fun op=>full || boardPrompt op) (step (board n d) x k 0 op) (acc.inv (.move x k op 0))
      rw [branchTransport _ eq _ (acc.inv (.move x k op 0))] at low
      exact low
  | @ask x k f u s e h ih=>
    rw [unfoldBranch]
    have hprompt : (full || boardPrompt (.ask f))=true := by cases full <;> rfl
    rw [ite_eq_left hprompt]
    intro a
    refine ⟨a,?_⟩
    change u a ≼ branch (fun op=>full || boardPrompt op) (step (board n d) x k a (.ask f)) (acc.inv (.move x k (.ask f) a))
    have hs : step (board n d) x k a (.ask f)=s a := Option.some.inj (e a)
    rw [branchTransport _ hs _ (by rw [←hs]; exact acc.inv (.move x k (.ask f) a))]
    exact ih a _

#print axioms boardStops
#print axioms BoardShows.rankLower
end Aperture.Graded.Port
