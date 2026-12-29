import SourceProofTransport.Lazy.StockLazyUnifiedPreparation

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyLogicalPlan (Children SealedHead recipeChoices children prepare checkWalk)
open StockCanonicalArc (Wanted Hop)

theorem childrenTotal {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (xs : List Wanted)
    (authored : ∀ w ∈ xs, Nonempty (Geometry u w)) : ∃ c, children u xs = some c := by
  induction xs with
  | nil => exact ⟨.nil,rfl⟩
  | cons a xs ih =>
    obtain ⟨ax⟩ := authored a (List.mem_cons_self)
    obtain ⟨q,installed⟩ := attachTotal u a ax
    obtain ⟨qs,tail⟩ := ih (fun w atTail => authored w (List.mem_cons_of_mem _ atTail))
    exact ⟨.cons q qs,by simp [children,installed,tail,Option.bind_eq_bind]⟩

theorem prepareTotal {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    {xs : List Wanted} {answer : Option StockLogicalInput23.GuardRequest}
    (exactRecipe : recipeChoices u.source.cursor u.source.path = some (xs,answer))
    (authored : ∀ w ∈ xs, Nonempty (Geometry u w)) :
    ∃ h, prepare u = some h ∧ h.arcs = xs ∧ h.guard = answer := by
  obtain ⟨c,roster⟩ := childrenTotal u xs authored
  refine ⟨⟨xs,answer,exactRecipe,c⟩,?_,rfl,rfl⟩
  unfold prepare
  split
  · rename_i refused
    rw [exactRecipe] at refused
    contradiction
  · rename_i x a ran
    have eq : (x,a) = (xs,answer) := Option.some.inj (ran.symm.trans exactRecipe)
    cases eq
    simp [roster,Option.bind_eq_bind]

theorem guardTotal {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (h : SealedHead R k F u) (x : Wanted) (packet : StockLogicalInput23.GuardRequest)
    (rules : h.arcs = [x]) (issuer : h.guard = some packet)
    (hs : List Hop) (fork : StockLazyLogicalPlan.guardSteps x.reads = some hs)
    (typed : WalkOK k (bracket F) hs packet.goal) :
    ∃ g, h.guardAperture = some g ∧ g.steps = hs ∧ g.source = packet := by
  obtain ⟨⟨D,v⟩,visited,geometry⟩ := totalWalk (site:=u.source.path) (tag:=0) typed
  refine ⟨⟨packet,issuer,hs,D,v,geometry⟩,?_,rfl,rfl⟩
  unfold StockLazyLogicalPlan.SealedHead.guardAperture
  split
  · rename_i absent
    rw [issuer] at absent
    contradiction
  · rename_i t it
    have eq : t = packet := Option.some.inj (it.symm.trans issuer)
    cases eq
    simp only [rules,fork,visited,Option.bind_eq_bind,Option.bind_some,geometry,dite_true,pure]

#print axioms prepareTotal
#print axioms guardTotal
end StockLazyUnifiedPreparation
