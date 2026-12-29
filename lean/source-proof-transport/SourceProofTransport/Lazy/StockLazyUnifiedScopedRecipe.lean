import SourceProofTransport.Lazy.StockLazyUnifiedRecipeCustody
import SourceProofTransport.Lazy.StockLazyUnifiedPaintedWitness

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyLogicalPlan (Route SealedHead prepare)
open StockCanonicalArc (Wanted)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Logical equality of actual successor sets. This does not add a
transition between the two commands or a new fuel unit. -/
theorem accessible_of_same_next {C : Frame} {x y : CCmd R k C}
    (same : next hk x = next hk y) (hy : accessible hk y) : accessible hk x := by
  intro old
  cases hy old with
  | intro _ h =>
    constructor
    intro d edge
    apply h d
    rcases d with ⟨D,d,db⟩
    unfold Earlier at edge ⊢
    cases edge with
    | action a eq => exact .action a (same.symm.trans eq)
    | theory p eq pub => exact .theory p (same.symm.trans eq) pub
    | guard eq pub => exact .guard (same.symm.trans eq) pub

theorem generated_reveal {F : Frame} (code : Code R k F) (i : Instr (Code R k) k F)
    (actual : generatedHead code = some (.rule i)) : revealHead hk code = .rule i := by
  cases code <;> simp [generatedHead] at actual <;> cases actual <;> rfl

/-- Every selected compiler recipe at a real original logical head has
the same actual mounted next, with the full same physically captured g.
No synthetic intermediate action is added by replacing the reveal. -/
theorem authored_mounted_recipe_next {A C F : Frame} (u : Handle R k A) (mount : Mount k A F)
    (g : Env (Code R k) k C F) (book : SealedHead R k A u) (code : Code R k A)
    (i : Instr (Code R k) k A) (logical : requiresRecipe u.source.cursor.proof = true)
    (prepared : prepare u = some book) (built : fromPlan book = some code)
    (generated : generatedHead code = some (.rule i)) :
    next hk (.exec (mount.install (.authored u)) g) = next hk (.exec (mount.install code) g) := by
  have choose : selectPlan u = some (.rule i) := by
    simp [selectPlan,prepared,built,generated,Option.bind_eq_bind]
  have chosen : revealHead hk (.authored u) = .rule i := selectedHead hk u logical i choose
  have exactCode : revealHead hk code = .rule i := generated_reveal _ _ generated
  rw [next,next,mounted_reveal,mounted_reveal,chosen,exactCode]

theorem authored_mounted_recipe_fund {A C F : Frame} (u : Handle R k A) (mount : Mount k A F)
    (g : Env (Code R k) k C F) (book : SealedHead R k A u) (code : Code R k A)
    (i : Instr (Code R k) k A) (logical : requiresRecipe u.source.cursor.proof = true)
    (prepared : prepare u = some book) (built : fromPlan book = some code)
    (generated : generatedHead code = some (.rule i))
    (sleeve : accessible hk (.exec (mount.install code) g)) :
    accessible hk (.exec (mount.install (.authored u)) g) :=
  accessible_of_same_next (authored_mounted_recipe_next u mount g book code i logical prepared built generated) sleeve

/-- The exact structural return from an eigen/witness body. In all
four cases the proper original subproof and the original scope are
read from the attached Route itself; the live Thin keeps its physical
incidence and the caller may not supply a same-sequent alternate. -/
theorem original_modal_final_view {A C F A' : Frame} (u : Handle R k A) (outer : Mount k A A')
    (old : Env (Code R k) k C A') (rootWorld : OccurrenceEnv hk old)
    {raw : Pf} (modal : EigenOriginal u.source.cursor.proof raw ∨
      ∃ t, WitnessOriginal u.source.cursor.proof t raw)
    (W : Wanted) (d : Route R k A u W) (desc : W.authoredChild = raw)
    (mount : Mount k d.roof F)
    {E' : Frame} (g : Env (Code R k) k E' F) (world : OccurrenceEnv hk g)
    (ih : StructuralIH (.scoped u outer old rootWorld)) :
    accessible hk (.exec (mount.install (Code.view d.view)) g) := by
  apply mounted_original_route_recursive (.scoped u outer old rootWorld) u W d mount g world rfl _ ih
  change StockLogicalBase.sourceHeight W.authoredChild < StockLogicalBase.sourceHeight u.source.cursor.proof
  rw [desc]
  generalize h : u.source.cursor.proof = src at modal
  rcases modal with h|⟨t,h⟩
  · cases h <;> exact Nat.lt_succ_self _
  · cases h <;> exact Nat.lt_succ_self _

#print axioms authored_mounted_recipe_next
#print axioms authored_mounted_recipe_fund
#print axioms original_modal_final_view
end StockLazyUnifiedFront.ScopeCredit

