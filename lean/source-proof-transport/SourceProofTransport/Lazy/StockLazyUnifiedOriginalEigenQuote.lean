import SourceProofTransport.Lazy.StockLazyUnifiedSourceSpineQuote
import SourceProofTransport.Lazy.StockLazyUnifiedSelectedGo

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyLogicalPlan (Route prepare)
open StockCanonicalArc (eigenRecipe Wanted Hop)
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockLazyUnifiedPreparation
open StockIndexedQuantifierRoster

inductive EigenOriginal : Pf → Pf → Prop where
  | allR (s : SortTy) (a : Fm) (side : Seq) (p : Pf) : EigenOriginal (.allR s a side p) p
  | exL (s : SortTy) (a : Fm) (side : Seq) (p : Pf) : EigenOriginal (.exL s a side p) p

theorem EigenOriginal.requires {raw p : Pf} (e : EigenOriginal raw p) : requiresRecipe raw = true := by
  cases e <;> rfl

def exactSyntax (W : Wanted) (p : Pf) : Prop :=
  W.reads.length = 4 ∧ W.arc.formArc.arm = 0 ∧ W.authoredChild = p

theorem eigen_syntax {R : Root} {k : Nat} {F : Frame}
    (u : Handle R k F) {p : Pf} (eigen : EigenOriginal u.source.cursor.proof p) :
    ∃ W : Wanted, EigenRoster u W ∧ exactSyntax W p := by
  generalize h : u.source.cursor.proof = src at eigen
  cases eigen with
  | allR s a side p =>
    obtain ⟨W,picked⟩ := picked_allR u h
    refine ⟨W,allEigenRoster u h W picked,?_⟩
    have check := u.source.checked
    unfold EigenPick at picked
    rw [h] at check picked
    obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.allInput check
    rw [parent] at check
    unfold eigenRecipe at picked
    rw [check] at picked
    dsimp [Bind.bind,Option.bind] at picked
    rw [child] at picked
    dsimp [Bind.bind,Option.bind,Pure.pure] at picked
    cases Option.some.inj picked
    exact ⟨rfl,rfl,rfl⟩
  | exL s a side p =>
    obtain ⟨W,picked⟩ := picked_exL u h
    refine ⟨W,exEigenRoster u h W picked,?_⟩
    have check := u.source.checked
    unfold EigenPick at picked
    rw [h] at check picked
    obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.exInput check
    rw [parent] at check
    unfold eigenRecipe at picked
    rw [check] at picked
    dsimp [Bind.bind,Option.bind] at picked
    rw [child] at picked
    dsimp [Bind.bind,Option.bind,Pure.pure] at picked
    cases Option.some.inj picked
    exact ⟨rfl,rfl,rfl⟩

/-- Finite quote syntax from either exact Stock eigen head. Both retain
the genuine original child at source path ++ [0], rather than sourcing
a family from a supplied arbitrary typed descriptor. -/
theorem authored_eigen_spine {R : Root} {k : Nat} {C F : Frame}
    (hk : 1 < k) (u : Handle R k F) {p : Pf} (eigen : EigenOriginal u.source.cursor.proof p)
    (g : Env (Code R k) k C F) :
    ∃ (W : Wanted) (d : Route R k F u W) (code : Code R k F) (i : Instr (Code R k) k F),
      next hk (.exec (.authored u) g) = .act (.go (exec i g)) ∧ generatedHead code = some (.rule i) ∧
        origin code = some (seedOf d.view.h) ∧ spine code = W.reads.map Hop.op ∧ (spine code).length = 4 ∧
        d.view.h.source.path = u.source.path ++ [0] ∧ d.view.h.source.cursor.proof = p := by
  obtain ⟨W,roster,len,arm,kid⟩ := eigen_syntax u eigen
  obtain ⟨p,actual,arcs,unguarded⟩ := prepareTotal u roster.picked
    (by intro v mv; have same := List.mem_singleton.mp mv; rw [same]; exact roster.geometry)
  obtain ⟨code,head,build,h⟩ := sealedUnaryHead p W arcs unguarded roster.shape
  obtain ⟨route,qt,ops,selected⟩ := selected_unary_quote p W arcs unguarded code build
  have rule : requiresRecipe u.source.cursor.proof = true := eigen.requires
  have sel : selectPlan u = some (.rule head) := by
    simp [selectPlan,actual,build,h,Option.bind_eq_bind]
  exact ⟨W,route,code,head,selectedGo hk u g rule head sel,h,qt,ops,
    by rw [ops,List.length_map,len],by simpa only [arm] using route.arrived,selected.trans kid⟩

#print axioms authored_eigen_spine
end StockLazyUnifiedFront.ScopeCredit

