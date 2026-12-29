import SourceProofTransport.Lazy.StockLazyStructuralRun
set_option autoImplicit false

namespace StockIndexedCutTree.Full.Graft.LazyStructural

open RichGentzen RichGentzen.Signed
open Z3Source
open StockIndexedCutTree (Frame bracket)
open StockLazyShellLocal
open StockTheoryLeafEnvelope (Root moveWith nominal)

/-- Exactly the positive WkR branch of the existing dispatcher, with
the already certified child header passed rather than recomputed. -/
def weakenRWith {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkR a p) (q : Seq)
    (wa : a.wf u.source.cursor.ctx = true) (child : infer u.source.cursor.ctx p = some q) :
    View R k F := by
  have src : infer u.source.cursor.ctx (.wkR a p) = some u.source.header :=
    tag ▸ u.source.checked
  have shape : (⟨q.ant,a::q.suc⟩ : Seq) = u.source.header := by
    simpa [infer,wa,child] using src
  let yes := neg (form (nominal u.source.cursor.binders) a)
  have cached : bracket F = (sideG u.source.cursor ++ sideL u.source.cursor q.ant) ++ yes ::
      sideR u.source.cursor q.suc := by
    rw [u.frame,hdr,← shape]
    simp only [StockNominalShells.bracket,sideG,sideL,sideR,yes,List.map_cons,List.append_assoc]
  exact shiftFrom u .weaken (sideG u.source.cursor ++ sideL u.source.cursor q.ant)
    yes (sideR u.source.cursor q.suc) cached p q
    (by simp [moveWith,tag,childCursor0]) child
    (by simp only [childBracket,StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc])

private theorem optionProof_some {α β : Type} (m : Option α)
    (missing : m = none → β) (hit : ∀ a, m = some a → β)
    {a : α} (eq : m = some a) :
    (Option.rec (motive := fun t => m = t → β) missing hit m rfl) = hit a eq := by
  cases eq
  rfl

private theorem applyReverse {α β : Type} {m n : α} (f : m = n → β)
    (p : n = m) (h : m = m) :
    Eq.rec (motive := fun z _ => m = z → β) f p h = f p.symm := by
  cases p
  rfl

theorem weakenR_ofInput {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkR a p) (q : Seq)
    (wa : a.wf u.source.cursor.ctx = true) (child : infer u.source.cursor.ctx p = some q) :
    weakenR u a p tag = weakenRWith u a p tag q wa child := by
  simp only [weakenR,dite_eq_left wa]
  refine (optionProof_some (infer u.source.cursor.ctx p) _ _ child).trans ?_
  refine (applyReverse _ _ _).trans ?_
  rfl

theorem weakenRWith_law {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (a : Fm) (p : Pf) (tag : u.source.cursor.proof = .wkR a p) (q : Seq)
    (wa : a.wf u.source.cursor.ctx = true) (child : infer u.source.cursor.ctx p = some q) :
    ShiftLaw u .weaken (sideG u.source.cursor ++ sideL u.source.cursor q.ant)
      (weakenRWith u a p tag q wa child) :=
  by unfold weakenRWith; apply shiftFrom_correct


theorem next_weakRight_with {R : Root} {k : Nat} {C F : Frame} (u : Handle R k F)
    (env : StockLazyRun.Env R k C F) (hk : 1 < k) (a : Fm) (p : Pf)
    (tag : u.source.cursor.proof = .wkR a p) (q : Seq)
    (wa : a.wf u.source.cursor.ctx = true) (child : infer u.source.cursor.ctx p = some q) :
    StockLazyStructuralRun.next hk (.source u env) =
      .reveal (.pull (weakenRWith u a p tag q wa child) env) := by
  rw [← weakenR_ofInput u a p tag q wa child]
  rcases u with ⟨⟨path,⟨ctx,sourcePath,target,current,scope⟩,original,header,checked⟩,height,frame,sorted⟩
  dsimp only at tag
  cases tag
  rfl

#print axioms next_weakRight_with
#print axioms weakenR_ofInput
#print axioms weakenRWith_law
end StockIndexedCutTree.Full.Graft.LazyStructural
