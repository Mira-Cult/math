import SourceProofTransport.Lazy.StockLazyUnifiedPlanReady

set_option warningAsError true

namespace StockLazyUnifiedFront
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root asRule reserveAt)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedCommand StockLazyUnifiedCell

def requiresRecipe : Pf → Bool
  | .negL .. | .negR .. | .andL1 .. | .andL2 .. | .impR .. | .orR1 .. | .orR2 ..
  | .impL .. | .orL .. | .allR .. | .exL .. | .allL .. | .exR .. => true
  | _ => false

theorem routeNoTerminal {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (rule : requiresRecipe h.source.cursor.proof = true) :
    StockLazyTerminal.prepare h = none := by
  unfold StockLazyTerminal.prepare
  split <;> simp_all [requiresRecipe]

theorem routeNoLeaf {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (rule : requiresRecipe h.source.cursor.proof = true) : Leaf.prepare h = none := by
  have denied : asRule h.source.cursor.proof = none := by
    cases p : h.source.cursor.proof <;> simp_all [requiresRecipe,asRule]
  have reserve : reserveAt R h.source.path h.source.cursor h.source.header = none := by
    simp [reserveAt,denied]
  unfold Leaf.prepare
  split <;> simp_all

theorem selectedHead {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F)
    (rule : requiresRecipe h.source.cursor.proof = true) (i : Instr (Code R k) k F)
    (found : selectPlan h = some (.rule i)) : originalHead hk h = .rule i := by
  have noT := routeNoTerminal h rule
  have noL := routeNoLeaf h rule
  unfold originalHead
  split <;> simp_all [requiresRecipe]

theorem selectedGo {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (h : Handle R k F)
    (g : Env (Code R k) k C F) (rule : requiresRecipe h.source.cursor.proof = true)
    (i : Instr (Code R k) k F) (found : selectPlan h = some (.rule i)) :
    next hk (.exec (.authored h) g) = .act (.go (exec i g)) := by
  have hd : revealHead hk (.authored h) = .rule i := selectedHead hk h rule i found
  simp only [next,hd]

#print axioms selectedGo
end StockLazyUnifiedFront
