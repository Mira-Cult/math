import GuardedSequentEditor.Occurrence.Envelope

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourceScopedRoute
open Z3Source
open StockTheoryLeafEnvelope (Root Cursor seek move moveWith)

def child : Pf → Nat → Option (Option SortTy × Pf)
  | .wkL _ p,0 | .wkR _ p,0 | .ctrL p,0 | .ctrR p,0 | .unfocusL _ p,0 | .unfocusR _ p,0
  | .negL p,0 | .negR p,0 | .impR p,0 | .andL1 _ p,0 | .andL2 _ p,0
  | .orR1 _ p,0 | .orR2 _ p,0 | .allL _ _ _ p,0 | .exR _ _ _ p,0 => some (none,p)
  | .allR s _ _ p,0 | .exL s _ _ p,0 => some (some s,p)
  | .cut _ l _,0 | .impL l _,0 | .andR l _,0 | .orL l _,0 => some (none,l)
  | .cut _ _ r,1 | .impL _ r,1 | .andR _ r,1 | .orL _ r,1 => some (none,r)
  | _,_ => none

def scopedChild (old : Ctx × Pf) (arm : Nat) : Option (Ctx × Pf) :=
  (child old.2 arm).map (fun res => (res.1.elim old.1 old.1.push,res.2))

def stateOf (c : Cursor) : Ctx × Pf := (c.ctx,c.proof)

theorem moveWithScoped {c d : Cursor} {arm : Nat} {cached : Unit → Option Seq}
    (h : moveWith cached c arm=some d) :
    scopedChild (stateOf c) arm=some (stateOf d) := by
  rcases c with ⟨ctx,src,dst,p,b⟩
  cases e : cached () <;> cases p <;> cases arm with
  | zero =>
    simp [moveWith,e] at h <;> subst d <;> rfl
  | succ arm =>
    cases arm <;> simp [moveWith] at h <;> subst d <;> rfl

theorem moveScoped {c d : Cursor} {arm : Nat} (h : move c arm=some d) :
    scopedChild (stateOf c) arm=some (stateOf d) := moveWithScoped h

theorem pathScoped (p : Site) (c d : Cursor) (h : List.foldlM move c p=some d) :
    List.foldlM scopedChild (stateOf c) p=some (stateOf d) := by
  induction p generalizing c with
  | nil => cases h; rfl
  | cons a p ih =>
    cases e : move c a with
    | none => simp [List.foldlM,e] at h
    | some n =>
      have rest : List.foldlM move n p=some d := by simpa [List.foldlM,e] using h
      have step := moveScoped e
      simpa [List.foldlM,step] using ih n rest

def lookupScope (R : Root) (path : Site) : Option (Ctx × Pf) :=
  List.foldlM scopedChild (R.context,R.original) path

/-- The exact source context at a checked original route can be computed
from the authored syntax and binder pushes alone; no signed tree or
term-level realization participates. -/
theorem lookupExact {R : Root} {p : Site} {c : Cursor} (entry : seek R p=some c) :
    lookupScope R p=some (c.ctx,c.proof) := by
  unfold seek at entry
  cases e : infer R.context R.original with
  | none => simp [e] at entry
  | some q =>
    let z : Cursor := ⟨R.context,[],[],R.original,[]⟩
    have got : List.foldlM move z p=some c := by
      rw [e] at entry
      exact entry
    exact pathScoped p z c got

#print axioms lookupExact
#print axioms moveWithScoped
end StockIndexedSourceScopedRoute
