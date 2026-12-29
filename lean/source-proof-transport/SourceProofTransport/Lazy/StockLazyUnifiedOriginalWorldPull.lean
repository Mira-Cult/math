import SourceProofTransport.Lazy.StockLazyUnifiedCompiledPivot

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Genuine source view handoff with exactly its compiler-selected
ordered ThinMap. A pulled child receives the prior captured cells via
the source-authored map, not a reconstructed formula table. -/
theorem actual_view_world {C F : Frame} (v : View R k F) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g)
    (child : OccurrenceEnv hk (g.pull v.pull) →
      accessible hk (.exec (.authored v.h) (g.pull v.pull))) :
    accessible hk (.exec (.view v) g) :=
  accessible_go hk rfl (child (world.pull v.pull))

theorem actual_thin_world {C F D : Frame} (code : Code R k F) (map : ThinMap F D)
    (nextCode : Code R k D) (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (actual : revealHead hk code = .rule (.thin map nextCode))
    (child : OccurrenceEnv hk (g.pull map) → accessible hk (.exec nextCode (g.pull map))) :
    accessible hk (.exec code g) :=
  actual_thin_fund code g map nextCode actual (child (world.pull map))

/-- Structural original Cut case including the two genuine authored
premises after the exact View pulls. Both premises can state their IH
using an input occurrence read before the pull, so the compiled pivot
contract is not reconstructed from the child's result formula. -/
theorem original_cut_premises_fund {C F : Frame} {a : E} {l r : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (source : Handle R k F) (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨r,pos a⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (wf : a.kind k [] = some .fm)
    (compiled : originalHead hk source = .rule (.cut a l r wf (.view L) (.view T)))
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a))
      (d : Occurrence q hk), d.candidate = (compilePivot (hk:=hk) ρ σ sorts a).producer →
      let boundEnv := Env.cons (r:=⟨l,neg a⟩) q (w.env g)
      OccurrenceEnv hk (boundEnv.pull L.pull) →
      accessible hk (.exec (.authored L.h) (boundEnv.pull L.pull)))
    (right : ∀ (o : Occurrence (.clos (.view L) g) hk),
      o.candidate = (compilePivot (hk:=hk) ρ σ sorts a).consumer →
      let boundEnv := Env.cons (r:=⟨r,pos a⟩) (.clos (.view L) g) g
      OccurrenceEnv hk (boundEnv.pull T.pull) →
      accessible hk (.exec (.authored T.h) (boundEnv.pull T.pull))) :
    accessible hk (.exec (.authored source) g) := by
  apply actual_compiled_pivot ρ σ sorts source L T g world wf compiled
  · intro D w q d linked inherited
    exact actual_view_world L _ inherited (left w q d linked)
  · intro o linked inherited
    exact actual_view_world T _ inherited (right o linked)

/-- Original ordered AndR uses independent generated child Views.
Neither child borrows the other's realized argument or occurrence. -/
theorem original_and_premises_fund {C F : Frame} {a b : E} {l r slot : Role}
    (source : Handle R k F) (read : Read F slot (neg (.conj a b)))
    (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨r,neg b⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (compiled : originalHead hk source = .rule (.andF a b l r read (.view L) (.view T)))
    (X Y : CoreTests R k)
    (exactNegative : Included (crossAnd (hk:=hk) X Y) (world.read read).candidate)
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a))
      (d : Occurrence q hk), d.candidate = X →
      let boundEnv := Env.cons (r:=⟨l,neg a⟩) q (w.env g)
      OccurrenceEnv hk (boundEnv.pull L.pull) →
      accessible hk (.exec (.authored L.h) (boundEnv.pull L.pull)))
    (right : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg b))
      (d : Occurrence q hk), d.candidate = Y →
      let boundEnv := Env.cons (r:=⟨r,neg b⟩) q (w.env g)
      OccurrenceEnv hk (boundEnv.pull T.pull) →
      accessible hk (.exec (.authored T.h) (boundEnv.pull T.pull))) :
    accessible hk (.exec (.authored source) g) := by
  apply world_andF X Y (.authored source) read (.view L) (.view T) g world compiled exactNegative
  · intro D w q d linked inherited
    exact actual_view_world L _ inherited (left w q d linked)
  · intro D w q d linked inherited
    exact actual_view_world T _ inherited (right w q d linked)

#print axioms original_cut_premises_fund
#print axioms original_and_premises_fund
end StockLazyUnifiedFront.ScopeCredit

