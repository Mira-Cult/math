import SourceProofTransport.Lazy.StockLazyUnifiedFront

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockScopeReady (Binding)

/-- Immutable lexical quote inventories authored source locations. A
paint/cast wrapper preserves it. This inventory is not a live grant. -/
structure Seed where
  path : List Nat
  depth : Nat
  deriving DecidableEq

def seedOf {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) : Seed :=
  ⟨h.source.path,StockLogicalBase.sourceHeight h.source.cursor.proof⟩

/-- Only actual underlying source handles can supply this certificate.
No attribution is made for a previously prepared arbitrary Ready tree. -/
def origin {R : Root} {k : Nat} {F : Frame} : Code R k F → Option Seed
  | .authored p => some (seedOf p)
  | .view p => some (seedOf p.h)
  | .sleeve _ p => origin p
  | .guard p => some (seedOf p.owner)
  | .paint _ p => origin p
  | .cast _ p => origin p
  | .ready _ | .recipe _ | .fork .. => none

theorem origin_specialize {R : Root} {k : Nat} {F : Frame} {s old : Nat}
    {a t : E} {r : Role} (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old) (ht : t.kind k [] = some (.obj s)) :
    origin ((sourceScopes R k).specialize P hf ha ht) = origin P := rfl

theorem origin_rebase {R : Root} {k : Nat} {F : Frame} {s old : Nat}
    {a : E} {r : Role} (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old) (new : Nat) :
    origin ((sourceScopes R k).rebase P hf ha new) = origin P := rfl

theorem selected_family {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a t : E} {r : Role} (hk : 1 < k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (ht : t.kind k [] = some (.obj s))
    (q : Cell (Code R k) k C (neg (E.plug t 0 a))) :
    next hk (.play (.family hf ha P g) (.request t ht q) (.nil (E.all s a))) =
      .act (.go (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q g))) := rfl

theorem selected_project {R : Root} {k : Nat} {C : Frame} {s : Nat}
    {a t : E} {r : Role} (hk : 1 < k) (ht : t.kind k [] = some (.obj s))
    (P : Cell (Code R k) k C (pos (.all s a))) (q : Read C r (neg (E.plug t 0 a))) :
    next hk (.play (.specOut t ht P) (.neutral q) (.nil (E.plug t 0 a))) =
      .act (.go (.play P (.request t ht (.castN (.nil (E.plug t 0 a)) (.neutral q)))
        (.nil (E.all s a)))) := rfl

/-- No equality of erased values creates a continuation. The actual
typed command uses the original family, current selected witness, and
the exact former negative cell in its new zero slot, plus *all* g. -/
theorem actual_scoped_source_entry {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a t : E} {r z : Role} (hk : 1 < k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (ht : t.kind k [] = some (.obj s))
    (q : Read C z (neg (E.plug t 0 a))) (l : Seed) (h : origin P = some l) :
    let family : Cell (Code R k) k C (pos (.all s a)) := .family hf ha P g
    let actual := Cell.castN (.nil (E.plug t 0 a)) (.neutral q)
    let start := Cmd.play (.specOut t ht family) (.neutral q) (.nil (E.plug t 0 a))
    let requested := Cmd.play family (.request t ht actual) (.nil (E.all s a))
    let body := (sourceScopes R k).specialize P hf ha ht
    next hk start = .act (.go requested) ∧
      next hk requested = .act (.go (.exec body (.cons actual g))) ∧
      origin body = some l := by
  exact ⟨selected_project hk ht _ q,selected_family hk hf ha P g ht _,h⟩

/-- A scope-only phase indexes exactly the finite two enclosing Go's,
not the work of the entered body or the audit cost of a witness term. -/
inductive Stage where
  | projected | requested | entered

def Stage.phase : Stage → Nat
  | .projected => 2
  | .requested => 1
  | .entered => 0

inductive Stage.Edge : Stage → Stage → Prop where
  | request : Edge .requested .projected
  | enter : Edge .entered .requested

theorem Stage.Edge.pays {p q : Stage} (h : Edge p q) : p.phase < q.phase := by
  cases h <;> decide

/-- The source-derived origin can be discharged by the authored
constructor itself, without guessing or rechecking an equal formula. -/
theorem authored_projection_quote {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a t : E} {r z : Role} (hk : 1 < k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Handle R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (ht : t.kind k [] = some (.obj s))
    (q : Read C z (neg (E.plug t 0 a))) :
    let code := Code.authored P
    let family : Cell (Code R k) k C (pos (.all s a)) := .family hf ha code g
    let actual := Cell.castN (.nil (E.plug t 0 a)) (.neutral q)
    let requested := Cmd.play family (.request t ht actual) (.nil (E.all s a))
    let body := (sourceScopes R k).specialize code hf ha ht
    next hk (Cmd.play (.specOut t ht family) (.neutral q) (.nil (E.plug t 0 a))) =
      .act (.go requested) ∧ Stage.requested.phase < Stage.projected.phase ∧
    next hk requested = .act (.go (.exec body (.cons actual g))) ∧
      Stage.entered.phase < Stage.requested.phase ∧ origin body = some (seedOf P) := by
  obtain ⟨proj,enter,kept⟩ := actual_scoped_source_entry hk hf ha (.authored P) g ht q (seedOf P) rfl
  exact ⟨proj,Stage.Edge.request.pays,enter,Stage.Edge.enter.pays,kept⟩

#print axioms authored_projection_quote
#print axioms origin_specialize
#print axioms actual_scoped_source_entry
#print axioms Stage.Edge.pays
end StockLazyUnifiedFront.ScopeCredit

