import SourceProofTransport.Lazy.StockLazyUnified
import SourceProofTransport.Lazy.StockLazyUnifiedBad

set_option warningAsError true

namespace StockLazyUnifiedMode
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyUnified

abbrev CertifiedValue (R : Root) (k : Nat) (C : Frame) {m : Signed}
    (v : StockReadyAll.Value k C m) :=
  {r : StockLazyRun.Value R k C m // ∀ o : StockLazyRun.Realization R k, r.eager o = v}

def narrowValue {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (v : StockReadyAll.Value k C m) : Option (CertifiedValue R k C v) :=
  match v with
  | .neutral q => some ⟨StockLazyRun.neutral q,by intro o; cases m <;> rfl⟩
  | .castN (.nil _) (.neutral q) => some ⟨.negative (.returned q),fun _ => rfl⟩
  | _ => none

abbrev Certified (R : Root) (k : Nat) (C F : Frame) (g : StockReadyAll.Env k C F) :=
  {r : StockLazyRun.Env R k C F // ∀ o : StockLazyRun.Realization R k, r.eager o = g}

/-- Pure exact pass of existing captures. No child material is inspected,
no delayed value is guessed, and no arbitrary Ready Env is injected. -/
def narrow {R : Root} {k : Nat} {C F : Frame}
    (g : StockReadyAll.Env k C F) : Option (Certified R k C F g) :=
  match g with
  | .nil => some ⟨.nil,fun _ => rfl⟩
  | .cons v g => do
    let q ← narrowValue v
    let rest ← narrow g
    pure ⟨.cons q.1 rest.1,fun o => by
      change StockReadyAll.Env.cons (q.1.eager o) (rest.1.eager o) = _
      rw [q.2 o,rest.2 o]⟩

theorem narrowRead {R : Root} {k : Nat} {C F : Frame} {m : Signed} {r : Role}
    (g : StockReadyAll.Env k C F) (q : Certified R k C F g) (p : Read F r m)
    (o : StockLazyRun.Realization R k) :
    (q.1.read p).eager o = g.read p := by
  rw [StockLazyRun.Env.eager_read,q.2 o]

theorem noNegOutBypass {R : Root} {k : Nat} {C : Frame} {a : E}
    (w : StockReadyAll.Value k C (pos (.neg a))) :
    (narrowValue (R:=R) (.negOut w)).isNone = true := rfl

def prefersEarlier : Head → Bool
  | .cut | .allR => true
  | _ => false

/-- A source-compatible Ready capture may run the existing Cut or AllR
exact dispatcher. In every other case this is the old common dispatcher;
an incompatible capture stays held in its established mode. -/
def next {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (j : StockLazyUnified.Cmd R k C) : Action R k C :=
  match j with
  | .source h g =>
    if (classify h.source.cursor.proof).any prefersEarlier then
      match narrow g with
      | some q => StockLazyUnified.next hk (.prior (.source h q.1))
      | none => StockLazyUnified.next hk j
    else StockLazyUnified.next hk j
  | _ => StockLazyUnified.next hk j

theorem nextReadyExact {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (hk : 1 < k) (g : StockReadyAll.Env k C F) (q : Certified R k C F g)
    (preferred : (classify u.source.cursor.proof).any prefersEarlier = true) (checked : narrow g = some q) :
    next hk (.source u g) = StockLazyUnified.next hk (.prior (.source u q.1)) := by
  simp only [next,preferred,ite_true,checked]

theorem heldKeepsOriginal {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (hk : 1 < k) (g : StockReadyAll.Env k C F) (rejected : narrow (R:=R) g = none) :
    next hk (.source u g) = StockLazyUnified.next hk (.source u g) := by
  simp [next,rejected]

def nextBad {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (j : StockLazyUnified.Cmd R k C) (q : StockArithmeticTerminal.badRoof (bracket C) = true) :
    StockLazyUnifiedBad.Next R k :=
  StockLazyUnifiedBad.choose (next hk j) q

#print axioms narrowRead
#print axioms heldKeepsOriginal
end StockLazyUnifiedMode
