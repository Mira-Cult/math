import SourceProofTransport.Lazy.StockLazyUnifiedActualBadPole
import SourceProofTransport.Lazy.StockLazyUnifiedAdminBlock
import SourceProofTransport.Lazy.StockLazyUnifiedDebtBreakdown

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badRoof)
open StockLazyUnifiedAdminDebt

/-- An actual possible reset trace in the term-level machine; no Bad
assumption is needed for these two precise transitions themselves. -/
structure ModalReset {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (start request body : CCmd R k C) where
  chooses : next hk start = .act (.go request)
  enters : next hk request = .act (.go body)
  quietBefore : ¬ StockLazyUnifiedAdminDebt.enters start
  quietAfter : ¬ StockLazyUnifiedAdminDebt.enters request
  bodyEntry : StockLazyUnifiedAdminDebt.enters body
  oneLocalDebit : command start = command request+1

theorem modal_reset {R : Root} {k : Nat} {C F : Frame} {s old : Nat} {a t : E} {r : Role}
    (hk : 1 < k) (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (ht : t.kind k [] = some (.obj s))
    (q : CCell R k C (neg (E.plug t 0 a))) :
    let family : CCell R k C (pos (E.all s a)) := .family hf ha P g
    let actual := receivedNeg q (.nil (E.plug t 0 a))
    ModalReset hk
      (samePlay (.specOut t ht family) q)
      (samePlay family (.request t ht actual))
      (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons actual g)) := by
  refine ⟨actual_any_project hk ht _ q (.nil _),selected_family hk hf ha P g ht _,
    id,id,True.intro,?_⟩
  simp only [samePlay,command,play,cell,receivedNeg]
  rw [negativeView]
  omega

/-- The exactly two real selected microsteps form Class's original
first-Exec macro, on an inhabited typed prefix, not a rebuilt endpoint. -/
theorem ModalReset.block {R : Root} {k : Nat} {C : Frame} {hk : 1 < k}
    {x r y : CCmd R k C} (reset : ModalReset hk x r y) (old : badRoof (bracket C) = true) :
    Block hk x old 2 y old := by
  have fst : nextBad hk x old = .step C r old := by
    simp only [nextBad,reset.chooses,Action.badSuccessor]
  have snd : nextBad hk r old = .step C y old := by
    simp only [nextBad,reset.enters,Action.badSuccessor]
  exact .step reset.quietBefore fst (.step reset.quietAfter snd (.stop reset.bodyEntry))

/-- Reset funding from the scoped *original authored child* contract:
the body is named before any particular q, and the actual q is
instantiated at its one real receiver. No accessibility of arbitrary
configurations or family chosen from erased observations is required. -/
theorem original_modal_reset_funded {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a t : E} {r : Role} (hk : 1 < k) (X : InstanceTests (badOrderedPole R k hk) s a)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Handle R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (ht : t.kind k [] = some (.obj s))
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : X.negative q)
    (bodyIH : FamilyBody X hf ha (.authored P) g) :
    let family : CCell R k C (pos (E.all s a)) := .family hf ha (.authored P) g
    let x := samePlay (.specOut t ht family) q
    let actual := receivedNeg q (.nil (E.plug t 0 a))
    let body := (sourceScopes R k).specialize (.authored P) hf ha ht
    let y : CCmd R k C := .exec body (.cons actual g)
    (∀ old : badRoof (bracket C) = true, Block hk x old 2 y old) ∧
      origin body = some (seedOf P) ∧ accessible hk y ∧ accessible hk x := by
  let reset := modal_reset hk hf ha (.authored P) g ht q
  have child := bodyIH (.id _) ht _ (X.receive hq)
  exact ⟨reset.block,rfl,child,
    accessible_go hk reset.chooses (accessible_go hk reset.enters child)⟩

#print axioms modal_reset
#print axioms ModalReset.block
#print axioms original_modal_reset_funded
end StockLazyUnifiedFront.ScopeCredit

