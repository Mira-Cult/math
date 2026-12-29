import SourceProofTransport.Lazy.StockLazyUnifiedRightFirstCustody

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockScopeReady (Binding)
open StockReadyMath (Zig rootBeta)

theorem nominal_is_actual {k s n m : Nat}
    (h : (E.p s m).kind k [] = some (.obj s)) :
    Binding.nominal k s n m = Binding.actual n (.p s m) h := rfl

/-- Fresh and same-name Spec use the same *typed code transport*,
not just one equal formula or an equality of a later answer. -/
theorem rebase_eq_specialize {R : Root} {k : Nat} {F : Frame} {s old m : Nat}
    {a : E} {r : Role} (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (ht : (E.p s m).kind k [] = some (.obj s)) :
    (sourceScopes R k).rebase P hf ha m = (sourceScopes R k).specialize P hf ha ht := rfl

theorem actual_fresh_family {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a : E} {r z : Role} (hk : 1 < k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (q : Read C z (neg (E.all s a))) :
    let n := bound (bracket C)
    let key := newRole C z 0
    let row : Row := ⟨key,neg (E.plug (.p s n) 0 a)⟩
    next hk (.play (.family hf ha P g) (.neutral q) (.nil (E.all s a))) =
      .act (.fresh s a n key q (Nat.le_refl _)
        (.exec ((sourceScopes R k).rebase P hf ha n)
          (.cons (.neutral ⟨0,rfl⟩) (g.lift row)))) := rfl

theorem actual_neutral_request {R : Root} {k : Nat} {C : Frame} {s : Nat}
    {a t : E} {r : Role} (hk : 1 < k) (h : Read C r (pos (E.all s a)))
    (ht : t.kind k [] = some (.obj s))
    (q : Cell (Code R k) k C (neg (E.plug t 0 a))) :
    let key := newRole C r 0
    let row : Row := ⟨key,pos (E.plug t 0 a)⟩
    next hk (.play (.neutral h) (.request t ht q) (.nil (E.all s a))) =
      .act (.allT s a t key h ht
         (.play (.neutral ⟨0,rfl⟩) (q.lift row) (.nil (E.plug t 0 a)))) := rfl

theorem actual_any_project {R : Root} {k : Nat} {C : Frame} {s : Nat}
    {a t b : E} {n : Nat} (hk : 1 < k) (ht : t.kind k [] = some (.obj s))
    (P : Cell (Code R k) k C (pos (E.all s a)))
    (q : Cell (Code R k) k C (neg b)) (z : Zig rootBeta (E.plug t 0 a) b n) :
    next hk (.play (.specOut t ht P) q z) =
      .act (.go (.play P (.request t ht (receivedNeg q z)) (.nil (E.all s a)))) := rfl

/-- Selected fresh nominal and the actual instance callback agree on
the original body and its full lifted capture, not the consumer's. -/
theorem uniform_family_covers_fresh {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a : E} {r z : Role} (hk : 1 < k)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (q : Read C z (neg (E.all s a)))
    (ht : (E.p s (bound (bracket C))).kind k [] = some (.obj s)) :
    let n := bound (bracket C)
    let key := newRole C z 0
    let row : Row := ⟨key,neg (E.plug (.p s n) 0 a)⟩
    next hk (.play (.family hf ha P g) (.neutral q) (.nil (E.all s a))) =
      .act (.fresh s a n key q (Nat.le_refl _)
        (.exec ((sourceScopes R k).specialize P hf ha ht)
          (.cons (.neutral ⟨0,rfl⟩) (g.lift row)))) := rfl

#print axioms rebase_eq_specialize
#print axioms actual_neutral_request
#print axioms actual_any_project
#print axioms uniform_family_covers_fresh
end StockLazyUnifiedFront.ScopeCredit

