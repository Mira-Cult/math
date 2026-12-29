import SourceProofTransport.Lazy.StockLazyUnifiedFamilyRelations

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)

theorem W.rev_rev {a b : E} (p : W a b) : p.rev.rev = p := by
  rcases p with ⟨_,p⟩
  induction p with
  | nil => rfl
  | forth e p ih =>
    change ((W.forward e (W.pack p)).rev).rev = W.forward e (W.pack p)
    rw [W.rev_forward,W.rev_cat]
    change (W.forward e (W.id _)).cat (W.pack p).rev.rev = _
    have ee : (W.pack p).rev.rev = W.pack p := ih
    rw [ee]
    rfl
  | back e p ih =>
    change ((W.backward e (W.pack p)).rev).rev = W.backward e (W.pack p)
    rw [W.rev_backward,W.rev_cat]
    change (W.backward e (W.id _)).cat (W.pack p).rev.rev = _
    have ee : (W.pack p).rev.rev = W.pack p := ih
    rw [ee]
    rfl

def reattach {R : Root} {k : Nat} {C : Frame} {a : E}
    (v : View (NHead (Code R k) k C) a) : CCell R k C (neg a) :=
  .castN v.path v.head.value

theorem received_diagonal {R : Root} {k : Nat} {C : Frame} {a : E}
    (q : CCell R k C (neg a)) : receivedNeg q (.nil a) = reattach (signedView q) := by
  let v := signedView q
  let path : W v.base a := W.pack v.path
  have eq : (((W.id a).cat (W.id a)).cat path.rev).rev = path := path.rev_rev
  exact congrArg (fun (w : W v.base a) => Cell.castN w.2 v.head.value) eq

theorem view_reattach {R : Root} {k : Nat} {C : Frame} {a : E}
    (v : View (NHead (Code R k) k C) a) : signedView (reattach v) = v := by
  rcases v with ⟨b,n,z,h⟩
  cases h with
  | neutral => rfl
  | negOut => rfl
  | core h => cases h <;> rfl

/-- Stronger than preservation of a denotational equality.  The
administrative detach/reattach at the actual call, on a diagonal
port, gives precisely the same next command for every typed opponent
and connecting beta path. -/
theorem received_diagonal_next {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (hk : 1 < k) (p : CCell R k C (pos a)) (q : CCell R k C (neg b))
    (z : Zig rootBeta a b n) :
    next hk (.play p (receivedNeg q (.nil b)) z) = next hk (.play p q z) := by
  rw [received_diagonal]
  let l := signedView p
  let f := fun (v : View (NHead (Code R k) k C) b) =>
    Result.act (R:=R) (heads (sourceScopes R k) l.head v.head
      (StockReadyAll.appendZig (StockReadyAll.appendZig l.path z) (StockReadyAll.reverseZig v.path)))
  change f (signedView (reattach (signedView q))) = f (signedView q)
  exact congrArg f (view_reattach (signedView q))

variable {R : Root} {k : Nat} {hk : 1 < k} {M : OrderedPole R k hk}
  {s : Nat} {a : E}

/-- Actual source-compiled Gen/Fresh head. The input negative recipe
comes from the precise ordered Read, not a table keyed by its sign. -/
theorem fresh_head_fund {C F : Frame} {n : Nat} {r z : Role}
    (X : InstanceTests M s a) (code : Code R k F)
    (h : Read F r (neg (E.all s a))) (hf : bound (bracket F) ≤ n)
    (P : Code R k (⟨z,neg (E.plug (.p s n) 0 a)⟩::F))
    (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.fresh s a n z h hf P))
    (sourceReceiver : ForallNeg X (g.read h))
    (child : FamilyBody X hf (room h.mem hf) P g) :
    M.Accepts (.exec code g) := by
  apply M.go (y:=samePlay (.family hf (room h.mem hf) P g) (g.read h))
  · rw [next,actual]
    rfl
  · exact (generalize_test (.family hf (room h.mem hf) P g child)) (.id _) _ sourceReceiver

/-- Actual source-compiled specialization head.  The child receives
the genuinely selected operator at its own old slot, under the
correct typed projection, for arbitrary lawful future frames. -/
theorem allT_head_fund {C F : Frame} {t : E} {r z : Role}
    (X : InstanceTests M s a) (code : Code R k F)
    (h : Read F r (pos (E.all s a))) (ht : t.kind k [] = some (.obj s))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F))
    (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.allT s a t z h ht P))
    (sourceSupplier : ForallPos X (g.read h))
    (child :
      (∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg (E.plug t 0 a))),
        X.negative q → M.Accepts (samePlay (w.cell (.specOut t ht (g.read h))) q)) →
      M.Accepts (.exec P (.cons (.specOut t ht (g.read h)) g))) :
    M.Accepts (.exec code g) := by
  apply M.go (y:=.exec P (.cons (.specOut t ht (g.read h)) g))
  · rw [next,actual]
    rfl
  · exact child (specialize_hereditary X ht _ sourceSupplier)

#print axioms received_diagonal_next
#print axioms fresh_head_fund
#print axioms allT_head_fund
end StockLazyUnifiedFront.ScopeCredit

