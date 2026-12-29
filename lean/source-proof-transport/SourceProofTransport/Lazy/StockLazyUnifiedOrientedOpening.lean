import SourceProofTransport.Lazy.StockLazyUnifiedNominalSupport

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Algebra Objects Stack eval visible pullNames tag)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Same code-indexed family profile, parameterized by the actual
logical algebra. In the unified induction this is orientedAlgebra:
the test for Not/And of an opened instance is literally the same
test consumed by the subsequent physical Not/And sleeves. -/
def familyAt (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) (s : Nat) (a : E) : ActualInstances R k s where
  candidate mark := (eval M ρ σ (E.plug (tag s mark) 0 a)).2
  authorized t mark := tag s mark = t
  exactTag := fun _ _ e => e

def AuthoredBodyAt (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) {s n : Nat} {C F : Frame} {a : E} {r : Role}
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (P : Code R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
    (q : CCell R k D (neg (E.plug t 0 a))),
      CrossNeg (hk:=hk) (eval M (pullNames M ρ [StockScopeReady.Binding.actual n t ht]) σ
        (E.plug (.p s n) 0 a)).2 q →
        accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

theorem family_at {s n : Nat} {C F : Frame} {a : E} {r : Role}
    (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (P : Code R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (ownedBody : AuthoredBodyAt (hk:=hk) M ρ σ hf ha P g) :
    CrossPos (hk:=hk) (selectedAlls (hk:=hk) (familyAt M ρ σ s a)) (.family hf ha P g) := by
  apply selected_generated_family
  intro D w t ht d tagQ q accepted
  have tOK := OK.ofCheck ht
  have opened := congrArg Prod.snd ((ScopedSem.selected_nominal_body (M:=M) sorts body ha ht σ).trans
    (ScopedSem.instanceAt sorts body tOK).symm)
  change tag s d = t at tagQ
  change CrossNeg (hk:=hk) (eval M ρ σ (E.plug (tag s d) 0 a)).2 q at accepted
  rw [tagQ] at accepted
  apply ownedBody w ht q
  rw [opened]
  exact accepted

theorem use_at {s : Nat} {C : Frame} {a t : E}
    (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (ht : t.kind k [] = some (.obj s))
    (p : CCell R k C (pos (E.all s a)))
    (fromPort : CrossPos (hk:=hk) (selectedAlls (hk:=hk) (familyAt M ρ σ s a)) p) :
    CrossPos (hk:=hk) (eval M ρ σ (E.plug t 0 a)).2 (.specOut t ht p) := by
  have q : CrossPos (hk:=hk) ((familyAt M ρ σ s a).candidate (markedSyntax R k s t)) (.specOut t ht p) :=
    selected_spec _ ht _ (marked_syntax_tag R k s t) p fromPort
  simp only [familyAt,marked_syntax_tag] at q
  exact @q

theorem fresh_at {s n : Nat} {C F : Frame} {a : E} {r l : Role}
    (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (formula : OK k [s] a .fm)
    (code : Code R k F) (read : Read F r (neg (E.all s a)))
    (hf : bound (bracket F) ≤ n)
    (P : Code R k (⟨l,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (actual : revealHead hk code = .rule (.fresh s a n l read hf P))
    (agree : Included (selectedAlls (hk:=hk) (familyAt M ρ σ s a)) (world.read read).candidate)
    (child : AuthoredBodyAt (hk:=hk) M ρ σ hf (room read.mem hf) P g) :
    accessible hk (.exec code g) := by
  let d : Occurrence (.family hf (room read.mem hf) P g) hk :=
    ⟨_,family_at M ρ σ sorts formula hf _ P g child⟩
  apply accessible_go hk (y:=samePlay (.family hf (room read.mem hf) P g) (g.read read))
  · rw [next,actual]; rfl
  · exact oriented_play d (world.read read) agree (.nil _)

theorem specialized_all_split (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (s : Z3Source.SortTy) (matrix t : E) :
    let M := orientedAlgebra R k hk
    (eval M ρ σ (E.plug t 0 (StockNominalShells.allBody s matrix))).2 =
      crossNot (hk:=hk) (crossAnd (hk:=hk) (eval M ρ σ (StockNominalShells.G s t)).2
        (crossNot (hk:=hk) (eval M ρ σ (StockNominalShells.B matrix t)).2)) := by
  have e : E.plug t 0 (StockNominalShells.allBody s matrix) =
    .neg (.conj (StockNominalShells.G s t) (.neg (StockNominalShells.B matrix t))) := by
    simp [StockNominalShells.allBody,StockNominalShells.G,StockNominalShells.B,E.arr,E.plug]
  rw [e]
  rfl

theorem specialized_ex_split (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (s : Z3Source.SortTy) (matrix t : E) :
    let M := orientedAlgebra R k hk
    (eval M ρ σ (E.plug t 0 (.neg (StockNominalShells.exBody s matrix)))).2 =
      crossNot (hk:=hk) (crossAnd (hk:=hk) (eval M ρ σ (StockNominalShells.G s t)).2
        (eval M ρ σ (StockNominalShells.B matrix t)).2) := by
  have e : E.plug t 0 (.neg (StockNominalShells.exBody s matrix)) =
    .neg (.conj (StockNominalShells.G s t) (StockNominalShells.B matrix t)) := by
    simp [StockNominalShells.exBody,StockNominalShells.G,StockNominalShells.B,E.plug]
  rw [e]
  rfl

#print axioms family_at
#print axioms specialized_all_split
#print axioms specialized_ex_split
end StockLazyUnifiedFront.ScopeCredit

