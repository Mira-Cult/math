import SourceProofTransport.Lazy.StockLazyUnifiedPaintedWitness
import SourceProofTransport.Lazy.StockLazyUnifiedRecipeCustody

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyLogicalPlan (Walk PaidHop SealedHead Route Children makeRows prepare)
open StockCanonicalArc (Hop Wanted)

variable {R : Root} {k : Nat} {hk : 1 < k}

inductive SleeveChain (R : Root) (k : Nat) (site : Site) :
    {n : Nat} → {F D : Frame} → (hs : List Hop) →
      (Walk k site n F hs D) → Code R k F → Code R k D → Type where
  | done {n : Nat} {F : Frame} (tail : Code R k F) : SleeveChain R k site [] (.done (n:=n)) tail tail
  | more {n : Nat} {F D : Frame} {h : Hop} {hs : List Hop}
      {p : PaidHop k site n F h}
      {path : Walk k site (n+1) (makeRows site F n (StockLazyLogicalPlan.Op.added h.op)++F) hs D}
      {code : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added h.op)++F)}
      {tail : Code R k D} (s : Sleeve k F (makeRows site F n (StockLazyLogicalPlan.Op.added h.op)++F))
      (selected : sleeve p = some s) (rest : SleeveChain R k site hs path code tail) :
      SleeveChain R k site (h::hs) (.more p path) (.sleeve s code) tail

theorem exact_unary_chain {site : Site} {n : Nat} {F D : Frame} {hs : List Hop}
    (w : Walk k site n F hs D) (p : Code R k F) (tail : Code R k D) (h : unary w tail = some p) :
    Nonempty (SleeveChain R k site hs w p tail) := by
  induction w with
  | done =>
    cases Option.some.inj h
    exact ⟨.done _⟩
  | more first more ih =>
    cases s : sleeve first with
    | none => simp [unary,s,Option.bind_eq_bind] at h
    | some s0 =>
      cases u : unary more tail with
      | none => simp [unary,s,u,Option.bind_eq_bind] at h
      | some body =>
        have e : some (Code.sleeve s0 body) = some p := by
          simpa [unary,s,u,Option.bind_eq_bind] using h
        cases Option.some.inj e
        obtain ⟨rest⟩ := ih _ tail u
        exact ⟨.more s0 s rest⟩

/-- A merely equal-signed receiver cannot substitute for the stored
slot in the already emitted chain, even under any legal mount. -/
theorem first_chain_slot {site : Site} {n : Nat} {F D A : Frame} {h : Hop} {hs : List Hop}
    {path : Walk k site n F (h::hs) D} {p : Code R k F} {tail : Code R k D}
    (chain : SleeveChain R k site (h::hs) path p tail) (m : Mount k F A) :
    headSlot (revealHead hk (m.install p)) = h.principal := by
  cases chain with
  | more s exact _ => exact mounted_sleeve_slot _ s rfl exact _ m

def eigenWord (u : Handle R k F) (s : SortTy) (a : Fm) (isAll : Bool) : List Hop :=
  let slot := StockLogicalBase.physical u.source.cursor.ctx u.source.header 0
    (.old (if isAll then .right else .left) 0)
  let matrix := form (RichGentzen.enter (StockLazyLogicalPlan.scopeFrame u.source.cursor).names s) a
  let base := StockNominalShells.bracket (StockLazyLogicalPlan.scopeFrame u.source.cursor).names
    u.source.cursor.ctx u.source.header
  if isAll then
    let old := bound base
    let t := E.p s.level old
    let B := StockNominalShells.B matrix t
    let G := StockNominalShells.G s t
    let K := E.conj G (.neg B)
    [⟨.fresh s.level (StockNominalShells.allBody s matrix) old,some slot⟩,
      ⟨.notF K,some 0⟩,⟨.andT G (.neg B),some 0⟩,⟨.notT B,some 1⟩]
  else
    let U := E.all s.level (.neg (StockNominalShells.exBody s matrix))
    let old := bound (neg U :: base)
    let t := E.p s.level old
    let B := StockNominalShells.B matrix t
    let G := StockNominalShells.G s t
    let K := E.conj G B
    [⟨.notT U,some slot⟩,⟨.fresh s.level (.neg (StockNominalShells.exBody s matrix)) old,some 0⟩,
      ⟨.notF K,some 0⟩,⟨.andT G B,some 0⟩]

/-- The entire ordered word, not just length or printed coordinates, is
selected by the two original eigen constructors. -/
theorem authored_allR_word {F : Frame} (u : Handle R k F) {s : SortTy} {a : Fm} {side : Seq} {raw : Pf}
    (src : u.source.cursor.proof = .allR s a side raw)
    (W : Wanted) (pick : StockIndexedQuantifierRoster.EigenPick u W) :
    W.reads = eigenWord u s a true := by
  have proof := u.source.checked
  unfold StockIndexedQuantifierRoster.EigenPick at pick
  rw [src] at proof pick
  obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.allInput proof
  rw [parent] at proof
  unfold StockCanonicalArc.eigenRecipe at pick
  rw [proof] at pick
  dsimp [Bind.bind,Option.bind] at pick
  rw [child] at pick
  dsimp [Bind.bind,Option.bind,Pure.pure] at pick
  cases Option.some.inj pick
  simp [eigenWord,parent]

theorem authored_exL_word {F : Frame} (u : Handle R k F) {s : SortTy} {a : Fm} {side : Seq} {raw : Pf}
    (src : u.source.cursor.proof = .exL s a side raw)
    (W : Wanted) (pick : StockIndexedQuantifierRoster.EigenPick u W) :
    W.reads = eigenWord u s a false := by
  have proof := u.source.checked
  unfold StockIndexedQuantifierRoster.EigenPick at pick
  rw [src] at proof pick
  obtain ⟨_,parent,child⟩ := StockIndexedAuthoredEigen.exInput proof
  rw [parent] at proof
  unfold StockCanonicalArc.eigenRecipe at pick
  rw [proof] at pick
  dsimp [Bind.bind,Option.bind] at pick
  rw [child] at pick
  dsimp [Bind.bind,Option.bind,Pure.pure] at pick
  cases Option.some.inj pick
  simp [eigenWord,parent]

#print axioms exact_unary_chain
#print axioms first_chain_slot
#print axioms authored_allR_word
#print axioms authored_exL_word
end StockLazyUnifiedFront.ScopeCredit

