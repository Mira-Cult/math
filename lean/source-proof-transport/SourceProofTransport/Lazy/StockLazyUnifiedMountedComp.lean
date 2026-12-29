import SourceProofTransport.Lazy.StockLazyUnifiedCompWorldCollar

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay

variable {R : Root} {k : Nat} {hk : 1 < k}

def mountedHead {F D : Frame} (m : Mount k F D) (x : Head R k F) : Head R k D :=
  match m with
  | .named _ => x
  | .paint ρ tail => (mountedHead tail x).paint ρ
  | .cast h tail => (mountedHead tail x).cast h

theorem mounted_reveal {F D : Frame} (m : Mount k F D) (code : Code R k F) :
    revealHead hk (m.install code) = mountedHead m (revealHead hk code) := by
  induction m with
  | named => rfl
  | paint ρ m ih =>
    change Head.paint ρ (revealHead hk (m.install code)) = _
    rw [ih]
    rfl
  | cast h m ih =>
    change Head.cast h (revealHead hk (m.install code)) = _
    rw [ih]
    rfl

/-- Mounting may paint the printed formula, but keeps the exact
compiled role and physical ordered slot through every frame cast. -/
def mountedRead {F D : Frame} {r : Role} {s : Signed} (m : Mount k F D) (q : Read F r s) :
    Σ s', Read D r s' :=
  match m with
  | .named _ => ⟨s,q⟩
  | .paint ρ tail =>
    let old := mountedRead tail q
    ⟨_,StockScopeReady.readMap ρ old.2⟩
  | .cast h tail => h ▸ (mountedRead tail q)

theorem mounted_read_slot {F D : Frame} {r : Role} {s : Signed} (m : Mount k F D) (q : Read F r s) :
    (mountedRead m q).2.slot = q.slot := by
  induction m with
  | named => rfl
  | paint ρ m ih => exact ih q
  | cast h m ih => cases h; exact ih q

def soughtLiteral {C : Frame} (p : Pending R k C)
    (b : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original) :
    StockReadyAll.SourceTree k p.original :=
  Eq.mp (congrArg (fun n => StockReadyAll.SourceTree n p.original) p.leaf.exactHeight) b.machine.typed

theorem tree_height_cast_erase {F : Frame} {d e : Nat} (h : d = e)
    (tree : StockReadyAll.SourceTree d F) :
    (Eq.mp (congrArg (fun n => StockReadyAll.SourceTree n F) h) tree).erase = tree.erase := by
  cases h
  rfl

theorem sought_literal_erases {C : Frame} (p : Pending R k C)
    (b : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original) :
    (soughtLiteral p b).erase = b.reply.proof := by
  exact (tree_height_cast_erase p.leaf.exactHeight b.machine.typed).trans b.machine.original

/-- The exact literal, original source owner and live typed capture
of a real selected Comp install. This is stronger than the untyped
provider output shape but does not claim that unrelated old E/Raw
roles are present or that literal-body recursion has been discharged. -/
theorem actual_mounted_comp {C : Frame} (p : Pending R k C)
    (j : SortTy) (a : Fm) (rule : p.leaf.seal.request.rule = .comp j a)
    (b : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original)
    (selected : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy p.original
      p.leaf.exactRoof = some b) :
    ∃ good, (soughtLiteral p b).erase =
        StockLogicalBase.embed (StockCompLiteralJoin.pack p.leaf.seal.request j a good) ∧
      p.attempt StockAllTheoryReadyUnified.policy =
        some (.exec (p.mount.install (Code.ready (R:=R) (soughtLiteral p b))) p.env) ∧
      revealHead hk (p.mount.install (Code.ready (R:=R) (soughtLiteral p b))) =
        mountedHead p.mount (.rule (readyHead (soughtLiteral p b) (Code.ready (R:=R)))) := by
  obtain ⟨good,hit⟩ := StockChosenCompPack.exactInstalledPack p j a rule b
  exact ⟨good,(sought_literal_erases p b).trans (b.machine.original.symm.trans hit),
    p.attempt_exact _ b selected,mounted_reveal (hk:=hk) p.mount (Code.ready (R:=R) (soughtLiteral p b))⟩

/-- The remaining induction is on this exact mounting of each genuine
literal body, with the actual occurrence world unchanged. -/
theorem mounted_comp_fund {C : Frame} {cmd : CCmd R k C} (p : Pending R k C)
    (j : SortTy) (a : Fm) (rule : p.leaf.seal.request.rule = .comp j a)
    (actual : next hk cmd = .pending p) (world : OccurrenceEnv hk p.env)
    (body : ∀ good (b : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original),
      (soughtLiteral p b).erase =
        StockLogicalBase.embed (StockCompLiteralJoin.pack p.leaf.seal.request j a good) →
      OccurrenceEnv hk p.env →
      accessible hk (.exec (p.mount.install (Code.ready (R:=R) (soughtLiteral p b))) p.env)) :
    accessible hk cmd := by
  apply actual_theory_ready_fund p actual
  intro tree b audit choose old
  obtain ⟨good,exact,_,_⟩ := actual_mounted_comp (hk:=hk) p j a rule b choose
  exact body good b exact world

#print axioms mounted_read_slot
#print axioms actual_mounted_comp
#print axioms mounted_comp_fund
end StockLazyUnifiedFront.ScopeCredit

