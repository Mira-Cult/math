import SourceProofTransport.Lazy.StockLazyUnifiedMountedView

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible pullNames)
open StockScopeReady (Ren lookup mapFrame readMap paint_kind paintPlug)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- One compiler paint transports the entire semantic object and its
matrix test. Tag equality alone does not prove this join. -/
theorem painted_witness_semantics (M : ScopedSem.Algebra (CoreTests R k))
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (ren : Ren k) {s : Nat} {a t : E}
    (aOK : OK k [s] a .fm) (tOK : OK k [] t (.obj s)) :
    let a' := paint (lookup ren) a
    let t' := paint (lookup ren) t
    concreteObject M ρ σ s t' = concreteObject M (pullNames M ρ ren) σ s t ∧
      (eval M ρ σ (E.plug t' 0 a')).2 =
        (eval M (pullNames M ρ ren) σ (E.plug t 0 a)).2 := by
  dsimp only
  refine ⟨concrete_scope_natural M ρ σ sorts tOK,?_⟩
  rw [← paintPlug]
  exact congrArg Prod.snd (ScopedSem.eval_pull sorts (RichGentzen.Internal.opened aOK tOK) σ)

def paintedWitnessMount (ren : Ren k) {F : Frame} {a t : E} {z : Role} :
    Mount k (⟨z,pos (E.plug t 0 a)⟩::F)
      (⟨z,pos (E.plug (paint (lookup ren) t) 0 (paint (lookup ren) a))⟩::mapFrame ren F) :=
  let eq : mapFrame ren (⟨z,pos (E.plug t 0 a)⟩::F) =
      (⟨z,pos (E.plug (paint (lookup ren) t) 0 (paint (lookup ren) a))⟩::mapFrame ren F) := by
    change (⟨z,pos (paint (lookup ren) (E.plug t 0 a))⟩::mapFrame ren F) = _
    rw [paintPlug]
  eq ▸ Mount.paint ren (.named _)

/-- The selected mounted AllT uses the exact old role and old physical
slot through the paint; only the selected instance formula is painted. -/
theorem painted_actual_witness {F : Frame} {s : Nat} {a t : E} {r z : Role}
    (ren : Ren k) (read : Read F r (pos (.all s a))) (ht : t.kind k [] = some (.obj s))
    (tail : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) :
    revealHead hk (.paint ren (Code.sleeve (.allT s a t z read ht) tail)) =
      .rule (.allT s (paint (lookup ren) a) (paint (lookup ren) t) z (readMap ren read)
        (paint_kind ren ht) ((paintedWitnessMount ren).install tail)) := by
  change Head.rule ((Instr.allT s a t z read ht tail).paintHead ren Code.paint) = _
  simp only [Instr.paintHead,Head.rule.injEq]
  have matchMount (eq : mapFrame ren (⟨z,pos (E.plug t 0 a)⟩::F) =
      ⟨z,pos (E.plug (paint (lookup ren) t) 0 (paint (lookup ren) a))⟩::mapFrame ren F) :
      codeTransport eq (Code.paint ren tail) = (eq ▸ Mount.paint ren (.named _)).install tail :=
    mount_transport eq (.paint ren (.named _)) tail
  rw [matchMount]
  rfl

/-- AllT at the actual painted Read accepts a variance-correct local
producer inclusion. The body gets the source instance's test in the
*transported* valuation, at the new exact slot and same old capture. -/
theorem actual_painted_witness_fund {F C : Frame} {s : Nat} {a t : E} {r z : Role}
    (ren : Ren k) (read : Read F r (pos (.all s a))) (ht : t.kind k [] = some (.obj s))
    (tail : Code R k (⟨z,pos (E.plug t 0 a)⟩::F))
    (g : Env (Code R k) k C (mapFrame ren F)) (world : OccurrenceEnv hk g)
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (sourceMatrix : OK k [s] a .fm)
    (stable : paint (visible ρ) (paint (lookup ren) t) = paint (lookup ren) t)
    (aligned : Included (world.read (readMap ren read)).candidate
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s (paint (lookup ren) a) sorts)))
    (downstream :
      let chosen := Cell.specOut (paint (lookup ren) t) (paint_kind ren ht) (g.read (readMap ren read))
      ∀ d : Occurrence chosen hk,
        d.candidate = (eval (crossAlgebra R k hk) (pullNames (crossAlgebra R k hk) ρ ren) σ (E.plug t 0 a)).2 →
        accessible hk (.exec ((paintedWitnessMount ren).install tail) (.cons chosen g))) :
    accessible hk (.exec (.paint ren (Code.sleeve (.allT s a t z read ht) tail)) g) := by
  let old := world.read (readMap ren read)
  let chosen := Cell.specOut _ (paint_kind ren ht) (g.read (readMap ren read))
  let M := crossAlgebra R k hk
  have matrix := RichGentzen.Internal.repaint sourceMatrix (StockScopeReady.lookup_typed ren)
  have valid : CrossPos (hk:=hk) (eval M ρ σ (E.plug (paint (lookup ren) t) 0 (paint (lookup ren) a))).2 chosen :=
    selected_projected_spec ρ σ sorts matrix (paint_kind ren ht) stable _
    (cross_pos_monotone aligned old.realizes)
  exact accessible_go hk (y:=.exec ((paintedWitnessMount ren).install tail) (.cons chosen g))
    (by rw [next,painted_actual_witness]; rfl)
    (downstream ⟨_,valid⟩ (painted_witness_semantics M ρ σ sorts ren sourceMatrix (OK.ofCheck ht)).2)

#print axioms painted_witness_semantics
#print axioms painted_actual_witness
#print axioms actual_painted_witness_fund
end StockLazyUnifiedFront.ScopeCredit

