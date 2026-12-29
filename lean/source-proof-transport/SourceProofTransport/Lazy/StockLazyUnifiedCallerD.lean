import SourceProofTransport.Lazy.StockLazyUnifiedSourceNewArgument
import SourceProofTransport.Lazy.StockLazyUnifiedParametricScope

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit.ScopedSem
open RichGentzen
open RichGentzen.Internal (Ren paint Typed)

variable {U : Type}

/-- Proof-side data for the exact typed caller interpretation. This
is neither a selected transition nor a ready permission. The full D
value, not only its tag, is forced by the caller's interpretation. -/
structure SelectedD (M : Algebra U) (ρ : Objects U) (σ : Stack U) (k s : Nat) (t : E) where
  valid : OK k [] t (.obj s)
  value : D U s
  selected : (eval M ρ σ t).1 = ⟨s,value⟩
  tagAtCaller : tag s value = paint (visible ρ) t
  typedValueTag : OK k [] (tag s value) (.obj s)

def selectedD {M : Algebra U} {ρ : Objects U} {σ : Stack U} {k s : Nat} {t : E}
    (w : Typed k (visible ρ)) (ok : OK k [] t (.obj s)) : SelectedD M ρ σ k s t where
  valid := ok
  value := proj M s (eval M ρ σ t).1
  selected := by
    obtain ⟨d,exact,_⟩ := exact_value (M:=M) (σ:=σ) w ok
    rw [exact,proj_pack]
  tagAtCaller := by
    obtain ⟨d,exact,tagged⟩ := exact_value (M:=M) (σ:=σ) w ok
    rw [exact,proj_pack]
    exact tagged.symm
  typedValueTag := by
    obtain ⟨d,exact,tagged⟩ := exact_value (M:=M) (σ:=σ) w ok
    rw [exact,proj_pack,← tagged]
    exact RichGentzen.Internal.repaint ok w

theorem SelectedD.unique_value {M : Algebra U} {ρ : Objects U} {σ : Stack U} {k s : Nat} {t : E}
    (old current : SelectedD M ρ σ k s t) : old.value = current.value := by
  have packed := old.selected.symm.trans current.selected
  simpa only [proj_pack] using congrArg (proj M s) packed

theorem SelectedD.value_paint {M : Algebra U} {ρ : Objects U} {σ : Stack U} {k s : Nat} {t : E}
    {B : StockScopeReady.Ren k} (w : Typed k (visible ρ))
    (p : SelectedD M ρ σ k s (paint (StockScopeReady.lookup B) t))
    (q : SelectedD M (pullNames M ρ B) σ k s t) : p.value = q.value := by
  have eq := eval_pull (M:=M) (B:=B) w q.valid σ
  have packed := p.selected.symm.trans ((congrArg Prod.fst eq).trans q.selected)
  simpa only [proj_pack] using congrArg (proj M s) packed

theorem free_typed (M : Algebra U) (k : Nat) : Typed k (visible (free M)) := by
  intro s i h
  cases s <;> exact .p h

#print axioms selectedD
#print axioms SelectedD.unique_value
#print axioms SelectedD.value_paint
end StockLazyUnifiedFront.ScopeCredit.ScopedSem

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Algebra Objects Stack eval visible SelectedD)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Attach the deterministic caller packet at the *actual* typed AllT
entry. The successor still uses the original SpecOut, with identical
code, Read and capture; adding the packet changes no executable data. -/
theorem actual_selected_caller_D {C F : Frame} {s : Nat} {a t : E} {r z : Role}
    (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (typed : Typed k (visible ρ))
    (code : Code R k F) (read : Read F r (pos (E.all s a))) (ht : t.kind k [] = some (.obj s))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.allT s a t z read ht P)) :
    let packet := ScopedSem.selectedD (M:=M) (σ:=σ) typed (OK.ofCheck ht)
    next hk (.exec code g) = .act (.go (.exec P (.cons (.specOut t ht (g.read read)) g))) ∧
      packet.value = concreteObject M ρ σ s t := by
  exact ⟨by rw [next,actual]; rfl,rfl⟩

/-- A producer opens its own preserved lexical body under the same
explicit new caller object, even when that object's legal semantic
tag has already been painted and is not literally the old bare t. -/
theorem selected_D_body_transfer {U : Type} (M : Algebra U)
    (producer caller : Objects U) (old actual : Stack U)
    {s n : Nat} {a t : E} (p : SelectedD M caller actual k s t)
    (prodOK : Typed k (visible producer)) (matrix : OK k [s] a .fm) (hn : a.roof ≤ n) :
    eval M (scopedOverride producer s n p.value) old (E.plug (.p s n) 0 a) =
      eval M producer (ScopedSem.push ⟨s,p.value⟩ old) a :=
  old_scope_parametric_open M producer old prodOK matrix hn p.value p.typedValueTag

/-- One exact Family/Request interaction. The old source closure and
q follow the original physical step, and the typed parameter from
the caller enters only the proof interpretation of the same body. -/
theorem caller_packet_actual_entry {C F : Frame} {s n : Nat} {a t : E} {z : Role}
    (M : Algebra (CoreTests R k)) (producer caller : Objects (CoreTests R k)) (old incoming : Stack (CoreTests R k))
    (p : SelectedD M caller incoming k s t)
    (prodOK : Typed k (visible producer)) (matrix : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (P : Code R k (⟨z,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (q : CCell R k C (neg (E.plug t 0 a)))
    (selectedRole : CrossNeg (hk:=hk) (eval M producer (ScopedSem.push ⟨s,p.value⟩ old) a).2 q) :
    let code := (sourceScopes R k).specialize P hf ha p.valid.check
    next hk (samePlay (.family hf ha P g) (.request t p.valid.check q)) =
      .act (.go (.exec code (.cons q g))) ∧
    CrossNeg (hk:=hk) (eval M (scopedOverride producer s n p.value) old (E.plug (.p s n) 0 a)).2 q := by
  refine ⟨rfl,?_⟩
  rw [selected_D_body_transfer M producer caller old incoming p prodOK matrix ha]
  exact @selectedRole

namespace SourceSupportFoil

/-- Refusal is at semantic admission. No runtime equality test on
higher functions is postulated; the caller interpretation is functional. -/
theorem no_crossed_caller_object (L : StockTheoryLeafEnvelope.Sealed root [0])
    (T : StockTheoryLeafEnvelope.Sealed root [1]) :
    let ρL := scopedOverride (ScopedSem.free observer) 1 0 (actualObject L.request a0)
    let ρT := scopedOverride (ScopedSem.free observer) 1 0 (actualObject T.request a1)
    ∀ (left : SelectedD observer ρL ScopedSem.padding 2 1 (.p 1 0))
      (right : SelectedD observer ρT ScopedSem.padding 2 1 (.p 1 0)),
      left.value ≠ right.value := by
  intro ρL ρT left right crossing
  have li : (eval observer ρL ScopedSem.padding (.p 1 0)).1 = ⟨1,actualObject L.request a0⟩ := by
    simp [ρL,ScopedSem.eval,ScopedSem.obj,scopedOverride]
  have ti : (eval observer ρT ScopedSem.padding (.p 1 0)).1 = ⟨1,actualObject T.request a1⟩ := by
    simp [ρT,ScopedSem.eval,ScopedSem.obj,scopedOverride]
  have l : actualObject L.request a0 = left.value := by
    simpa only [ScopedSem.proj_pack] using congrArg (ScopedSem.proj observer 1) (li.symm.trans left.selected)
  have r : right.value = actualObject T.request a1 := by
    simpa only [ScopedSem.proj_pack] using congrArg (ScopedSem.proj observer 1) (right.selected.symm.trans ti)
  exact (selected_payloads_not_exchangeable L T).2.2.2 (l.trans (crossing.trans r))

end SourceSupportFoil

#print axioms actual_selected_caller_D
#print axioms selected_D_body_transfer
#print axioms caller_packet_actual_entry
#print axioms SourceSupportFoil.no_crossed_caller_object
end StockLazyUnifiedFront.ScopeCredit

