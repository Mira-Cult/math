import SourceProofTransport.Lazy.StockLazyUnifiedSourceSupportFoil
import SourceProofTransport.Lazy.StockLazyUnifiedParametricScope

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit.SourceNewArgument
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Sealed)
open ScopedSem (Algebra Objects Stack eval visible nominalSupport EqualOn push)
open SourceSupportFoil (ctx)

def X0 : Fm := .memN .zero 0
def premise : Fm := .all .real X0
def family : Pf :=
  .allR .real X0 ⟨[premise],[]⟩ (.allL .real X0 (.setVar .nat 0) (.id X0))

theorem exact_original_family : infer ctx family = some ⟨[premise],[premise]⟩ := by decide +kernel

def matrix : E := .ap (.slot 0) .zero
def namedArg : E := .p 1 0

theorem exact_original_matrix :
    form (enter (fun s i => .p s.level i) .real) X0 = matrix ∧
      OK 2 [1] matrix .fm ∧ namedArg.kind 2 [] = some (.obj 1) ∧
      nominalSupport matrix = [] := by
  refine ⟨rfl,OK.ofCheck (by decide),rfl,rfl⟩

/-- Agreement on an old body's complete free nominal support does not
make a genuinely new handed witness independent of its caller. Both
arguments here are canonical values at sealed original Comp sources;
the missing key is in the new request spelling, not in old capture. -/
theorem same_old_support_different_selected_argument
    (L : Sealed SourceSupportFoil.root [0]) (T : Sealed SourceSupportFoil.root [1]) :
    let M := SourceSupportFoil.observer
    let old := ScopedSem.free M
    let d := SourceSupportFoil.actualObject L.request SourceSupportFoil.a0
    let e := SourceSupportFoil.actualObject T.request SourceSupportFoil.a1
    let ρ₁ := scopedOverride old 1 0 d
    let ρ₂ := scopedOverride old 1 0 e
    EqualOn ρ₁ ρ₂ (nominalSupport matrix) ∧
      (eval M ρ₁ ScopedSem.padding (E.plug namedArg 0 matrix)).2 = false ∧
      (eval M ρ₂ ScopedSem.padding (E.plug namedArg 0 matrix)).2 = true := by
  refine ⟨?_,rfl,rfl⟩
  intro s i hit
  simp [matrix,nominalSupport] at hit

theorem cannot_reconstruct_handed_from_old_support
    (L : Sealed SourceSupportFoil.root [0]) (T : Sealed SourceSupportFoil.root [1]) :
    let M := SourceSupportFoil.observer
    let old := ScopedSem.free M
    let d := SourceSupportFoil.actualObject L.request SourceSupportFoil.a0
    let e := SourceSupportFoil.actualObject T.request SourceSupportFoil.a1
    let ρ₁ := scopedOverride old 1 0 d
    let ρ₂ := scopedOverride old 1 0 e
    ¬ EqualOn ρ₁ ρ₂ (nominalSupport (E.plug namedArg 0 matrix)) := by
  intro M old d e ρ₁ ρ₂ equal
  have agreed := ScopedSem.eval_agrees_on_support M (E.plug namedArg 0 matrix) ScopedSem.padding equal
  obtain ⟨_,l,r⟩ := same_old_support_different_selected_argument L T
  have same := congrArg Prod.snd agreed
  have absurd := l.symm.trans (same.trans r)
  cases absurd

#print axioms exact_original_family
#print axioms same_old_support_different_selected_argument
#print axioms cannot_reconstruct_handed_from_old_support
end StockLazyUnifiedFront.ScopeCredit.SourceNewArgument

