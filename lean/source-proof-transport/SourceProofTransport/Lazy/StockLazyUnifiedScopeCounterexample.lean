import SourceProofTransport.Lazy.StockLazyUnifiedCodeTransfer

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible pullNames tag)

namespace ScopedControl

def quantifiedBody : E := .ap (.p 1 0) (.slot 0)

theorem same_syntax_witness_incompatible_captures (R : Root) :
    let hk : 1 < 2 := by decide
    let M := crossAlgebra R 2 hk
    let ρ := ScopedSem.free M
    let σ : Stack (CoreTests R 2) := ScopedSem.padding
    let valid := codeInstances (hk:=hk) (pullNames M ρ [on]) σ 0 quantifiedBody
    let absent := codeInstances (hk:=hk) (pullNames M ρ [off]) σ 0 quantifiedBody
    E.zero.kind 2 [] = some (.obj 0) ∧
      OK 2 [0] quantifiedBody .fm ∧
      valid.authorized .zero (markedSyntax R 2 0 .zero) ∧
      absent.authorized .zero (markedSyntax R 2 0 .zero) ∧
      ¬ SameUseCoverage valid absent := by
  intro hk M ρ σ good weak
  have ty : E.zero.kind 2 [] = some (.obj 0) := by decide
  have formula : OK 2 [0] quantifiedBody .fm := OK.ofCheck (by decide)
  have A : good.authorized .zero (markedSyntax R 2 0 .zero) := rfl
  have B : weak.authorized .zero (markedSyntax R 2 0 .zero) := rfl
  refine ⟨ty,formula,A,B,?_⟩
  intro all
  obtain ⟨other,auth,flow⟩ := all ty _ B
  have eq : other = .zero := auth
  subst other
  let edge : PCore (Code R 2) 2 [] (.eq .zero .zero) := .line (.refl .zero ty)
  have yes : (good.candidate (markedSyntax R 2 0 .zero)).admits edge := True.intro
  exact flow edge yes

end ScopedControl

/-- Exact override is a logical valuation choice, not a new
author/runtime binding. Using an unrelated same-tag override cannot
be justified by the compiler singleton paint equation. -/
def scopedOverride {U : Type} (ρ : Objects U) (s key : Nat) (d : ScopedSem.D U s) : Objects U :=
  fun m i =>
    if e : (s,key) = (m,i) then
      Eq.mp (congrArg (ScopedSem.D U) (congrArg Prod.fst e)) d
    else ρ m i

theorem override_actual_selection {U : Type} (M : ScopedSem.Algebra U)
    (ρ : Objects U) {k s key : Nat} {t : E} (ht : t.kind k [] = some (.obj s)) :
    scopedOverride ρ s key (ScopedSem.proj M s (eval M ρ ScopedSem.padding t).1) =
      pullNames M ρ [StockScopeReady.Binding.actual key t ht] := by
  funext m i
  unfold scopedOverride
  split
  · rename_i same
    have sort := congrArg Prod.fst same
    have slot := congrArg Prod.snd same
    dsimp at sort slot
    subst m
    subst i
    exact (ScopedSem.selected_names_new (M:=M) (ν:=ρ) (old:=key) ht).symm
  · rename_i another
    exact (ScopedSem.selected_names_old (M:=M) (ν:=ρ) ht another).symm

#print axioms ScopedControl.same_syntax_witness_incompatible_captures
#print axioms override_actual_selection
end StockLazyUnifiedFront.ScopeCredit

