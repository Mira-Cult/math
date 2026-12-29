import SourceProofTransport.Source.StockCompReadyAllSource
import SourceProofTransport.Source.StockEqSubstReadyAllSource
import SourceProofTransport.Source.StockEqReflReadyAllSource
import SourceProofTransport.Source.StockIndAllSource
import SourceProofTransport.Source.StockExtAllSource
import SourceProofTransport.Source.StockPAPreparedReady

/-! One declared, deterministic proof-material policy for the six original
theory leaf families. Ext uses the previously checked separate recursive
provider; all other constructors retain existing historical policy bytes. -/
namespace StockAllTheoryReadyUnified
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockPreparedReady StockIndexedCutTree.Full

def policy : Kit := fun r =>
  match r.rule with
  | .ext _ => StockExtUniformReady.provider r
  | _ => StockAllTheoryDirect.knownTheory r

def Result {R : Root} {path : Site} (s : Sealed R path) (P : Kit) : Prop :=
  let F := Lift.rootRowsFrom 0 s.request.target
  let roof := Lift.rootRowsFrom_bracket 0 s.request.target
  ∃ t, t.audit s.request.context.length s.request.target = true ∧
    construct s P = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
    (prepareStart s P F roof).isSome = true

theorem equivalent {R : Root} {path : Site} {s : Sealed R path} {P Q : Kit}
    (eq : P s.request = Q s.request) (h : Result s Q) : Result s P := by
  obtain ⟨t,audit,own,_⟩ := h
  have published : construct s P = some ⟨s.request,StockLogicalBase.embed t⟩ := by
    unfold construct at own ⊢
    rwa [eq]
  refine ⟨t,audit,published,?_⟩
  rw [prepareStartIff,published]
  rfl

theorem all {R : Root} {path : Site} (s : Sealed R path)
    (hk : 1 < s.request.context.length) : Result s policy := by
  cases rule : s.request.rule with
  | eqRefl j u =>
    exact equivalent (by simp [policy,rule]) (StockEqReflReadyAllSource.all s j u rule hk)
  | eqSubst j x y a =>
    exact equivalent (by simp [policy,rule]) (StockEqSubstReadyAllSource.all s j x y a rule hk)
  | ext j =>
    exact equivalent (by simp [policy,rule]) (StockExtAllSource.all s j rule)
  | ind a =>
    exact equivalent (by simp [policy,rule]) (StockIndAllSource.all s a rule hk)
  | comp j a =>
    exact equivalent (by simp [policy,rule]) (StockCompReadyAllSource.all s j a rule)
  | pa ax =>
    apply equivalent (Q := StockAllTheoryDirect.knownTheory) (by simp [policy,rule])
    have typed := StockSourceRoofWell.issued s hk
    let F := Lift.rootRowsFrom 0 s.request.target
    let B := Lift.rootRowsFrom_bracket 0 s.request.target
    obtain ⟨out,start,_⟩ := StockPAPreparedReady.starts s F B rule hk typed
    exact ⟨StockPAPreparedReady.material s ax,
      StockPAPreparedReady.auditMaterial s rule hk typed,out,start⟩

end StockAllTheoryReadyUnified
