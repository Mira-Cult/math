import SourceProofTransport.Source.StockSingletonSourcePorts
import SourceProofTransport.Source.StockAuthoredNumberReady
import SourceProofTransport.Source.StockKnownNatReflTotal
import SourceProofTransport.Source.StockSourceRoofWell

/-! Every exact admitted Nat EqRefl source leaf at a target order
supporting the arithmetic Number guard, with no supplied role premises. -/
namespace StockNatReflAllSource
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockSingletonSourcePorts

theorem origin {p : Pf} {t : NumTm}
    (h : asRule p = some (.eqRefl .nat (.num t))) : p = .eqRefl .nat (.num t) := by
  cases p <;> simp_all [asRule]

theorem prepared {R : Root} {path : Site} (s : Sealed R path) (t : NumTm)
    (rule : s.request.rule = .eqRefl .nat (.num t))
    (hk : 1 < s.request.context.length) :
    ∃ p, p.audit s.request.context.length s.request.target = true ∧
      StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed p⟩ := by
  let r := s.request
  obtain ⟨N,q,_,inf,V⟩ := StockTheorySourceView.ownView s
  have src : N.proof = .eqRefl .nat (.num t) :=
    origin (V.sourceRule.trans (congrArg some rule))
  have h : infer r.context (.eqRefl .nat (.num t)) = some r.originalSequent := by
    rw [V.context,V.originalSequent,← src]
    exact inf
  let out := Fm.eq .nat (.num t) (.num t)
  have A : r.originalSequent = ⟨[],[out]⟩ ∧ t.wf r.context = true := by
    unfold infer at h
    split at h
    · rename_i p
      exact ⟨(Option.some.inj h).symm,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).2).1⟩
    · contradiction
  have typedRoof := StockSourceRoofWell.issued s hk
  have aperture := StockSingletonSourcePorts.source s out (by rw [rule]; rfl) A.1
  have roof : r.target = StockNominalShells.guardsAt (nominal r.scope) r.context ++ [neg (form (nominal r.scope) out)] := by
    rw [V.roof,← V.originalSequent,A.1]
    simp [StockNominalShells.bracket,r]
  have NatCols : ∀ i ∈ StockScopedNumber.uses t, r.target[i]? = some (pos (.number (nominal r.scope .nat i))) := by
    intro i hi
    rw [roof]
    exact StockAuthoredNumberReady.guardsAtNat _ _ _ (by change 0 < r.context.length; have q := hk; change 1 < r.context.length at q; omega)
      (StockKnownNumberTotal.usedInScope _ _ A.2 _ hi)
  obtain ⟨p,_,old,S,C,W,G⟩ := aperture.last
  have lookup : StockTheoryRelationAdapters.physical r (.right 0) (neg (form (nominal r.scope) out)) = some p.index := by
    unfold StockTheoryRelationAdapters.physical
    rw [old]
    change (if p.row = neg (form (nominal r.scope) out) ∧ r.target[p.index]? = some (neg (form (nominal r.scope) out))
      then some p.index else none) = _
    rw [ite_eq_left ⟨W,G.trans (congrArg some W)⟩]
  exact StockKnownNatReflTotal.knownSome s t rule hk A.2 typedRoof NatCols ⟨p.index,lookup⟩

end StockNatReflAllSource
