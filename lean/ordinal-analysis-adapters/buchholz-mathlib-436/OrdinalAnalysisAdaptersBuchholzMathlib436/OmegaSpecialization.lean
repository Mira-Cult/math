import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralImage
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullImage
set_option autoImplicit false
namespace ClassicalBuchholz.Generalized
open Ordinal Order Set Cardinal
open scoped Ordinal Cardinal
noncomputable section

def omegaLabel : Full.Index→Index ω
  | none=>⊤
  | some n=>((Ordinal.ToType.mk ⟨(n:Ord),natCast_lt_omega0 n⟩ : (ω : Ord).ToType) :
      WithTop (ω : Ord).ToType)

theorem omegaLabel_surj : Function.Surjective omegaLabel := by
  intro j
  cases j with
  | none=>exact ⟨none,rfl⟩
  | some j =>
    obtain ⟨n,h⟩ := lt_omega0.mp j.toOrd.property
    refine ⟨some n,?_⟩
    change some (Ordinal.ToType.mk ⟨(n:Ord),natCast_lt_omega0 n⟩)=some j
    congr 1
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simpa only [OrderIso.symm_apply_apply,Ordinal.ToType.toOrd] using h.symm

local instance omegaCountable : Countable (Index ω) := omegaLabel_surj.countable
local instance omegaPositive : Fact (0<(ω:Ord)) := ⟨omega0_pos⟩

theorem omegaMarkerExact (i : Full.Index) :
    markerFull (omegaLabel i)=Full.markerFull i := by
  cases i with
  | none=>simp [omegaLabel,markerFull,indexValue,Full.markerFull,Full.omegaMarker,omega0_ne_zero]
  | some n=>
    change (if indexValue (omegaLabel (some n))=0 then 1 else ω_ (indexValue (omegaLabel (some n))))=marker n
    have e : indexValue (omegaLabel (some n))=(n:Ord) := by
      simp [omegaLabel,indexValue,Ordinal.ToType.toOrd]
    simp [e,marker]

/-- Exact equality with the earlier ω-index ordinary closure, by
transfinite recursion on the argument and finite closure stages. -/
theorem omegaClosureExact (a : Ord) (i : Full.Index) :
    C a (omegaLabel i)=Full.C a i := by
  induction a using WellFoundedLT.induction generalizing i with
  | ind a ia =>
    rw [C_eq,Full.C_eq,closure,Full.closure]
    apply congrArg (fun f : Nat→Set Ord=>⋃ n,f n)
    funext n
    induction n with
    | zero=>simp [stage,Full.stage,omegaMarkerExact]
    | succ n ih =>
      change stage a (fun b _=>C b) (omegaLabel i) n ∪
        wordOutputs (stage a (fun b _=>C b) (omegaLabel i) n) ∪
        outputs a (fun b _=>C b) (stage a (fun b _=>C b) (omegaLabel i) n) =
        Full.stage a (fun b _=>Full.C b) i n ∪
        wordOutputs (Full.stage a (fun b _=>Full.C b) i n) ∪
        Full.outputs a (fun b _=>Full.C b) (Full.stage a (fun b _=>Full.C b) i n)
      rw [ih]
      congr 1
      ext y
      constructor
      · rintro ⟨x,u,hx,he,hy⟩
        obtain ⟨v,rfl⟩ := omegaLabel_surj u
        change x.val∈C x.val (omegaLabel v) at he
        change y=leastMissing (C x.val (omegaLabel v)) at hy
        rw [ia x.val hx v] at he hy
        exact ⟨x,v,hx,he,hy⟩
      · rintro ⟨x,u,hx,he,hy⟩
        refine ⟨x,omegaLabel u,hx,?_,?_⟩
        · change x.val∈C x.val (omegaLabel u)
          rw [ia x.val hx u]; exact he
        · change y=leastMissing (C x.val (omegaLabel u))
          rw [ia x.val hx u]; exact hy

theorem omegaZeroExact : omegaLabel (some 0)=zeroTag (ω:Ord) := rfl

theorem benchmarkOmegaExact : benchmark (ω:Ord)=Full.fullBenchmark := by
  unfold benchmark Full.fullBenchmark psi Full.psi generalHorizon Full.omegaHorizon topMarker Full.omegaMarker
  rw [←omegaZeroExact,omegaClosureExact]

#print axioms benchmarkOmegaExact
end
end ClassicalBuchholz.Generalized
