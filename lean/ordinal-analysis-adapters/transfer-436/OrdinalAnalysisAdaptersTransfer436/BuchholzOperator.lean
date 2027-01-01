import OrdinalAnalysisMathlib.CountableSupport
import OrdinalAnalysisAdaptersBuchholzMathlib436.UFunctor
import OrdinalAnalysis.NormalOperators
import OrdinalAnalysis.Capability.Operator

/-!
# The Buchholz U operator on arbitrary small linear orders

Search terms · relative ψ notation | finite support | countable suborder |
dilator | initial embeddings | separator

A descending sequence in a supported operator uses only countably many
input points. For U the existing low-atom interpretation suffices on this
suborder. This is a host theorem for the Π¹₁-CA₀ benchmark. It does not
produce an object-theory proof or calibrate all provable well-orders.
-/
set_option autoImplicit false

namespace OrdinalAnalysisAdapters.BuchholzOperator
open OrdinalAnalysis OrdinalAnalysis.Capability.Operator OrdinalAnalysis.BuchholzTail
open ParameterFreeReaders.Buchholz.Relative ClassicalBuchholz.RelativeInterpretation
open scoped Ordinal Cardinal

def support : FiniteSupport uFunctor.{0} := uSupport

theorem supportNatural : OperatorSupportNatural uFunctor.{0} support.support :=
  natural_ofFiniteSupport support

theorem supportRange : OperatorSupportExactRange uFunctor.{0} support.support :=
  range_ofFiniteSupport support

theorem identity : OperatorIdentityLaw uFunctor.{0} := identity_ofOrderFunctor _
theorem composition : OperatorCompositionLaw uFunctor.{0} := composition_ofOrderFunctor _

theorem preserves : WellOrderPreservation uFunctor.{0} := by
  apply support.preservationOfCountable
  intro A hc hw
  let : IsWellOrder A.Carrier A.lt :=
    { wf := hw
      trichotomous := by
        intro a b h k
        rcases A.total a b with eq | lt | gt
        · exact eq
        · exact (h lt).elim
        · exact (k gt).elim }
  have h : Ordinal.type A.lt < ω₁ := by
    rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff, Ordinal.card_type]
    exact Cardinal.mk_le_aleph0_iff.mpr hc
  exact U_WF (LowEmbedding.ofRank 0 (Ordinal.typein A.lt)
    (fun a => by simpa [ClassicalBuchholz.marker] using (Ordinal.typein_lt_type A.lt a).trans h)
    (fun _ _ hab => (Ordinal.typein_lt_typein A.lt).mpr hab))

def dilator : DilatorSpec uFunctor.{0} := ⟨support, preserves⟩

/-- The first block contains the input as one-letter low atoms. -/
def atom (A : RelationalOrder.{0}) (x : A.Carrier) : Label A.lt :=
  ⟨1, Nat.zero_lt_one, some (.atom x .zero), by
    intro a h
    cases h
    exact ⟨True.intro, Or.inl rfl⟩⟩

def marker : FunctorEmbedding OrderFunctor.idFunctor uFunctor.{0} where
  component A :=
    { embed := atom A
      injective := by
        intro a b h
        have eq := congrArg Label.data h
        change some (Word.atom a .zero) = some (Word.atom b .zero) at eq
        exact (Word.atom.inj (Option.some.inj eq)).1
      exact := by
        intro a b
        change (atom A a).before (atom A b) ↔ A.lt a b
        constructor
        · rintro (lt | ⟨_, u, v, hu, hv, lt⟩)
          · exact (Nat.lt_irrefl _ lt).elim
          · cases hu
            cases hv
            cases lt with
            | atom h => exact h
            | atomTail h => cases h
        · exact fun h => Or.inr ⟨rfl, _, _, rfl, rfl, Before.atom h⟩ }
  natural := fun _ _ => rfl

theorem natural : NaturalFunctorEmbedding marker.component := natural_ofFunctorEmbedding marker

/-- A support-free separator is above a point using the new atom. -/
theorem notInitialPreservation : ¬ InitialEmbeddingPreservation uFunctor.{0} := by
  let e : RelationalEmbedding (RelationalOrder.finite 0) RelationalOrder.singleton.{0} :=
    { embed := fun i => Fin.elim0 i.down
      injective := fun i => Fin.elim0 i.down
      exact := fun i => Fin.elim0 i.down }
  let sep : Label (RelationalOrder.finite 0).lt :=
    ⟨1, Nat.zero_lt_one, none, by intro a h; cases h⟩
  let y := atom RelationalOrder.singleton ⟨()⟩
  have lt : (uFunctor.obj RelationalOrder.singleton).lt y ((uFunctor.map e).embed sep) :=
    Or.inl (show 3 < 4 by decide)
  intro h
  have hy := supportRange e y |>.mp (h e (fun i => Fin.elim0 i.down) sep y lt)
  obtain ⟨i, _⟩ := hy ⟨()⟩ (.head _)
  exact Fin.elim0 i.down

theorem notNormal (s : FiniteSupport uFunctor.{0})
    (m : FunctorEmbedding OrderFunctor.idFunctor uFunctor.{0}) :
    ¬ NormalSupportCut uFunctor.{0} s m :=
  fun h => notInitialPreservation h.initialPreservation

end OrdinalAnalysisAdapters.BuchholzOperator
