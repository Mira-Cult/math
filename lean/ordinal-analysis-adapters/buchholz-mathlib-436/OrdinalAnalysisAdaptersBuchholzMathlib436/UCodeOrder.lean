import OrdinalAnalysisAdaptersBuchholzMathlib436.UImage
import ParameterFreeReadersCoding.BuchholzUImageCode

/-! Exact identity of the PR-image order used by the object proof and
the minimal generated U_N order; no additional interpretation. -/
set_option autoImplicit false
namespace ClassicalBuchholz.UBoundary
open Ordinal Order Set
open scoped Ordinal
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
open Aperture.KB Aperture.Bridge Aperture.Code

def CodeU (N : Nat) := {t : Nat // test imagePR N t=1}
def codeULT {N : Nat} (u v : CodeU N) : Prop := test comparePR u.val v.val=1

def encodeU (N : Nat) (a : GeneratedU N) : CodeU N :=
  ⟨code (generatedCut N a).val,(imagePRExact _ _).mpr
    ⟨a.val.val,rawGenerated_of_generated N a,rfl⟩⟩

theorem encodeUExact (N : Nat) (a b : GeneratedU N) :
    codeULT (encodeU N a) (encodeU N b) ↔ generatedULT a b := by
  change test comparePR (code (generatedCut N a).val) (code (generatedCut N b).val)=1 ↔ _
  rw [comparePRTerm,generatedCutExact]

theorem encodeUInjective (N : Nat) : Function.Injective (encodeU N) := by
  intro a b h
  have e:=code_injective (congrArg Subtype.val h)
  exact generatedCutInjective N (Subtype.ext e)

theorem encodeUSurjective (N : Nat) : Function.Surjective (encodeU N) := by
  intro a
  obtain ⟨t,ht,hcode⟩ := (imagePRExact N a.val).mp a.property
  obtain ⟨x,hx⟩ := (rawGeneratedExact N t).mp ht
  refine ⟨x,Subtype.ext ?_⟩
  change code (D 0 x.val.val)=a.val
  rw [hx,←hcode]

noncomputable def codeUIso (N : Nat) : (@generatedULT N) ≃r (@codeULT N) where
  toEquiv := Equiv.ofBijective (encodeU N) ⟨encodeUInjective N,encodeUSurjective N⟩
  map_rel_iff' := encodeUExact N _ _

instance codeUWO (N : Nat) : IsWellOrder (CodeU N) (@codeULT N) :=
  (codeUIso N).symm.toRelEmbedding.isWellOrder

theorem codeUExact (N : Nat) (hn : 0<N) :
    Ordinal.type (@codeULT N)=finiteBHOrdinal N := by
  rw [←generatedUExact N hn]
  exact (codeUIso N).symm.ordinalType_congr

#print axioms codeUExact
end ClassicalBuchholz.UBoundary
