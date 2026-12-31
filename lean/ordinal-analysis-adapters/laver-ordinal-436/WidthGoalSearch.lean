import UniformGoalSearch
import ClockSyntaxPR
import WideSyntaxPR
import FiniteOrderAnalysis.TaggedPresentations

/-! The checked uniform recursive certificate selector for the actual
cofinal width and fixed-grade wide clock programs. -/
namespace NativeQuery.WidthGoalSearch
open Aperture Aperture.Bridge Aperture.ComputabilityBridge
open NativeQuery.UniformGoalSearch
open NativeCertificateSearch
open FiniteOrderAnalysis.TaggedPresentations
open Z3Source
noncomputable section

def fixedK (a : Nat × Nat) := a.1+2
def fixedP (a : Nat × Nat) := Graded.Code.program a.1 a.2

theorem fixedCert (a : Nat × Nat) : ∃ f : Pf,
    infer (Ctx.empty (fixedK a)) f=some ⟨[],[WO (Formula.formula (fixedP a))]⟩ :=
  ⟨(fixedPresent a.1 a.2 (fixedK a) (by simp [fixedK])).proof,
    (fixedPresent a.1 a.2 (fixedK a) (by simp [fixedK])).checked⟩

def fixedIndex := proofIndex fixedK fixedP fixedCert

theorem fixedIndexComputable : Computable fixedIndex :=
  proofIndexComputable fixedK fixedP fixedCert
    ((Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
    (syn_program Prod.fst Prod.snd Primrec.fst Primrec.snd)

theorem fixedIndexExact (a : Nat × Nat) :
    (search (fixedK a) (fixedP a) (fixedCert a)).proof=decodedProof (fixedIndex a) :=
  proofIndexExact fixedK fixedP fixedCert a

def wideK (g : Nat) := g+3
def wideP := Graded.Wide.program

theorem wideCert (g : Nat) : ∃ f : Pf,
    infer (Ctx.empty (wideK g)) f=some ⟨[],[WO (Formula.formula (wideP g))]⟩ :=
  ⟨(widePresent g (wideK g) (by simp [wideK])).proof,
    (widePresent g (wideK g) (by simp [wideK])).checked⟩

def wideIndex := proofIndex wideK wideP wideCert
theorem wideIndexComputable : Computable wideIndex :=
  proofIndexComputable wideK wideP wideCert
    ((Primrec.nat_add.comp Primrec.id (Primrec.const 3)).to_comp)
    (wide_program id Primrec.id)

theorem wideIndexExact (g : Nat) :
    (search (wideK g) (wideP g) (wideCert g)).proof=decodedProof (wideIndex g) :=
  proofIndexExact wideK wideP wideCert g

theorem fixedMachineExists : ∃ c : Nat.Partrec.Code, ∀ g d,
    Nat.Partrec.Code.eval c (Nat.pair g d)=Part.some (fixedIndex (g,d)) := by
  have h : Computable (fun a : Nat=>fixedIndex a.unpair) :=
    fixedIndexComputable.comp Primrec.unpair.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  exact ⟨c,fun g d=>by rw [hc]; simp [Nat.unpair_pair]⟩

theorem wideMachineExists : ∃ c : Nat.Partrec.Code, ∀ g,
    Nat.Partrec.Code.eval c g=Part.some (wideIndex g) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp wideIndexComputable.partrec)
  exact ⟨c,fun g=>congrFun hc g⟩

#print axioms fixedMachineExists
#print axioms wideMachineExists
#print axioms fixedIndexComputable
#print axioms fixedIndexExact
#print axioms wideIndexComputable
#print axioms wideIndexExact
end
end NativeQuery.WidthGoalSearch
