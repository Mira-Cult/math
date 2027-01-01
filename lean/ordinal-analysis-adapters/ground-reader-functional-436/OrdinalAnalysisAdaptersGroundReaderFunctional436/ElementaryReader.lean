import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryCorrectness
import OrdinalAnalysisAdaptersGroundReader436.ScheduledRanks
/-! The actual scheduled-reader backend for pointwise elementary functional
extraction. Unlike Source.Pass, the input to this backend is not a
Small.Closed derivation. Extractor coverage and witness soundness are
separate obligations; this module does not assume or assert their universal
availability. The target code and rank comparison are the original cache. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary
open Aperture.Bridge Ordinal OrdinalAnalysis
open Ground.Cache
open scoped Ordinal
abbrev Extract := Source.Input → Option (Term [] .nat)
def Witness (p : PR 2) (t : Term [] .nat) : Prop :=
  ∀ f, Source.failure p f (t.den f emptyD)
def Sound (wkl : Bool) (extract : Extract) : Prop :=
  ∀ p t, Source.accepted wkl p → extract p=some t → Witness p.1 t
def Covers (wkl : Bool) (extract : Extract) : Prop :=
  ∀ p, Source.accepted wkl p → (extract p).isSome=true
def install (p : PR 2) (t : Term [] .nat) : Source.Program := (p,(emit t).compile)
def compile (wkl : Bool) (extract : Extract) (p : Source.Input) : Option Source.Program :=
  if Source.check wkl p then (extract p).map (install p.1) else none

theorem installTotal {p : PR 2} {t : Term [] .nat} (h : Witness p t) :
    Cache.Total (test p) (install p t).2 := by
  intro f
  apply Cache.exact (test p) (emit t) f
  rw [emitExact]
  exact h f

theorem success (wkl : Bool) (extract : Extract) (p : Source.Input) :
    (compile wkl extract p).isSome=true ↔
      Source.accepted wkl p ∧ (extract p).isSome=true := by
  simp only [compile,←Source.exact]
  split <;> simp_all

theorem output (wkl : Bool) (extract : Extract) (sound : Sound wkl extract) :
    Capability.Reduction.CompilerOutputSound (Source.valid wkl) (compile wkl extract) := by
  intro p c h
  unfold compile at h
  split at h
  · rename_i ok
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
    have a := (Source.exact wkl p).mp ok
    exact ⟨a,rfl,installTotal (sound p t a ht)⟩
  · contradiction

theorem domain_iff (wkl : Bool) (extract : Extract) :
    Capability.Reduction.CompilerExactDomain (Source.accepted wkl) (compile wkl extract)
      ↔ Covers wkl extract := by
  constructor
  · intro h p a
    exact ((success wkl extract p).mp ((h p).mpr a)).2
  · intro h p
    rw [success]
    exact ⟨And.left,fun a=>⟨a,h p a⟩⟩

def compiler (wkl : Bool) (extract : Extract) (sound : Sound wkl extract)
    (cover : Covers wkl extract) :
    CheckedCompiler Source.Input (fun _=>Source.Program) (Source.accepted wkl) (Source.valid wkl) :=
  ⟨compile wkl extract,(domain_iff wkl extract).mpr cover,output wkl extract sound⟩

theorem executes {wkl : Bool} {extract : Extract} {p : Source.Input} {c : Source.Program}
    (sound : Sound wkl extract) (h : compile wkl extract p=some c) (f : Cache.Stream)
    (startup : Nat) : Scheduled.Executes p.1 c.2 f startup := by
  obtain ⟨_,same,total⟩:=output wkl extract sound p c h
  rw [same] at total
  exact Scheduled.executes p.1 c.2 f startup (total f)

#print axioms installTotal
#print axioms output
#print axioms compiler
#print axioms executes
end Ground.Elementary
