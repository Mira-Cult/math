import PAStockReader
import OrdinalAnalysis.Transport

/-! Concrete instance of the theory-neutral dependent compiler transport.
The cap is a static function of the PA proof tree, and the target output
is the literal dependent Reader at the translated PR comparator and cap.
No logical choice or proposition-only proof map is used. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace PAStock

open Z3Source
open Subclock.FiniteType.Extract
open Aperture.Bridge (PR)
open OrdinalAnalysis

structure RawInput where
  cap : Nat
  comparator : PR 2
  proof : Pf

def RawInput.admitted (x : RawInput) : Prop :=
  FirstOrderInput x.cap x.comparator x.proof

def RawInput.output (x : RawInput) : Type := Reader (some x.cap) x.comparator

def RawInput.valid (x : RawInput) (o : x.output) : Prop :=
  o.height ≤ x.cap

def rawCompiler : CheckedCompiler RawInput RawInput.output RawInput.admitted RawInput.valid where
  compile x := compileFirstOrderChecked x.cap x.comparator x.proof
  exact x := compileFirstOrderChecked_spec x.cap x.comparator x.proof
  sound _ o _ := Reader.bound o

structure SourceInput where
  comparator : PR 2
  proof : Proof

def SourceInput.admitted (x : SourceInput) : Prop :=
  Input x.comparator x.proof

def SourceInput.embed (x : SourceInput) : RawInput :=
  ⟨x.proof.cap 0 2,x.comparator,x.proof.raw⟩

def SourceInput.valid (x : SourceInput) (o : x.embed.output) : Prop :=
  o.height ≤ x.proof.cap 0 2

theorem SourceInput.admission (x : SourceInput) :
    x.embed.admitted ↔ x.admitted :=
  ⟨fun h => h.2,fun h => ⟨x.proof.cap_gate 0 2,h⟩⟩

def transportedCompiler :
    CheckedCompiler SourceInput (fun x => x.embed.output)
      SourceInput.admitted SourceInput.valid :=
  Transport.checkedCompiler rawCompiler SourceInput.embed SourceInput.valid
    SourceInput.admission (fun _ _ _ h => h)

theorem transported_exact (x : SourceInput) :
    (transportedCompiler.compile x).isSome = true ↔ x.admitted :=
  transportedCompiler.exact x

theorem transported_bound {x : SourceInput} {o : x.embed.output}
    (h : transportedCompiler.compile x = some o) :
      o.height ≤ x.proof.cap 0 2 :=
  transportedCompiler.sound x o h

/-- The sufficient physical width is selected before any reply stream. -/
def widthChecked (x : SourceInput) : Option Nat :=
  (transportedCompiler.compile x).map (fun o => o.install.guard)

theorem widthChecked_exact (x : SourceInput) :
    (widthChecked x).isSome = true ↔ x.admitted := by
  simp only [widthChecked,Option.isSome_map]
  exact transported_exact x

theorem widthChecked_agrees {x : SourceInput} {o : x.embed.output}
    (h : transportedCompiler.compile x = some o) :
    widthChecked x = some o.install.guard := by
  simp [widthChecked,h]

theorem transported_within {x : SourceInput} {o : x.embed.output}
    (h : transportedCompiler.compile x = some o) :
    Subclock.FiniteType.within (x.proof.cap 0 2) o.source.typed :=
  (o.least _).mpr (transported_bound h)

open Aperture Aperture.Descent Aperture.Graded Aperture.Graded.Port
open Aperture.Tier.Native.Ask (outcome)
open Aperture.Pure.Online (library)
open Aperture.Bridge (test)

theorem transported_receipt {x : SourceInput} {o : x.embed.output} {d : Nat}
    (_h : transportedCompiler.compile x = some o) (hg : o.install.guard ≤ d)
    (g : Aperture.Descent.Stream) :
    ∃ (i : Nat) (u : List Nat) (xs : List Event) (z : Cell),
      Failure.Bad (test x.comparator) g i ∧
      (o.install.token hg).Chosen 0 Graded.start (u ++ [i]) ∧
      Receipt 0 d 0 Graded.start (u ++ [i]) xs z ∧
      Delivered d (forget.box z) ∧ xs.flatMap Event.answers = prefixOf (i+2) g ∧
      ∀ t, Descent.reads (outcome (library x.comparator) o.source
        (Nat.le_trans o.install.covers hg) true) (appendTo (u ++ [i]) t) = u.length+1 :=
  o.literal hg g

open Aperture.Tree Ground.Rank

theorem transported_policy {x : SourceInput} {o : x.embed.output} {d : Nat}
    (_h : transportedCompiler.compile x = some o) (hg : o.install.guard ≤ d) :
    let Q := outcome (library x.comparator) o.source (Nat.le_trans o.install.covers hg) false
    let P := outcome (library x.comparator) o.source (Nat.le_trans o.install.covers hg) true
    Token.Policy (o.install.token hg) Graded.start Q P ∧
    Q = Cache.reader (test x.comparator) o.source.tree [] ∧
    Q ≼ P ∧ (∃ j, P ≼ wait j (dilate Q)) ∧
    ∀ s : Aperture.Descent.Stream, ∃ (u : List Nat) (xs : List Event) (y : Cell),
      Token.Chosen (o.install.token hg) 0 Graded.start u ∧
      Receipt 0 d 0 Graded.start u xs y ∧
      accepts 1 d u ∧ Delivered d (forget.box y) ∧
      xs.flatMap Event.answers = prefixOf (reads Q s) s ∧
      ∀ t, reads P (appendTo u t) = u.length :=
  Subclock.FiniteType.universal o.install hg

#print axioms widthChecked_exact
#print axioms widthChecked_agrees
#print axioms transported_policy
#print axioms transported_within
#print axioms transported_receipt
#print axioms transportedCompiler
#print axioms transported_exact
#print axioms transported_bound
end PAStock
