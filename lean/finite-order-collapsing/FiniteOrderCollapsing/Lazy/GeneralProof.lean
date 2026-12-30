import FiniteOrderCollapsing.Lazy.LazyFlat
import FiniteOrderCollapsing.FlatSyntax
import CollapsingOrdinals.Syntax
import GradedClocks.Internal.ApertureTierArithmetic

/-! Closed Stock derivations of arbitrary formulas, not only well-order
statements. Their native CPS proof term is compiled without a proof search;
ordinal descent is the reduction of that actual typed source program. -/
namespace FlatBH.GeneralProof
open Z3Source
open Aperture.Tier
open Aperture.Tier.Native
open Aperture.Tier.Native.Ask
open Aperture.Tier.Source

structure Input (k : Nat) where
  conclusion : Fm
  proof : Pf
  checked : infer (Ctx.empty k) proof = some ⟨[],[conclusion]⟩

def proofTerm {k : Nat} (i : Input k) := close k i.proof i.conclusion i.checked

def sourceProgram {k : Nat} (i : Input k) : Aperture.Pure.S := Aperture.Pure.Oracle.compile (proofTerm i).term

def sourceTyping {k : Nat} (i : Input k) : CBV (k-2) [] (sourceProgram i) (M (write (ty i.conclusion))) :=
  (proofTerm i).typed.translate.code

def bound {k : Nat} (i : Input k) : Surface.Term := Surface.boundSource (sourceTyping i)

def bound? (k : Nat) (p : Pf) (a : Fm) : Option Surface.Term :=
  if h : infer (Ctx.empty k) p = some ⟨[],[a]⟩ then some (bound ⟨a,p,h⟩) else none

theorem accepted {k : Nat} (i : Input k) : bound? k i.proof i.conclusion = some (bound i) := by
  unfold bound?; rw [dite_eq_left i.checked]

theorem legal {k : Nat} (i : Input k) : Surface.valid (k-2) (bound i) = true := Surface.boundLegal (sourceTyping i)

open FiniteTrace

private theorem widthLe {g Γ m a} (d : CBV g Γ m a) :
    FiniteTrace.StructuralMajorant.width (FiniteTrace.StructuralMajorant.emit m) ≤ Γ.length := by
  induction d with
  | var h =>
    have hh := (List.getElem?_eq_some_iff.mp h).choose
    simp only [FiniteTrace.StructuralMajorant.emit,FiniteTrace.StructuralMajorant.width]
    omega
  | lam _ ih => simp only [FiniteTrace.StructuralMajorant.emit,FiniteTrace.StructuralMajorant.width]; simp at ih; omega
  | app _ _ ihf ihx => exact Nat.max_le.mpr ⟨ihf,ihx⟩
  | draw => simp [FiniteTrace.StructuralMajorant.emit,FiniteTrace.StructuralMajorant.width]
  | gen _ _ ih => simpa using ih
  | spec _ _ _ ih => exact ih

theorem sourceClosed {k : Nat} (i : Input k) :
    FiniteTrace.StructuralMajorant.width (FiniteTrace.StructuralMajorant.emit (sourceProgram i)) = 0 :=
  Nat.eq_zero_of_le_zero (widthLe (sourceTyping i))

def operator {k : Nat} (i : Input k) := FiniteTrace.OperatorCertificate.extract (sourceTyping i)
def descentBound {k : Nat} (i : Input k) := LazyFlat.bound (operator i)
def descentMark {k : Nat} (i : Input k) (s : LazyMajorant.Shadow) := LazyFlat.assign (operator i) (LazyMajorant.marker s)

theorem descentStep {k : Nat} (i : Input k) {s t : LazyMajorant.Shadow} {n : Nat}
    (hr : LazyMajorant.Trace (sourceProgram i) s) (hs : LazyMajorant.sourceStep n s = some t) :
    ∃ x y, descentMark i t = some x ∧ descentMark i s = some y ∧ LazyFlat.valid (k-2) x = true ∧
      LazyFlat.valid (k-2) y = true ∧ LazyFlat.compare x y = .lt ∧ LazyFlat.compare y (descentBound i) = .lt :=
  LazyFlat.sourceDescent (sourceTyping i) (sourceClosed i) hr hs

def run {k : Nat} (i : Input k) (reply fuel : Nat) := LazyMajorant.runShadow reply fuel (LazyMajorant.Shadow.start (sourceProgram i))
def traceTags {k : Nat} (i : Input k) (reply fuel : Nat) : List (List Nat) :=
  (run i reply fuel).map fun s => LazyMajorant.pathTags (LazyMajorant.marker s).1

def traceOrdinals {k : Nat} (i : Input k) (reply fuel : Nat) := (run i reply fuel).map (descentMark i)

/-- Both the bound and every live marker in one genuinely unstratified
    syntax. The label is the bounded lazy trace receipt, with the same
    calibrated ordinal cut as the original finite-trace presentation. -/
abbrev OrdinalCode := SingleBH.Surface.Term LazyFlat.Label

def lazyBound {k : Nat} (i : Input k) : OrdinalCode := .psi (.endpoint (operator i)) []
def lazyBound? (k : Nat) (p : Pf) (a : Fm) : Option OrdinalCode :=
  if h : infer (Ctx.empty k) p = some ⟨[],[a]⟩ then some (lazyBound ⟨a,p,h⟩) else none

def lazyMark {k : Nat} (i : Input k) (s : LazyMajorant.Shadow) : Option OrdinalCode :=
  (descentMark i s).map SingleBH.Surface.Term.decode

def lazyTrace {k : Nat} (i : Input k) (reply fuel : Nat) : List (Option OrdinalCode) := (run i reply fuel).map (lazyMark i)

def ordinalValid := SingleBH.Surface.valid LazyFlat.config
def ordinalCompare := SingleBH.Surface.compare LazyFlat.config

theorem lazyBoundLegal {k : Nat} (i : Input k) : ordinalValid (k-2) (lazyBound i) = true :=
  LazyFlat.boundLegal (LazyFlat.admittedSource (sourceTyping i))

theorem lazyBoundAccepted {k : Nat} (i : Input k) : lazyBound? k i.proof i.conclusion = some (lazyBound i) := by
  unfold lazyBound?; rw [dite_eq_left i.checked]

theorem literalDescent {k : Nat} (i : Input k) {s t : LazyMajorant.Shadow} {n : Nat}
    (hr : LazyMajorant.Trace (sourceProgram i) s) (hs : LazyMajorant.sourceStep n s = some t) :
    ∃ x y, lazyMark i t = some x ∧ lazyMark i s = some y ∧ ordinalValid (k-2) x = true ∧
      ordinalValid (k-2) y = true ∧ ordinalCompare x y = .lt ∧ ordinalCompare y (lazyBound i) = .lt := by
  obtain ⟨x,y,hx,hy,hx',hy',hxy,hyb⟩ := descentStep i hr hs
  refine ⟨SingleBH.Surface.Term.decode x, SingleBH.Surface.Term.decode y,by simp [lazyMark,hx],by simp [lazyMark,hy],?_,?_,?_,?_⟩
  · exact SingleBH.Surface.validDecode LazyFlat.config hx'
  · exact SingleBH.Surface.validDecode LazyFlat.config hy'
  · exact (SingleBH.Surface.compareDecode LazyFlat.config hx' hy').trans hxy
  · have hym := SingleBH.Surface.Term.encodeDecode LazyFlat.config hy'
    simp only [ordinalCompare,SingleBH.Surface.compare,hym,lazyBound,SingleBH.Surface.Term.encode,SingleBH.Surface.Term.encode.encodeList]
    exact hyb

#print axioms lazyBoundLegal
#print axioms lazyBoundAccepted
#print axioms literalDescent

#print axioms sourceClosed
#print axioms descentStep



#print axioms accepted
#print axioms legal
end FlatBH.GeneralProof
