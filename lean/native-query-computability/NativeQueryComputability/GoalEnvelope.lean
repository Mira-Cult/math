import ArithmeticCodingMathlib.SyntaxPR
import NativeCertificateSearch
import PrimitiveDescent.Internal.PRDescentReviewChecker

/-! Exact numerical envelope for the well-order target sequents of
the native certificate search. The supplied inner representation is
a formula code, so no proof search or syntax traversal is used here. -/
namespace NativeQuery.GoalEnvelope
open Aperture Aperture.Batch Aperture.KB Aperture.Bridge
open Aperture.Graded.PrimitiveDescent.Walk (form sequent)
open Aperture.ComputabilityBridge
open Z3Source

def total : Fm := .all .nat (.ex .nat (graph (.var 1) (.var 0)))
def unique : Fm := .all .nat (.all .nat (.all .nat
    (.imp (.and (graph (.var 2) (.var 1)) (graph (.var 2) (.var 0)))
      (.eqN (.var 1) (.var 0)))))
def wrapAll (x : Nat) : Nat := encode 7 (encode 0 x)
def wrapEx (x : Nat) : Nat := encode 8 (encode 0 x)
def andCode (x y : Nat) : Nat := encode 5 (encode x y)

def woCode (rel : Nat) : Nat :=
  encode 7 (encode 1 (encode 4 (encode (form (.and total unique))
    (wrapEx (wrapEx (wrapEx (andCode (form (graph (.var 2) (.var 1)))
      (andCode (form (graph (.succ (.var 2)) (.var 0))) (encode 3 rel)))))))))

theorem woCodeExact (f : Fm) : woCode (form f)=form (WO f) := by
  rfl

theorem wrapExPR : Primrec wrapEx :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp (Primrec.const _) Primrec.id)
theorem andCodePR : Primrec₂ andCode :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp Primrec.fst Primrec.snd)

theorem woCodePR : Primrec woCode := by
  unfold woCode
  repeat' first
    | apply pairPrim.comp
    | exact Primrec.id
    | exact Primrec.const _

def goalCode (k rel : Nat) : Nat :=
  encode k (encode 0 (encode (woCode rel) 0+1))

theorem goalCodeExact (k : Nat) (f : Fm) :
    goalCode k (form f)=encode k (sequent ⟨[],[WO f]⟩) := by
  rw [goalCode,woCodeExact]
  rfl

theorem goalCodePR : Primrec₂ goalCode := by
  unfold goalCode
  exact pairPrim.comp Primrec.fst (pairPrim.comp (Primrec.const _)
    (Primrec.succ.comp (pairPrim.comp (woCodePR.comp Primrec.snd) (Primrec.const _))))

#print axioms goalCodeExact
#print axioms goalCodePR
end NativeQuery.GoalEnvelope
