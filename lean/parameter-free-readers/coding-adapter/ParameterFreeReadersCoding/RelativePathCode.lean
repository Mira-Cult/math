import ParameterFreeReaders.BuchholzIDRelationalLeastChild
import ParameterFreeReadersCoding.PackedWordAlgebra
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.KB Aperture.Code Aperture.Batch ParameterFreeReaders.Numeric
open ParameterFreeReaders.PackedWords (appendPR appendExact lengthPR lengthExact)

/-- Actual packed chronological path and its primitive recursive
operations. Every natural code is interpreted by the existing
canonical unpacking; there are no validity receipts. -/
def pathLookupPR : PR 2 := hd (two (iterate tails) (.proj 1) (.proj 0))
def pathSingletonPR : PR 1 := inc (pair (.proj 0) .zero)
def pathExtendPR : PR 2 := two appendPR (.proj 0) (one pathSingletonPR (.proj 1))

theorem pathLookupExact (xs : List Nat) (j : Nat) :
    test pathLookupPR (pack xs) j=(xs[j]?).getD 0 := by
  unfold test pathLookupPR
  simp only [runHd,runTwo]
  change (Aperture.Batch.decode (test (iterate tails) j (pack xs)-1)).1=_
  rw [dropCode]
  have head (l : List Nat) :
      (Aperture.Batch.decode (pack l-1)).1=l.headD 0 := by cases l <;> simp [pack,decoded,Aperture.Batch.decode]
  rw [head]
  induction j generalizing xs with
  | zero=>cases xs <;> rfl
  | succ j ih=>cases xs with | nil=>rfl | cons a l=>exact ih l

theorem pathSingletonExact (x : Nat) : unary pathSingletonPR x=pack [x] := by
  unfold unary pathSingletonPR
  simp only [runInc,runPair]
  rfl

theorem pathExtendExact (xs : List Nat) (x : Nat) :
    test pathExtendPR (pack xs) x=pack (xs++[x]) := by
  unfold test pathExtendPR
  simp only [runTwo,runOne]
  change test appendPR (pack xs) (unary pathSingletonPR x)=_
  rw [pathSingletonExact,appendExact]

theorem pathLengthAny (u : Nat) : unary lengthPR u=(unpack u).length := by
  calc
    _=unary lengthPR (pack (unpack u)) := by rw [pack_unpack]
    _=_ := lengthExact _

theorem pathLookupAny (u j : Nat) : test pathLookupPR u j=((unpack u)[j]?).getD 0 := by
  calc
    _=test pathLookupPR (pack (unpack u)) j := by rw [pack_unpack]
    _=_ := pathLookupExact _ _

theorem pathExtendAny (u x : Nat) : test pathExtendPR u x=pack (unpack u++[x]) := by
  calc
    _=test pathExtendPR (pack (unpack u)) x := by rw [pack_unpack]
    _=_ := pathExtendExact _ _

theorem pathExtendLength (u x : Nat) :
    unary lengthPR (test pathExtendPR u x)=unary lengthPR u+1 := by
  rw [pathExtendAny,lengthExact,pathLengthAny,List.length_append]
  rfl

theorem pathExtendOldLookup (u x j : Nat) (hj : j<unary lengthPR u) :
    test pathLookupPR (test pathExtendPR u x) j=test pathLookupPR u j := by
  rw [pathLengthAny] at hj
  rw [pathExtendAny,pathLookupExact,pathLookupAny,List.getElem?_append_left hj]

theorem pathExtendLastLookup (u x : Nat) :
    test pathLookupPR (test pathExtendPR u x) (unary lengthPR u)=x := by
  rw [pathExtendAny,pathLengthAny,pathLookupExact,List.getElem?_append_right (by omega)]
  simp

#print axioms pathLookupExact
#print axioms pathExtendOldLookup
#print axioms pathExtendLastLookup
end ParameterFreeReaders.Buchholz.ID.ND
