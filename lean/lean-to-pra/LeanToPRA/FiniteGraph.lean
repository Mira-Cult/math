import LeanToPRA.Backend
import PRALogic.ModelAutomation.PackedArithmetic
import ArithmeticCoding.WordIndex

/-! One actual finite-data encoding, using the library's existing numerical
pair and packed word. This is not an encoder for arbitrary infinite graphs. -/
set_option autoImplicit false
namespace LeanToPRA.FiniteGraph
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed

def WellFormed (n : Nat) (w : List Nat) : Prop :=
  w.length=n*n ∧ w.all (fun a=>decide (a≤1))=true
instance (n : Nat) (w : List Nat) : Decidable (WellFormed n w) :=
  inferInstanceAs (Decidable (w.length=n*n ∧ w.all (fun a=>decide (a≤1))=true))

structure Graph where
  vertices : Nat
  adjacency : List Nat
  shape : WellFormed vertices adjacency

def code (g : Graph) : Nat := encode g.vertices (pack g.adjacency)
def valid (c : Nat) : Prop := WellFormed (decode c).1 (unpack (decode c).2)

instance (c : Nat) : Decidable (valid c) := inferInstanceAs (Decidable (WellFormed (decode c).1 (unpack (decode c).2)))

def read (c : Nat) : Option Graph :=
  if h:valid c then some ⟨(decode c).1,unpack (decode c).2,h⟩ else none

theorem validCode (g : Graph) : valid (code g) := by
  unfold valid code
  rw [decoded,unpack_pack]
  exact g.shape

theorem readCode (g : Graph) : read (code g)=some g := by
  unfold read
  rw [dite_eq_left (validCode g)]
  cases g with
  | mk n w h =>
    simp only [code,decoded,unpack_pack]

theorem readSound (c : Nat) (g : Graph) (h : read c=some g) :
    valid c ∧ code g=c := by
  unfold read at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc,by rw [code,pack_unpack,encoded]⟩
  · contradiction

theorem readComplete (c : Nat) (h : valid c) : ∃ g,read c=some g := by
  unfold read
  rw [dite_eq_left h]
  exact ⟨_,rfl⟩

inductive PackedAdjacencyKey
instance representation : LeanToCalculus.Representation PackedAdjacencyKey Graph Nat where
  encode := code
  decode := read
  valid := valid
  encodeValid := validCode
  roundtrip := readCode
  decodeSound := readSound
  decodeComplete := readComplete

/-- The observable adjacency bit at a flattened index. For distinct vertices
i,j, the usual index is i*vertices+j. Out-of-range read returns zero. -/
def edgeBit (g : Graph) (i : Nat) : Nat := (g.adjacency[i]?).getD 0

def edgePR : PR 2 := two wordGetDPR (.proj 1) (one second (.proj 0))

theorem edgeCode (g : Graph) (i : Nat) : test edgePR (code g) i=edgeBit g i := by
  unfold test edgePR
  rw [runTwo,runOne,runSecond]
  change test wordGetDPR i (decode (code g)).2=_
  rw [code,decoded,wordGetDExact]
  rfl

@[calculus_source] theorem edgeReadback (M : Type) [Ops M] [Model M]
    (n w i : M) : at2 edgePR (pairN n w) i = at2 wordGetDPR i w := by
  unfold edgePR at2
  rw [twoE,Equations.proj,oneE,Equations.proj]
  change at2 wordGetDPR i (G (pairN n w)) = at2 wordGetDPR i w
  rw [sndPair]

theorem edgeReadbackTwice (M : Type) [Ops M] [Model M]
    (n m w i : M) : at2 edgePR (pairN n w) i = at2 edgePR (pairN m w) i := by
  rw [edgeReadback M,edgeReadback M]

pra_compile edgeReadbackTwice

#print axioms edgeReadbackTwice_pra
#print axioms readCode
#print axioms edgeCode
end LeanToPRA.FiniteGraph
