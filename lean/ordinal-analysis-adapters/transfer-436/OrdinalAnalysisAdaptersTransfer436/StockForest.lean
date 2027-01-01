import OrdinalAnalysisAdaptersTransfer436.StockScopes

/-!
# Parsing the Stock rule tree with a variable-length premise list

Search terms · numerical proof encoder | course of values | Stock proof
grammar | premise forest | canonicality | serialized unary PR program

Local atomic data use the original Stock formula, term, and sequent codecs.
A node has a list of zero, one or two children, followed by its payload
and tag. No child slot is reserved for an absent premise. The source
writer never calls the target proof encoder. The source parser uses the PR
translation, the checked target parser, and a canonicality comparison.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.Stock
open OrdinalAnalysis Z3Source DescentReview
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysis.Scoped OrdinalAnalysis.Scoped.Numerical

namespace Forest
open Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk (proof form term sequent axiomNo node arg argE)
open Aperture.Graded.PrimitiveDescent.Index (serialFast)
open Aperture.Code (E unary left right pair hd tl chooseZero constant)

def tree (r d : Nat) (children : List Nat) := encode (pack children) (encode d r)
def write : Pf → Nat
  | .id a => tree 1 (form a) []
  | .botL => tree 2 0 []
  | .wkL a p => tree 3 (form a) [write p]
  | .wkR a p => tree 4 (form a) [write p]
  | .ctrL p => tree 5 0 [write p]
  | .ctrR p => tree 6 0 [write p]
  | .unfocusL i p => tree 7 i [write p]
  | .unfocusR i p => tree 8 i [write p]
  | .cut a p q => tree 9 (form a) [write p, write q]
  | .negL p => tree 10 0 [write p]
  | .negR p => tree 11 0 [write p]
  | .impL p q => tree 12 0 [write p, write q]
  | .impR p => tree 13 0 [write p]
  | .andL1 a p => tree 14 (form a) [write p]
  | .andL2 a p => tree 15 (form a) [write p]
  | .andR p q => tree 16 0 [write p, write q]
  | .orL p q => tree 17 0 [write p, write q]
  | .orR1 a p => tree 18 (form a) [write p]
  | .orR2 a p => tree 19 (form a) [write p]
  | .allL s a t p => tree 20 (encode s.level (encode (form a) (term t))) [write p]
  | .allR s a r p => tree 21 (encode s.level (encode (form a) (sequent r))) [write p]
  | .exR s a t p => tree 22 (encode s.level (encode (form a) (term t))) [write p]
  | .exL s a r p => tree 23 (encode s.level (encode (form a) (sequent r))) [write p]
  | .comp s a => tree 24 (encode s.level (form a)) []
  | .ext s => tree 25 s.level []
  | .ind a => tree 26 (form a) []
  | .eqRefl s t => tree 27 (encode s.level (term t)) []
  | .eqSubst s t u a => tree 28 (encode s.level (encode (term t) (encode (term u) (form a)))) []
  | .pa x => tree 29 (axiomNo x) []

def child (xs : E) : E := chooseZero xs (constant 0) (Q.backAt (hd xs))
def step : E :=
  let n := left arg
  let xs := left n
  let info := right n
  pair (right info) (pair (left info) (pair (child xs) (child (tl xs))))
def program := Q.course step

theorem empty {x : E} {n : Nat} (e : unary x (Q.frame step n) = 0) :
    unary (child x) (Q.frame step n) = 0 := by
  rw [child,Aperture.Code.zeroEq, e,Aperture.Code.constEq,ite_eq_left rfl]

theorem nonempty {x : E} {n p t : Nat} (e : unary x (Q.frame step n) = encode p t + 1)
    (h : p < n) : unary (child x) (Q.frame step n) = unary program p := by
  rw [child,Aperture.Code.zeroEq,e,ite_eq_right (Nat.succ_ne_zero _),
    Q.readBack (i := p) (by simp only [clock_code,e]) h]
  rfl

theorem run (r d : Nat) (l : List Nat) :
    unary program (tree r d l) =
      node r d (unary (child (left (left arg))) (Q.frame step (tree r d l)))
        (unary (child (tl (left (left arg)))) (Q.frame step (tree r d l))) := by
  rw [program,Q.current]
  rw (config := {occs := .pos [1]}) [step]
  simp only [node,tree,clock_code,Q.frameLeft]

theorem leaf (r d : Nat) : unary program (tree r d []) = node r d 0 0 := by
  rw [run,empty (by simp only [tree,pack,clock_code,Q.frameLeft]),
    empty (by simp only [tree,pack,clock_code,Q.frameLeft]; rfl)]

theorem one (r d p : Nat) :
    unary program (tree r d [p]) = node r d (unary program p) 0 := by
  rw [run,nonempty (p := p) (t := 0) (by simp only [tree,pack,clock_code,Q.frameLeft])
    (by unfold tree; simp only [pack]; grind),
    empty (by simp only [tree,pack,clock_code,Q.frameLeft])]

theorem two (r d p q : Nat) :
    unary program (tree r d [p,q]) = node r d (unary program p) (unary program q) := by
  rw [run,nonempty (p := p) (t := encode q 0 + 1)
    (by simp only [tree,pack,clock_code,Q.frameLeft]) (by unfold tree; simp only [pack]; grind),
    nonempty (p := q) (t := 0)
    (by simp only [tree,pack,clock_code,Q.frameLeft]) (by unfold tree; simp only [pack]; grind)]

theorem recode (p : Pf) : unary program (write p) = proof p := by
  induction p <;> simp only [write,proof,leaf,one,two, *]

def read (n : Nat) : Option Pf := do
  let p ← Read.parse (unary program n)
  if write p = n then some p else none

def codec : CodeEncoding Pf where
  encode := write
  decode := read
  decodeEncode p := by simp [read,recode,(Read.parse_ok p _).mpr rfl]
  canonical n p h := by
    obtain ⟨q,_,e⟩ := Option.bind_eq_some_iff.mp h
    split at e
    · cases e
      assumption
    · contradiction

def encoder (k : Nat) :
    Capability.Realization.ProofEncoderRealization (stock k) (proofCodec k) abi codec where
  index := serialFast program
  exact := ⟨check_fastSerial _,fun p => (denote_fastSerial program (write p)).trans (recode p)⟩

/-- A malformed leaf can have a well-formed translation. Input
validation must happen before accepting a translated proof. -/
theorem extraChild (k : Nat) :
    read (tree 2 0 [0]) = none ∧
    abi.denote (encoder k).index (tree 2 0 [0]) = proof .botL := by
  have z : unary program 0 = 0 := leaf 0 0
  have e : unary program (tree 2 0 [0]) = proof .botL := by
    rw [one,z]
    rfl
  constructor
  · simp only [read,e,(Read.parse_ok .botL _).mpr rfl]
    change (if write .botL = tree 2 0 [0] then some Z3Source.Pf.botL else none) = none
    exact ite_eq_right (by decide)
  · exact (denote_fastSerial _ _).trans e

end Forest
namespace Selection
variable (g : Nat)
def trees := treePort (stock (k g)) (proofCodec (k g)) abi Forest.codec
abbrev Encode := Encoding (stock (k g))
instance encodeTrees : At (trees g) (key g) (Fixed (trees g) (Encode g)) :=
  install _ _ _ (Forest.encoder (k g))
end Selection
end OrdinalAnalysisAdapters.Stock
