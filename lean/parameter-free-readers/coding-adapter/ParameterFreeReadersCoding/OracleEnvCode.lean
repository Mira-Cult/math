import ParameterFreeReadersCoding.RelativeTableCellAgreement
import ParameterFreeReadersCoding.CandidateRuntimeCode
import ParameterFreeReadersCoding.LambdaSourceTransitions
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.Code Aperture.KB ParameterFreeReaders.Numeric
open PRSource (graphAtom)
open Candidates (Guard graphGuard envConsPR)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Fixed PR evaluation of a numerical term under a packed numerical
environment, not evaluation of arbitrary formulas or proofs. -/
def bumpPR (k : Nat) (p : PR 1) : PR 1 := Nat.rec p (fun _ q=>inc q) k

theorem bumpExact (k : Nat) (p : PR 1) (e : Nat) : unary (bumpPR k p) e=unary p e+k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [bumpPR,unary,runInc]; change unary (bumpPR k p) e+1=unary p e+(k+1); rw [ih]; omega

def envTermPR : NTerm→PR 1
  | .num n=>Aperture.Code.constant n
  | .var i=>two pathLookupPR (.proj 0) (Aperture.Code.constant i)
  | .shifted i k=>bumpPR (k+1) (two pathLookupPR (.proj 0) (Aperture.Code.constant i))

def envLookup (e n : Nat) : Nat := ((unpack e)[n]?).getD 0

theorem envTermExact (t : NTerm) (e : Nat) :
    unary (envTermPR t) e=t.eval (envLookup e) := by
  cases t with
  | num n=>exact runConstant n _
  | var i=>
    simp only [envTermPR,unary,runTwo,runConstant,PR.eval,NTerm.eval,envLookup]
    exact pathLookupAny e i
  | shifted i k=>
    rw [envTermPR,bumpExact]
    simp only [unary,runTwo,runConstant,PR.eval,NTerm.eval,envLookup]
    rw [pathLookupAny]; change ((unpack e)[i]?).getD 0 + (k+1)=((unpack e)[i]?).getD 0+k+1; omega

theorem envConsExact (e a : Nat) :
    test envConsPR a e=pack (a::unpack e) := by
  unfold test envConsPR
  simp only [runInc,runPair]
  change Aperture.Batch.encode a e+1=_
  simp [pack,pack_unpack]

theorem envConsLookupZero (e a : Nat) : envLookup (test envConsPR a e) 0=a := by
  rw [envConsExact]
  simp [envLookup,unpack_pack]

theorem envConsLookupSucc (e a i : Nat) : envLookup (test envConsPR a e) (i+1)=envLookup e i := by
  rw [envConsExact]
  simp [envLookup,unpack_pack]

/-- Canonical positive key for a finite context: key zero remains
reserved for the root numerical parameter. Tags distinguish Oracle
cells from the finitely many subformula-node cells. -/
def tableKeyPR : PR 2 := inc (pair (.proj 0) (.proj 1))

theorem tableKeyExact (tag e : Nat) :
    test tableKeyPR tag e=Aperture.Batch.encode tag e+1 := by
  unfold tableKeyPR test
  simp [runInc,runPair]

theorem tableKeyInjective (t e t' e' : Nat)
    (h : test tableKeyPR t e=test tableKeyPR t' e') : t=t' ∧ e=e' := by
  rw [tableKeyExact,tableKeyExact] at h
  have h' : Aperture.Batch.encode t e=Aperture.Batch.encode t' e' := by omega
  have hd:=congrArg Aperture.Batch.decode h'
  rw [Aperture.Batch.decoded,Aperture.Batch.decoded] at hd
  exact Prod.mk.inj hd

#print axioms envTermExact
#print axioms tableKeyInjective
end ParameterFreeReaders.Buchholz.ID.ND
