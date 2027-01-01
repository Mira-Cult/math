import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleTie
/-! Actual proof-checked installation of the existing bounded tuple
reader for its syntactically indexed family. This is not the arbitrary
Hilbert proof-to-Small.Closed pass. -/
set_option autoImplicit false
namespace Ground.Tuple
open Aperture.Bridge Ordinal
open scoped Ordinal

def install (wkl : Bool) (n : Nat) (pf : L2Logic.ACA0.Certificate) :
    Option Source.Program :=
  if Source.check wkl (predicate n,pf) then some (predicate n,reader n) else none

theorem installExact (wkl : Bool) (n : Nat) (pf : L2Logic.ACA0.Certificate) :
    (install wkl n pf).isSome = true ↔ Source.accepted wkl (predicate n,pf) := by
  unfold install
  rw [← Source.exact]
  split <;> simp_all

theorem installSound {wkl : Bool} {n : Nat} {pf : L2Logic.ACA0.Certificate} {out : Source.Program}
    (h : install wkl n pf = some out) :
    Source.valid wkl (predicate n,pf) out := by
  unfold install at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h.symm
    exact ⟨(Source.exact _ _).mp ok,rfl,total n⟩
  · contradiction

theorem installRank {wkl : Bool} {n : Nat} {pf : L2Logic.ACA0.Certificate} {c : Ground.Code 0}
    (h : install wkl n pf = some (predicate n,c)) :
    ∃ ok : Cache.Total (test (predicate n)) c,
      outputRank n c ok = ω ^ ((n+1 : Nat) : Ordinal.{0}) := by
  have e := installSound h
  exact ⟨e.2.2,(outputRank_eq n c e.2.2).trans (rank n)⟩

/-- Actual same checked certificate supports a two-coordinate installed
bounded reader with exact chronological rank ω² for both RCA₀ and WKL₀. -/
theorem checkedPairInstall :
    ∃ pf, ∀ wkl, Source.check wkl (predicate 1,pf) = true ∧
      install wkl 1 pf = some (predicate 1,reader 1) ∧
      recordedRank 1 = ω ^ (2 : Ordinal.{0}) := by
  obtain ⟨pf,hr,hw⟩ := Edge.actualPairCheck
  refine ⟨pf,fun wkl=>?_⟩
  have ok : Source.check wkl (predicate 1,pf)=true := by
    cases wkl
    · exact hr
    · exact hw
  exact ⟨ok,by simp [install,ok],recordedRank_eq 1⟩

#print axioms installExact
#print axioms installSound
#print axioms installRank
#print axioms checkedPairInstall
end Ground.Tuple
