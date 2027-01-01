import OrdinalAnalysisAdaptersGroundReader436.RestrictedAllTuples
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleInstall
/-! Exact omega^omega calibration of the actual proof-checked indexed
RCA/WKL reader family. Arbitrary source-pass coverage remains separate. -/
set_option autoImplicit false
namespace Ground.Tuple
open Aperture.Bridge Ordinal
open scoped Ordinal

theorem actualTupleSupply (wkl : Bool) (n : Nat) :
    ∃ pf, Source.check wkl (predicate n,pf)=true := by
  obtain ⟨pf,hr,hw⟩:=Edge.allTupleChecks n
  cases wkl
  · exact ⟨pf,hr⟩
  · exact ⟨pf,hw⟩

theorem allCheckedInstall (n : Nat) :
    ∃ pf, ∀ wkl, Source.check wkl (predicate n,pf)=true ∧
      install wkl n pf=some (predicate n,reader n) ∧
      recordedRank n=ω ^ ((n+1 : Nat) : Ordinal.{0}) := by
  obtain ⟨pf,hr,hw⟩:=Edge.allTupleChecks n
  refine ⟨pf,fun wkl=>?_⟩
  have ok : Source.check wkl (predicate n,pf)=true := by cases wkl <;> assumption
  exact ⟨ok,by simp [install,ok],recordedRank_eq n⟩

theorem actualInstalledCofinal (wkl : Bool) (a : Ordinal.{0}) (h : a<ω^ω) :
    ∃ n pf, Source.check wkl (predicate n,pf)=true ∧
      install wkl n pf=some (predicate n,reader n) ∧
      a<recordedRank n := by
  obtain ⟨n,hn⟩:=cofinal a h
  obtain ⟨pf,cert⟩:=allCheckedInstall n
  obtain ⟨ok,inst,_⟩:=cert wkl
  refine ⟨n,pf,ok,inst,?_⟩
  rw [recordedRank,outputRank_eq]
  exact hn

/-- The previous source-calibration theorem no longer needs an assumed
cofinal supply of source derivations. The general pass coverage is a
distinct, still explicit premise. -/
theorem coveredCompilerCofinal (wkl : Bool) (pass : Source.Pass)
    (coverage : Source.Covers wkl pass) (a : Ordinal.{0}) (h : a<ω^ω) :
    ∃ n pf c, ∃ ok : Cache.Total (test (predicate n)) c,
      Source.check wkl (predicate n,pf)=true ∧
      Source.compile wkl pass (predicate n,pf)=some (predicate n,c) ∧
      a<outputRank n c ok :=
  checked_cofinal wkl (actualTupleSupply wkl) pass coverage a h

#print axioms actualTupleSupply
#print axioms allCheckedInstall
#print axioms actualInstalledCofinal
#print axioms coveredCompilerCofinal
end Ground.Tuple
