import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalActualWKL
import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLRegression
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.WKLFinite
open Ground.Elementary.Functional L2Logic L2Logic.L2 Aperture.Bridge
def insertWKL (p : Form) (c : ACA0.Certificate) : ACA0.Certificate :=
  .mp WKL0.sentence p (.mp p (.imp WKL0.sentence p) (.ax (.k1 p WKL0.sentence)) c)
    (.extra WKL0.sentence)
theorem insertWKLAccepted (p : Form) (c : ACA0.Certificate) (h : RCA0.check true c p=true) :
    RCA0.check true (insertWKL p c) p=true := by
  obtain ⟨r,v,e⟩ := (RCA0.checkExact true c p).mp h
  apply (RCA0.checkExact true _ _).mpr
  exact ⟨⟨⟨trivial,r⟩,trivial⟩,⟨⟨⟨⟨⟨⟨trivial,v⟩,rfl⟩,e⟩,.inr ⟨rfl,rfl⟩⟩,rfl⟩,rfl⟩,rfl⟩

/-- Exercise the actual source compiler on a certificate containing
a literal WKL axiom node, rather than only reclassifying an RCA proof. -/
theorem actualWKLIdentityRegression : ∃ proof : ACA0.Certificate,
    Source.check true (Tuple.identityTest,proof)=true ∧
      ∃ out, actualWKLCompiler.compile (Tuple.identityTest,proof)=some out ∧
      Ground.Cache.Total (test Tuple.identityTest) out.2 := by
  obtain ⟨c,h⟩:=Tuple.identityReader
  let proof := insertWKL (Source.sentence Tuple.identityTest) c
  have ok : Source.check true (Tuple.identityTest,proof)=true :=
    insertWKLAccepted _ _ (h true).1
  let t := actualWKLTerm (Tuple.identityTest,proof) ok
  refine ⟨proof,ok,install Tuple.identityTest t,?_,installTotal (actualWKLTerm_sound _ ok)⟩
  change compile true actualWKLExtract (Tuple.identityTest,proof)=some _
  unfold compile actualWKLExtract
  rw [ite_eq_left ok,dite_eq_left ok]
  rfl
#print axioms insertWKLAccepted
#print axioms actualWKLIdentityRegression
end Ground.Elementary.WKLFinite
