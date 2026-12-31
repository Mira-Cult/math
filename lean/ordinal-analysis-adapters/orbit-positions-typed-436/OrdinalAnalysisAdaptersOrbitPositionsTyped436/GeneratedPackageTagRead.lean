import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageTagAnswer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat}

def rawChildTag (u : Term) : Term := .app (.spec u CN)
    (.gen .star (.gen .star (.lam (M (.var 1) (.var 0))
      (rawProject (MFields (.var 1) (.var 0)) CN 11 (.var 0)))))

theorem rawChildTagTerm (u : Tm g [] [] U) : (childTag u).term=rawChildTag u.term := rfl

theorem rawChildTagRead (m : Term) (hm : Value m) :
    Silent (rawChildTag (rawUPack m)) (rawProject (MFields PL L) CN 11 m) := by
  unfold rawChildTag
  exact rawUReceiveSilent m _ CN hm

theorem taggedChildTag {a : Nat} {u : Term} (h : TaggedPackage a u) : NumRep a (rawChildTag u) := by
  obtain ⟨m,hm,e,r⟩:=h
  apply numRepPrefix _ r
  exact silentTrans (silentAppL (silentSpec e CN) _) (rawChildTagRead m hm)

theorem generatedTagRead (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
    (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    NumRep d.tag (childTag (generatedPackage tree valid before)).term := by
  rw [rawChildTagTerm]
  exact taggedChildTag (generatedPackageTag valid before tree d r)

#print axioms generatedTagRead
end NativeLongAsk.IterativeCollapseTerms
