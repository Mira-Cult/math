import LaverNativeRawSymbolicPrepare
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
set_option maxHeartbeats 1000000

def nestedEigenMember : Fm := .memN (.var 0) 0
def nestedEigenExists : Fm := .ex .nat nestedEigenMember

def nestedEigenInner : Pf := .exL .nat nestedEigenMember ⟨[],[nestedEigenExists]⟩
  (.exR .nat nestedEigenMember (.num (.var 0))
    (.cut nestedEigenMember (.wkR nestedEigenMember (.id nestedEigenMember)) (.wkL nestedEigenMember (.id nestedEigenMember))))

def nestedEigenSource : Pf := .allR (.set .nat) (.imp nestedEigenExists nestedEigenExists) ⟨[],[]⟩ (.impR nestedEigenInner)
def nestedEigenSeq : Z3Source.Seq := ⟨[],[.all (.set .nat) (.imp nestedEigenExists nestedEigenExists)]⟩
def nestedEigenCtx : Ctx := [0,0]

theorem nestedEigenAccepted : infer nestedEigenCtx nestedEigenSource=some nestedEigenSeq := by decide

theorem nestedEigenTwoSites : getSource nestedEigenSource []=some nestedEigenSource ∧
    getSource nestedEigenSource [0,0]=some nestedEigenInner := by decide

theorem nestedEigenOneCut : sourceCuts nestedEigenSource=1 := by decide

#print axioms nestedEigenAccepted
end LaverNestedTheoryKernel
