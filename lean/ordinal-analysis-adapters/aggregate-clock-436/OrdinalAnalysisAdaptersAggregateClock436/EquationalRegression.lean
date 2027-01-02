import OrdinalAnalysisAdaptersAggregateClock436.EquationalNumericLinear
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk

def two : Ty:=plus one one
def testFamily : Ty:=.lam .star (power two)
def testExpression : Ty:=indexedSum testFamily

theorem testGenerated : Generated testExpression:=by
  apply Generated.indexed
  intro n
  exact .eq (.symm (.edge (.beta _ _ _))) (.power (.plus .one .one))

def testWord : AddressReceipt:=
  .word two (.edge (.beta .star (power two) (num 2)))
    [.right one one (.refl two) (.unit (.refl one)),
     .left one one (.refl two) (.unit (.refl one))]
def testReceipt : AddressReceipt:=
  .index testFamily 2 (.refl testExpression) testWord

def testPosition : Position:=.index 2 (.word [.right .unit,.left .unit])

theorem testReceiptReads :
    testReceipt.read (fun _ _=>false) (fun _ a b=>decide (a<b)) testExpression=some testPosition:=by
  simp [testReceipt,testWord,testExpression,testPosition,testFamily,two,AddressReceipt.read,readList,EqReceipt.accept,EqReceipt.read,EdgeReceipt.ends,sortedBool,beforeBool,power,plus,one,tag,Ty.plug,Ty.sub,Ty.upSub]

#print axioms testGenerated
#print axioms testReceiptReads
end NativeLongAsk.EquationalOrders
