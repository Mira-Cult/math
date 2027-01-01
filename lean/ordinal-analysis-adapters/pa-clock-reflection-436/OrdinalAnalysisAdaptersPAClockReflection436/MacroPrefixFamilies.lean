import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrefixCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
/-- Generic compiled row selectors, exact PR AST with fixed static
stage tables. All four axiom prefixes retain original raw source
arguments and original side sequent in `macroNode`. -/
def stageUnary (rows:List (Nat×PR 1)):PR 1:=chooseStage stageP rows .zero
def stageBinary (rows:List (Nat×PR 2)):PR 2:=chooseStage (one stageP (.proj 0)) rows .zero

def validFieldsCode (root:PR 1)(forms:List (PR 1))(limit:Nat)(extra:PR 1):PR 1:=
  allBits ((ltIf stageP (constant limit) (constant 1) .zero)::(two memberPR' (positivePR root) baseP)::extra::forms.map (one formHeightPR))

/- Fixed finite prefix K2: stages0–2 positive implications; stage3
negative A, stage4 negative Q→R, stage5 negative B. Earlier nonzero
and zero branch replies can be recomputed canonically because those
conjunctions distinguish only zero vs nonzero. -/
namespace K2

def A :PR 1:=imp aP (imp bP cP)
def B :PR 1:=imp aP bP
def C :PR 1:=imp aP cP
def rootPR :PR 1:=imp A (imp B C)
def w1 :PR 1:=two disjExtendPR rootPR baseP
def w2 :PR 1:=two disjExtendPR (imp B C) w1
def w3 :PR 1:=two disjExtendPR C w2
def w4 :PR 1:=Aperture.Code.three conjExtendPR A w3 (constant 1)
def w5 :PR 1:=Aperture.Code.three conjExtendPR (imp bP cP) w4 .zero
def endPR :PR 1:=stageUnary [(0,baseP),(1,w1),(2,w2),(3,w3),(4,w4),(5,w5)]
def principalPR :PR 1:=stageUnary [(0,positivePR rootPR),(1,positivePR (imp B C)),(2,positivePR C),(3,negativePR A),(4,negativePR (imp bP cP)),(5,negativePR B)]
def rulePR :PR 2:=macroRuleView (one principalPR (.proj 0)) .zero (.proj 1)
def stepPR :PR 2:=
  let p:=PR.proj (0:Fin 2);let i:=PR.proj (1:Fin 2)
  let w:=macroExpand (one principalPR p) .zero i (one endPR p)
  let c (s:Nat):PR 2:=continueMacro p (constant s) .zero
  let a:=exitIdentity (one aP p) w;let b:=exitIdentity (one bP p) w;let d:=exitIdentity (one cP p) w
  stageBinary [(0,c 1),(1,c 2),(2,c 3),(3,chooseZero i a (c 4)),(4,chooseZero i (c 5) d),(5,chooseZero i a b)]
def countPR :PR 1:=macroCountCode rootPR stageP
def guardPR :PR 1:=validFieldsCode rootPR [aP,bP,cP] 6 (constant 1)
end K2

namespace K3
def A :PR 1:=imp (PALogic.Spec.PA.Certificate.NumericalCheck.neg bP) (PALogic.Spec.PA.Certificate.NumericalCheck.neg aP)
def B :PR 1:=imp aP bP
def rootPR :PR 1:=imp A B
def w1 :PR 1:=two disjExtendPR rootPR baseP
def w2 :PR 1:=two disjExtendPR B w1
def w3 :PR 1:=Aperture.Code.three conjExtendPR A w2 saveP
def endPR :PR 1:=stageUnary [(0,baseP),(1,w1),(2,w2),(3,w3)]
def principalPR :PR 1:=stageUnary [(0,positivePR rootPR),(1,positivePR B),(2,negativePR A),
  (3,chooseZero saveP (positivePR (PALogic.Spec.PA.Certificate.NumericalCheck.neg bP)) (negativePR (PALogic.Spec.PA.Certificate.NumericalCheck.neg aP)))]
def rulePR :PR 2:=macroRuleView (one principalPR (.proj 0)) .zero (.proj 1)
def stepPR :PR 2:=
  let p:=PR.proj (0:Fin 2);let i:=PR.proj (1:Fin 2)
  let w:=macroExpand (one principalPR p) .zero i (one endPR p)
  stageBinary [(0,continueMacro p (constant 1) .zero),(1,continueMacro p (constant 2) .zero),
    (2,continueMacro p (constant 3) i),(3,exitIdentity (chooseZero (one saveP p) (one bP p) (one aP p)) w)]
def countPR :PR 1:=macroCountCode rootPR stageP
def guardPR :PR 1:=validFieldsCode rootPR [aP,bP] 4 (constant 1)
end K3

namespace AllDist
/-- a=bound name, b/c=raw bodies. Stage2 records the universal numeral;
stages3/4 use the very same witness. -/
def A :PR 1:=all aP (imp bP cP)
def B :PR 1:=all aP bP
def C :PR 1:=all aP cP
def rootPR :PR 1:=imp A (imp B C)
def w1 :PR 1:=two disjExtendPR rootPR baseP
def w2 :PR 1:=two disjExtendPR (imp B C) w1
def w3 :PR 1:=Aperture.Code.three quantExtendPR (positivePR C) w2 saveP
def w4 :PR 1:=Aperture.Code.three quantExtendPR (negativePR B) w3 saveP
def w5 :PR 1:=Aperture.Code.three quantExtendPR (negativePR A) w4 saveP
def endPR :PR 1:=stageUnary [(0,baseP),(1,w1),(2,w2),(3,w3),(4,w4),(5,w5)]
def bi :PR 1:=instNumeralRawCode aP bP saveP
def ci :PR 1:=instNumeralRawCode aP cP saveP
def principalPR :PR 1:=stageUnary [(0,positivePR rootPR),(1,positivePR (imp B C)),(2,positivePR C),(3,negativePR B),(4,negativePR A),(5,negativePR (imp bi ci))]
def witnessPR :PR 2:=stageBinary [(2,.proj 1),(3,one saveP (.proj 0)),(4,one saveP (.proj 0))]
def rulePR :PR 2:=macroRuleView (one principalPR (.proj 0)) witnessPR (.proj 1)
def stepPR :PR 2:=
  let p:=PR.proj (0:Fin 2);let i:=PR.proj (1:Fin 2)
  let w:=macroExpand (one principalPR p) witnessPR i (one endPR p)
  stageBinary [(0,continueMacro p (constant 1) .zero),(1,continueMacro p (constant 2) .zero),
    (2,continueMacro p (constant 3) i),(3,continueMacro p (constant 4) (one saveP p)),
    (4,continueMacro p (constant 5) (one saveP p)),(5,exitIdentity (chooseZero i (one bi p) (one ci p)) w)]
def countPR :PR 1:=macroCountCode rootPR stageP
def guardPR :PR 1:=validFieldsCode rootPR [bP,cP] 6 (constant 1)
end AllDist

namespace AllVacuous
/-- a=bound name, b=raw formula with variable absent. -/
def C :PR 1:=all aP bP
def rootPR :PR 1:=imp bP C
def w1 :PR 1:=two disjExtendPR rootPR baseP
def endPR :PR 1:=stageUnary [(0,baseP),(1,w1)]
def principalPR :PR 1:=stageUnary [(0,positivePR rootPR),(1,positivePR C)]
def rulePR :PR 2:=macroRuleView (one principalPR (.proj 0)) (.proj 1) (.proj 1)
def stepPR :PR 2:=
  let p:=PR.proj (0:Fin 2);let i:=PR.proj (1:Fin 2)
  let w:=macroExpand (one principalPR p) i i (one endPR p)
  stageBinary [(0,continueMacro p (constant 1) .zero),(1,exitIdentity (one bP p) w)]
def countPR :PR 1:=macroCountCode rootPR stageP
def guardPR :PR 1:=validFieldsCode rootPR [bP] 2 (eqIf (two freePR bP aP) .zero (constant 1) .zero)
end AllVacuous

end PALogic.Spec.PA.Signed.MacroPrefix
