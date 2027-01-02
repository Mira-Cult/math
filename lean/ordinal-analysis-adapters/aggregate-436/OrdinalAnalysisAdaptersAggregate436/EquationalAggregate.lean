import OrdinalAnalysisAdaptersAggregate436.EquationalOpen
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateTraversal
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderFormation OrderPotential OrderGradedTyping
open NativeLongAsk.OrderSemantic NativeLongAsk.OrderSemantic.OpenAggregate

/-- The actual open synthesized operator, after its purely syntactic
ordinary wrapper, interpreted in the independent equational language. -/
def stageExpr (g b:Nat):Ty :=
  match openStageTerm g b with
  | none=>zero
  | some t=>(erase (ordinaryWrapOpen t)).sub parameterSub

theorem actualOpenGenerated {g b:Nat}{t:Term}(ht:openStageTerm g b=some t):
    Generated ((erase (ordinaryWrapOpen t)).sub parameterSub):=by
  unfold openStageTerm at ht
  cases he:(semanticAlgebra g).synth b b openRoot with
  | none=>simp [he] at ht
  | some p=>
    simp [he] at ht
    subst t
    exact pureOpenGenerated (m:=1) (ordinaryWrapOpenG (synthGraded he)) (ordinaryWrapOpenPure p.pure)

theorem stageGenerated (g b:Nat):Generated (stageExpr g b):=by
  unfold stageExpr
  cases he:openStageTerm g b with
  | none=>exact .zero
  | some t=>exact actualOpenGenerated he

theorem stageGood {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}(base:BaseOrders P R)(g b:Nat):
    Good P R (stageExpr g b):=generatedGood base (stageGenerated g b)

def omegaExpr : Ty:=indexedSum (.lam .star one)

theorem omegaGenerated : Generated omegaExpr:=by
  apply Generated.indexed
  intro n
  exact .eq (.symm (.edge (.beta _ _ _))) .one

/-- One actual finite initial aggregate with the conventional
initial omega block and one separator after each synthesized stage. -/
def prefixExpr (g:Nat):Nat→Ty
  | 0=>plus omegaExpr (plus (stageExpr g 0) one)
  | n+1=>plus (prefixExpr g n) (plus (stageExpr g (n+1)) one)

theorem prefixGenerated (g n:Nat):Generated (prefixExpr g n):=by
  induction n with
  | zero=>exact .plus omegaGenerated (.plus (stageGenerated g 0) .one)
  | succ n ih=>exact .plus ih (.plus (stageGenerated g (n+1)) .one)

theorem prefixGood {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}(base:BaseOrders P R)(g n:Nat):
    Good P R (prefixExpr g n):=generatedGood base (prefixGenerated g n)

/-- Exact initial inclusion retaining original bare finite positions. -/
def prefixInclusion {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}(g n:Nat):
    Domain P R (prefixExpr g n)→Domain P R (prefixExpr g (n+1)):=
  fun x=>⟨.left x.val,.left (.refl _) x.property⟩

theorem prefixInclusionExact {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}(g n:Nat)
    (x y:Domain P R (prefixExpr g n)):
    domainLT P R (prefixExpr g (n+1)) (prefixInclusion g n x) (prefixInclusion g n y)↔
      domainLT P R (prefixExpr g n) x y:=by
  constructor
  · intro h;cases h with | left h=>exact h
  · exact Before.left

theorem prefixInclusionInitial {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}(g n:Nat)
    (x:Domain P R (prefixExpr g n))(y:Domain P R (prefixExpr g (n+1)))
    (hy:domainLT P R _ y (prefixInclusion g n x)):
    ∃ a,prefixInclusion g n a=y:=by
  rcases validPlus.mp y.property with ⟨z,e,v⟩|⟨z,e,v⟩
  · exact ⟨⟨z,v⟩,Subtype.ext e.symm⟩
  · change Before R y.val (.left x.val) at hy
    rw [e] at hy;cases hy

#print axioms actualOpenGenerated
#print axioms stageGood
#print axioms prefixGood
#print axioms prefixInclusionInitial
end NativeLongAsk.EquationalOrders
