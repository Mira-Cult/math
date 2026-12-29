import SourceProofTransport.Source.StockCompGoodRosters
import SourceProofTransport.Source.StockExtClosedGrammar

/-! The two actual Good obligations are discharged by the opened lower
relation (forward target y, reverse target x), never by the Cov Tree. -/
namespace StockCompNatNeed
open Z3Source RichGentzen RichGentzen.Signed
open StockCompSourceEntrance StockCompGoodRosters
open StockSealedRelationTermSelf StockScopedDescMove StockScopedDescChildren

def sign (r : StockTheoryLeafEnvelope.Request) (a : Fm) : Desc :=
  .read (x r .nat a) (y r .nat a) 11

def need (r : StockTheoryLeafEnvelope.Request) (a : Fm) (v : Bool) : Request :=
  let d := sign r a
  ⟨.nat,.good,(if v then .trans d (.sym d) else .trans (.sym d) d),Lo r .nat a v,0⟩

theorem rank0 {r : StockTheoryLeafEnvelope.Request} {a : Fm} (h : Original r .nat a) (v : Bool) :
    ∃ p, StockBucketTinyProof.NatPremises r.context.length (need r a v) p := by
  obtain ⟨tx,ty,wf,_⟩ := scopes h v
  have xx : Scoped r.context.length .nat (Lo r .nat a v) 0 (sign r a) (x r .nat a) (y r .nat a) :=
    .read tx ty (exactPorts r .nat a v).2.1
  have out : Scoped r.context.length .nat (Lo r .nat a v) 0 (need r a v).d (u r .nat a v) (u r .nat a v) := by
    cases v
    · exact .trans (.sym xx) xx
    · exact .trans xx (.sym xx)
  have code : Code r.context.length (need r a v) :=
    ⟨u r .nat a v,u r .nat a v,E.number (u r .nat a v),out,rfl,rfl⟩
  exact (StockExtClosedGrammar.exactGround h.level wf code rfl).2

end StockCompNatNeed
