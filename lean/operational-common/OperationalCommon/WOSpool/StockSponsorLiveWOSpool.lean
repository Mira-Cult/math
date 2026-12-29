import OperationalCommon.WOIssue.StockSponsorLiveWOIssue
import OperationalCommon.Transport.StockInferVisitBound


/-!
**Search terms** · stream one original inference at a time | nonrecursive symbols,
including binder side sequents, both premise slots in order. Popping a symbol
rebuilds exactly the constructor of the emitted proof.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Spool
open StockInferVisitBound (nodes)

inductive Op where
  | id (a : Fm)
  | botL
  | wkL (a : Fm)
  | wkR (a : Fm)
  | ctrL
  | ctrR
  | unfocusL (k : Nat)
  | unfocusR (k : Nat)
  | cut (a : Fm)
  | negL
  | negR
  | impL
  | impR
  | andL1 (b : Fm)
  | andL2 (a : Fm)
  | andR
  | orL
  | orR1 (b : Fm)
  | orR2 (a : Fm)
  | allL (s : SortTy) (body : Fm) (w : Tm)
  | allR (s : SortTy) (body : Fm) (side : Seq)
  | exR (s : SortTy) (body : Fm) (w : Tm)
  | exL (s : SortTy) (body : Fm) (side : Seq)
  | comp (elem : SortTy) (phi : Fm)
  | ext (elem : SortTy)
  | ind (phi : Fm)
  | eqRefl (s : SortTy) (t : Tm)
  | eqSubst (s : SortTy) (t1 t2 : Tm) (phi : Fm)
  | pa (ax : PAAxiom)

abbrev State := List Pf × List Op

def send : State → State
  | (.id a::ps,l) => (ps,.id a::l)
  | (.botL::ps,l) => (ps,.botL::l)
  | (.wkL a p::ps,l) => (p::ps,.wkL a::l)
  | (.wkR a p::ps,l) => (p::ps,.wkR a::l)
  | (.ctrL p::ps,l) => (p::ps,.ctrL::l)
  | (.ctrR p::ps,l) => (p::ps,.ctrR::l)
  | (.unfocusL k p::ps,l) => (p::ps,.unfocusL k::l)
  | (.unfocusR k p::ps,l) => (p::ps,.unfocusR k::l)
  | (.cut a pL pR::ps,l) => (pL::pR::ps,.cut a::l)
  | (.negL p::ps,l) => (p::ps,.negL::l)
  | (.negR p::ps,l) => (p::ps,.negR::l)
  | (.impL p1 p2::ps,l) => (p1::p2::ps,.impL::l)
  | (.impR p::ps,l) => (p::ps,.impR::l)
  | (.andL1 b p::ps,l) => (p::ps,.andL1 b::l)
  | (.andL2 a p::ps,l) => (p::ps,.andL2 a::l)
  | (.andR p1 p2::ps,l) => (p1::p2::ps,.andR::l)
  | (.orL p1 p2::ps,l) => (p1::p2::ps,.orL::l)
  | (.orR1 b p::ps,l) => (p::ps,.orR1 b::l)
  | (.orR2 a p::ps,l) => (p::ps,.orR2 a::l)
  | (.allL s body w p::ps,l) => (p::ps,.allL s body w::l)
  | (.allR s body side p::ps,l) => (p::ps,.allR s body side::l)
  | (.exR s body w p::ps,l) => (p::ps,.exR s body w::l)
  | (.exL s body side p::ps,l) => (p::ps,.exL s body side::l)
  | (.comp elem phi::ps,l) => (ps,.comp elem phi::l)
  | (.ext elem::ps,l) => (ps,.ext elem::l)
  | (.ind phi::ps,l) => (ps,.ind phi::l)
  | (.eqRefl s t::ps,l) => (ps,.eqRefl s t::l)
  | (.eqSubst s t1 t2 phi::ps,l) => (ps,.eqSubst s t1 t2 phi::l)
  | (.pa ax::ps,l) => (ps,.pa ax::l)
  | s => s

def receive : State → State
  | (ps,.id a::l) => (.id a::ps,l)
  | (ps,.botL::l) => (.botL::ps,l)
  | (p::ps,.wkL a::l) => (.wkL a p::ps,l)
  | (p::ps,.wkR a::l) => (.wkR a p::ps,l)
  | (p::ps,.ctrL::l) => (.ctrL p::ps,l)
  | (p::ps,.ctrR::l) => (.ctrR p::ps,l)
  | (p::ps,.unfocusL k::l) => (.unfocusL k p::ps,l)
  | (p::ps,.unfocusR k::l) => (.unfocusR k p::ps,l)
  | (pL::pR::ps,.cut a::l) => (.cut a pL pR::ps,l)
  | (p::ps,.negL::l) => (.negL p::ps,l)
  | (p::ps,.negR::l) => (.negR p::ps,l)
  | (p1::p2::ps,.impL::l) => (.impL p1 p2::ps,l)
  | (p::ps,.impR::l) => (.impR p::ps,l)
  | (p::ps,.andL1 b::l) => (.andL1 b p::ps,l)
  | (p::ps,.andL2 a::l) => (.andL2 a p::ps,l)
  | (p1::p2::ps,.andR::l) => (.andR p1 p2::ps,l)
  | (p1::p2::ps,.orL::l) => (.orL p1 p2::ps,l)
  | (p::ps,.orR1 b::l) => (.orR1 b p::ps,l)
  | (p::ps,.orR2 a::l) => (.orR2 a p::ps,l)
  | (p::ps,.allL s body w::l) => (.allL s body w p::ps,l)
  | (p::ps,.allR s body side::l) => (.allR s body side p::ps,l)
  | (p::ps,.exR s body w::l) => (.exR s body w p::ps,l)
  | (p::ps,.exL s body side::l) => (.exL s body side p::ps,l)
  | (ps,.comp elem phi::l) => (.comp elem phi::ps,l)
  | (ps,.ext elem::l) => (.ext elem::ps,l)
  | (ps,.ind phi::l) => (.ind phi::ps,l)
  | (ps,.eqRefl s t::l) => (.eqRefl s t::ps,l)
  | (ps,.eqSubst s t1 t2 phi::l) => (.eqSubst s t1 t2 phi::ps,l)
  | (ps,.pa ax::l) => (.pa ax::ps,l)
  | s => s

def weight (q : List Pf) := (q.map nodes).sum

theorem empty (q : List Pf) (h : weight q = 0) : q = [] := by
  cases q with
  | nil => rfl
  | cons p l =>
    have b := StockInferVisitBound.positive p
    simp [weight] at h
    omega

theorem pop (p : Pf) (q : List Pf) (l : List Op) :
    receive (send (p::q,l)) = (p::q,l) ∧
    weight (send (p::q,l)).1 + 1 = weight (p::q) ∧
    (send (p::q,l)).2.length = l.length+1 := by
  cases p <;> exact ⟨rfl,by simp [weight,send,nodes] <;> omega,rfl⟩

#print axioms pop

end Spool

end Reserve

end StockSponsor.Live.WOEditor
