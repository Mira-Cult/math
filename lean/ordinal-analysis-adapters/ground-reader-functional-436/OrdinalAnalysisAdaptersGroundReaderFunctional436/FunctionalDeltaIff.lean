import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaPoint
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalConjunction
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

abbrev memberAt (x X : Nat) := Form.mem (.var x) X

def deltaMemToP {Γ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) : Pack Γ (shape (.imp (memberAt x X) p)).witness :=
  (Pack.abstract [] Γ (deltaWitness a d v)).append .nil

def deltaPToMem {Γ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness) :
    Pack Γ (shape (.imp p (memberAt x X))).witness :=
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx (W++[]) Γ):=liftRen (W++[]) Γ
  (Pack.abstract (W++[]) Γ
    (deltaReject (a.rename r) (d.rename r) (v.rename r) (u.rename r) (Pack.split W (Pack.args (W++[]) Γ)).1))

def deltaIffOut {Γ p q} (x X : Nat)
    (code : SequentCode Γ [.imp (memberAt x X) p,.imp p (memberAt x X)] (Form.iff (memberAt x X) p))
    (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness) :
    Pack Γ (shape (Form.iff (memberAt x X) p)).witness :=
  code.outAt ((deltaMemToP x X a d v).append ((deltaPToMem x X a d v u).append .nil))

def deltaIffChallenge {Γ p q} (x X : Nat)
    (code : SequentCode Γ [.imp (memberAt x X) p,.imp p (memberAt x X)] (Form.iff (memberAt x X) p))
    (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (c : Pack Γ (shape (Form.iff (memberAt x X) p)).counter) :
    Pack Γ (shape p).witness :=
  let P:=Form.imp (memberAt x X) p
  let Q:=Form.imp p (memberAt x X)
  let req:=code.requestAt ((deltaMemToP x X a d v).append ((deltaPToMem x X a d v u).append .nil)) c
  let qreq:=(Pack.split (shape P).counter req).2
  let w:=(Pack.split (shape Q).counter qreq).1
  (Pack.split (shape p).witness w).1

theorem deltaMemToP_valid {Γ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (e : Env Γ) (ha : a.Valid e)
    (f : Nat→Nat) (ρ : DEnv Γ) (c : Values (shape (.imp (memberAt x X) p)).counter)
    (val : (e.den f ρ).set X ((e.den f ρ).num x)=(deltaTest a d v).den f ρ) :
    holds (e.den f ρ) (.imp (memberAt x X) p) ((deltaMemToP x X a d v).den f ρ) c := by
  change impMatrix (holds (e.den f ρ) (memberAt x X)) (holds (e.den f ρ) p)
    ((deltaMemToP x X a d v).den f ρ) (Values.nil.append c)
  refine (stepImpMatrix (a:=shape (memberAt x X)) (b:=shape p)
    (holds (e.den f ρ) (memberAt x X)) (holds (e.den f ρ) p)
    ((deltaMemToP x X a d v).den f ρ) .nil c).mpr ?_
  unfold deltaMemToP
  erw [Pack.den_append,Values.split_append,Pack.abstract_den]
  intro hp
  have hh : (deltaTest a d v).den f ρ=0 := by
    rw [←val]
    exact hp
  exact deltaWitness_valid a d v e ha f ρ c hh

#print axioms deltaMemToP_valid
end Ground.Elementary.Functional
