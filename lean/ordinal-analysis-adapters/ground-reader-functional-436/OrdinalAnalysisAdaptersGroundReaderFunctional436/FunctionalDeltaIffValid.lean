import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaIff
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaPointExact
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem deltaPToMem_valid {Γ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) (e : Env Γ) (ha : a.Valid e) (hd : d.Valid e)
    (f : Nat→Nat) (ρ : DEnv Γ)
    (val : (e.den f ρ).set X ((e.den f ρ).num x)=(deltaTest a d v).den f ρ)
    (back : holds (e.den f ρ) (.imp q p) (v.den f ρ) ((deltaBackChallenge a d v).den f ρ))
    (forward : holds (e.den f ρ) (.imp p q) (u.den f ρ) ((deltaForwardChallenge a d v u w).den f ρ)) :
    holds (e.den f ρ) (.imp p (memberAt x X)) ((deltaPToMem x X a d v u).den f ρ) ((w.den f ρ).append .nil) := by
  refine (stepImpMatrix (a:=shape p) (b:=shape (memberAt x X)) (holds (e.den f ρ) p)
    (holds (e.den f ρ) (memberAt x X)) ((deltaPToMem x X a d v u).den f ρ) (w.den f ρ) .nil).mpr ?_
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx (W++[]) Γ):=liftRen (W++[]) Γ
  let δ : DEnv (bindCtx (W++[]) Γ):=bindEnv (W++[]) ρ ((w.den f ρ).append .nil)
  let w':=(Pack.split W (Pack.args (W++[]) Γ)).1
  change holds (e.den f ρ) p (w.den f ρ)
    (Values.call (W++[]) (shape p).counter ((Pack.abstract (W++[]) Γ
      (deltaReject (a.rename r) (d.rename r) (v.rename r) (u.rename r) w')).den f ρ) ((w.den f ρ).append .nil)) → _
  erw [Pack.abstract_den]
  have ww : w'.den f δ=w.den f ρ:=by
    have hs:=Pack.den_split W f δ (Pack.args (W++[]) Γ)
    rw [Pack.args_den,Values.split_append] at hs
    exact congrArg Prod.fst hs
  rw [deltaRejectRename a d v u w w' r f ρ δ (fun {_} i=>liftRen_den (W++[]) Γ ρ ((w.den f ρ).append .nil) i) ww]
  intro hp
  change (e.den f ρ).set X ((e.den f ρ).num x)=0
  rw [val]
  exact Classical.byContradiction (fun ht=>deltaReject_valid a d v u w e ha hd f ρ ht back forward hp)

theorem deltaIff_valid {Γ p q} (x X : Nat) (e : Env Γ)
    (code : SequentCode Γ [.imp (memberAt x X) p,.imp p (memberAt x X)] (Form.iff (memberAt x X) p))
    (sound : code.Valid e) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (ha : a.Valid e) (hd : d.Valid e)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (c : Pack Γ (shape (Form.iff (memberAt x X) p)).counter)
    (f : Nat→Nat) (ρ : DEnv Γ)
    (val : (e.den f ρ).set X ((e.den f ρ).num x)=(deltaTest a d v).den f ρ)
    (back : holds (e.den f ρ) (.imp q p) (v.den f ρ) ((deltaBackChallenge a d v).den f ρ))
    (forward : holds (e.den f ρ) (.imp p q) (u.den f ρ)
      ((deltaForwardChallenge a d v u (deltaIffChallenge x X code a d v u c)).den f ρ)) :
    holds (e.den f ρ) (Form.iff (memberAt x X) p) ((deltaIffOut x X code a d v u).den f ρ) (c.den f ρ) := by
  let P:=Form.imp (memberAt x X) p
  let Q:=Form.imp p (memberAt x X)
  let m:=deltaMemToP x X a d v
  let j:=deltaPToMem x X a d v u
  let z:=m.append (j.append .nil)
  let req:=code.requestAt z c
  let py:=(Pack.split (shape P).counter req).1
  let qy:=(Pack.split (shape Q).counter (Pack.split (shape P).counter req).2).1
  let w:=deltaIffChallenge x X code a d v u c
  have qw : qy.den f ρ=(w.den f ρ).append .nil := by
    have eq:=Pack.den_split (shape p).witness f ρ qy
    have left : w.den f ρ=(Values.split (shape p).witness (qy.den f ρ)).1:=congrArg Prod.fst eq
    rw [left]
    have right : (Values.split (shape p).witness (qy.den f ρ)).2=Values.nil:=by
      generalize (Values.split (shape p).witness (qy.den f ρ)).2=z
      cases z
      rfl
    rw [←right]
    exact (Values.append_split (shape p).witness (qy.den f ρ)).symm
  have mp:=deltaMemToP_valid x X a d v e ha f ρ (py.den f ρ) val
  have pq:=deltaPToMem_valid x X a d v u w e ha hd f ρ val back forward
  erw [←qw] at pq
  have applyValid:=sound f ρ (z.den f ρ) (c.den f ρ)
  change holds (e.den f ρ) (Form.iff (memberAt x X) p) ((code.outAt z).den f ρ) (c.den f ρ)
  rw [SequentCode.outAtExact]
  apply applyValid
  erw [←SequentCode.requestAtExact]
  change contextHolds (e.den f ρ) [P,Q] (z.den f ρ) (req.den f ρ)
  rw [show z.den f ρ=(m.den f ρ).append ((j.den f ρ).append .nil) by unfold z; rw [Pack.den_append,Pack.den_append]; rfl]
  unfold contextHolds
  erw [Values.split_append]
  change holds (e.den f ρ) P (m.den f ρ) (Values.split (shape P).counter (req.den f ρ)).1 ∧
    contextHolds (e.den f ρ) [Q] ((j.den f ρ).append .nil) (Values.split (shape P).counter (req.den f ρ)).2
  unfold contextHolds
  erw [Values.split_append]
  have eq1:=Pack.den_split (shape P).counter f ρ req
  have eq2:=Pack.den_split (shape Q).counter f ρ (Pack.split (shape P).counter req).2
  have a1 : py.den f ρ=(Values.split (shape P).counter (req.den f ρ)).1 := congrArg Prod.fst eq1
  have a2 : (Pack.split (shape P).counter req).2.den f ρ=(Values.split (shape P).counter (req.den f ρ)).2 := congrArg Prod.snd eq1
  have a3 : qy.den f ρ=(Values.split (shape Q).counter ((Pack.split (shape P).counter req).2.den f ρ)).1 := congrArg Prod.fst eq2
  rw [a2] at a3
  change holds (e.den f ρ) P (m.den f ρ) (Values.split (shape P).counter (req.den f ρ)).1 ∧
    holds (e.den f ρ) Q (j.den f ρ) (Values.split (shape Q).counter (Values.split (shape P).counter (req.den f ρ)).2).1 ∧ True
  exact ⟨Eq.mp (congrArg (fun z=>holds (e.den f ρ) P (m.den f ρ) z) a1) mp,
    Eq.mp (congrArg (fun z=>holds (e.den f ρ) Q (j.den f ρ) z) a3) pq,True.intro⟩

#print axioms deltaPToMem_valid
#print axioms deltaIff_valid
end Ground.Elementary.Functional
