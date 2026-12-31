import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessDatum
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open Denumerable Encodable

def pickWitnessSide (side : Bool) (p : Nat) : Nat :=
  if side then p.unpair.2 else p.unpair.1

theorem pickWitnessSideComp (side : Bool) : Computable (pickWitnessSide side) := by
  cases side
  · exact Computable.fst.comp Computable.unpair
  · exact Computable.snd.comp Computable.unpair

/-- The universal witness transformer actually reads the registered
branch-dictionary evidence, applies the selected source/target witness,
then applies the appropriate branch join transformer. -/
def universalWitnessRuntime (side : Bool) (J w d : Nat) : Part Nat :=
  (evalIndex J d).bind fun p=>
    (evalIndex w d).bind fun u=>evalIndex (pickWitnessSide side p) u

theorem universalWitnessPartrec (side : Bool) :
    Partrec (fun p : (Nat×Nat)×Nat => universalWitnessRuntime side p.1.1 p.1.2 p.2) := by
  have h₁ : Partrec (fun p : (Nat×Nat)×Nat=>evalIndex p.1.1 p.2) :=
    evalIndexPartrec.comp (Computable.fst.comp Computable.fst) Computable.snd
  have h₂ : Partrec (fun q : ((Nat×Nat)×Nat)×Nat => evalIndex q.1.1.2 q.1.2) :=
    evalIndexPartrec.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.fst)
  have h₃ : Partrec (fun r : (((Nat×Nat)×Nat)×Nat)×Nat => evalIndex (pickWitnessSide side r.1.2) r.2) :=
    evalIndexPartrec.comp ((pickWitnessSideComp side).comp (Computable.snd.comp Computable.fst)) Computable.snd
  exact Partrec.bind h₁ (Partrec.bind h₂ h₃.to₂).to₂

theorem universalWitnessPackedPartrec (side : Bool) :
    Partrec₂ (fun (q d : Nat)=>universalWitnessRuntime side q.unpair.1 q.unpair.2 d) := by
  have h := (universalWitnessPartrec side).comp
    ((Computable.unpair.comp Computable.fst).pair Computable.snd : Computable (fun p : Nat×Nat => (p.1.unpair,p.2)))
  exact h.to₂

theorem universalWitnessRuntimeCode (side : Bool) : ∃ c : RCode,
    ∀ J w d,c.eval (Nat.pair (Nat.pair J w) d)=universalWitnessRuntime side J w d := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr (universalWitnessPackedPartrec side))
  exact ⟨c,fun J w d=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

noncomputable def universalWitnessValueCode (side : Bool) (J w : Nat) : RCode :=
  (Classical.choose (universalWitnessRuntimeCode side)).curry (Nat.pair J w)

theorem universalWitnessValueCodeEval (side : Bool) (J w d : Nat) :
    (universalWitnessValueCode side J w).eval d=universalWitnessRuntime side J w d := by
  unfold universalWitnessValueCode
  rw [Nat.Partrec.Code.eval_curry]
  exact Classical.choose_spec (universalWitnessRuntimeCode side) J w d

theorem universalWitnessValueCodePrim (side : Bool) : Primrec₂ (universalWitnessValueCode side) :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec₂.natPair

theorem universalWitnessMakerCode (side : Bool) : ∃ c : RCode,∀ J w,
    c.eval (Nat.pair J w)=Part.some (Encodable.encode (universalWitnessValueCode side J w)) := by
  have h : Computable₂ (fun J w=>Encodable.encode (universalWitnessValueCode side J w)) :=
    Primrec.encode.to_comp.comp₂ (universalWitnessValueCodePrim side).to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr (show Partrec₂ (fun J w=>Part.some (Encodable.encode (universalWitnessValueCode side J w))) from h))
  exact ⟨c,fun J w=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

noncomputable def universalWitnessCode (side : Bool) (J : Nat) : RCode :=
  (Classical.choose (universalWitnessMakerCode side)).curry J

theorem universalWitnessCodeEval (side : Bool) (J w : Nat) :
    (universalWitnessCode side J).eval w=Part.some (Encodable.encode (universalWitnessValueCode side J w)) := by
  unfold universalWitnessCode
  rw [Nat.Partrec.Code.eval_curry]
  exact Classical.choose_spec (universalWitnessMakerCode side) J w

theorem universalWitnessCodePrim (side : Bool) : Primrec (universalWitnessCode side) :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

theorem universalWitnessLeftRun {J w d u z : Nat} {l r : RCode}
    (hj : Nat.pair (Encodable.encode l) (Encodable.encode r) ∈ evalIndex J d)
    (hw : u∈evalIndex w d) (hz : z∈l.eval u) :
    z∈evalIndex (Encodable.encode (universalWitnessValueCode false J w)) d := by
  rw [evalIndexCode,universalWitnessValueCodeEval]
  refine Part.mem_bind hj (Part.mem_bind hw ?_)
  rw [pickWitnessSide,show (if false then (Nat.pair (Encodable.encode l) (Encodable.encode r)).unpair.2
    else (Nat.pair (Encodable.encode l) (Encodable.encode r)).unpair.1)=Encodable.encode l from by simp [Nat.unpair_pair],evalIndexCode]
  exact hz

theorem universalWitnessRightRun {J w d u z : Nat} {l r : RCode}
    (hj : Nat.pair (Encodable.encode l) (Encodable.encode r) ∈ evalIndex J d)
    (hw : u∈evalIndex w d) (hz : z∈r.eval u) :
    z∈evalIndex (Encodable.encode (universalWitnessValueCode true J w)) d := by
  rw [evalIndexCode,universalWitnessValueCodeEval]
  refine Part.mem_bind hj (Part.mem_bind hw ?_)
  rw [pickWitnessSide,show (if true then (Nat.pair (Encodable.encode l) (Encodable.encode r)).unpair.2
    else (Nat.pair (Encodable.encode l) (Encodable.encode r)).unpair.1)=Encodable.encode r from by simp [Nat.unpair_pair],evalIndexCode]
  exact hz

#print axioms universalWitnessPartrec
#print axioms universalWitnessCodePrim
#print axioms universalWitnessLeftRun
end NativeLongAsk.OrderSemantic