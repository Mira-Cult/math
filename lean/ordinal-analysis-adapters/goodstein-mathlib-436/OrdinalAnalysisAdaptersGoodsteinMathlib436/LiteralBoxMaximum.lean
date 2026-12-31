import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralBoxHost

/-! Equality of the actual receipt readout to the certified diagonal.
The two numerical pairings enumerate the same finite square; outside
indices are zero in both cases. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open OrdinalProperties.CertifiedDiagonal

theorem prefixMaxLe (f:Nat→Nat→Nat) (x N B:Nat) (h:∀ q<N,f x q≤B) :
    prefixMax f x N≤B := by
  induction N with
  | zero=>exact Nat.zero_le _
  | succ N ih=>
    rw [prefixMax]
    exact max_le (ih (fun q hq=>h q (Nat.lt_succ_of_lt hq))) (h N (Nat.lt_succ_self _))

theorem candidateRejected (C:CertifiedPrograms) (x e p:Nat) (bad:C.verify e p=false) :
    candidate C x e p=0 := by
  have h:candidate C x e p∈guarded C x e p:=Part.get_mem _
  simpa [guarded,bad] using h

theorem boxReadoutMatches (C:CertifiedPrograms) (extra:PALogic.Spec.PA.Form) (d v:PR 3)
    (same:∀ e p,C.verify e p=sourceVerifier extra d e p)
    (hd:∀ e x k,d.eval (v3 e x k)=flag e x k)
    (hv:∀ e x k,v.eval (v3 e x k)=evaluatorValue e x k)
    (x w:Nat) (ok:(boxCheck extra d).eval (v2 x w)=1) :
    (boxOutputProgram extra d v).eval (v2 x w)=OrdinalProperties.CertifiedDiagonal.diagonal C x := by
  rw [boxOutputExact]
  unfold OrdinalProperties.CertifiedDiagonal.diagonal
  congr 1
  let f:=fun x q=>boxPointValue extra d v x w q
  let N:=Aperture.Batch.encode x x+1
  let B:=boxSize x
  apply le_antisymm
  · apply prefixMaxLe
    intro q hq
    let e:=(Aperture.Batch.decode q).1
    let p:=(Aperture.Batch.decode q).2
    by_cases he:e≤x
    · by_cases hp:p≤x
      · cases acc:C.verify e p with
        | false=>
          have bad:sourceVerifier extra d e p=false:=by rw [←same];exact acc
          have z:boxPointValue extra d v x w q=0:=by simp [boxPointValue,e,p,bad]
          rw [z];exact Nat.zero_le _
        | true=>
          have good:=boxPointCorrect C extra d v same hd hv x w q ok hq he hp acc
          rw [good]
          have hlt:Nat.pair e p<boxSize x:=(Nat.pair_lt_max_add_one_sq e p).trans_le (by
            rw [pow_two,boxSize];exact Nat.mul_le_mul (by omega) (by omega))
          have m:=prefixMaxBound (boundedCandidate C) x (Nat.pair e p) (boxSize x) hlt
          have ve:boundedCandidate C x (Nat.pair e p)=candidate C x e p:=by simp [boundedCandidate,boundedF,he,hp]
          rwa [ve] at m
      · have z:boxPointValue extra d v x w q=0:=by simp [boxPointValue,p,hp]
        rw [z];exact Nat.zero_le _
    · have z:boxPointValue extra d v x w q=0:=by simp [boxPointValue,e,he]
      rw [z];exact Nat.zero_le _
  · apply prefixMaxLe
    intro q hq
    let e:=(Nat.unpair q).1
    let p:=(Nat.unpair q).2
    by_cases he:e≤x
    · by_cases hp:p≤x
      · have ve:boundedCandidate C x q=candidate C x e p:=by simp [boundedCandidate,boundedF,e,p,he,hp]
        rw [ve]
        cases acc:C.verify e p with
        | false=>rw [candidateRejected C x e p acc];exact Nat.zero_le _
        | true=>
          let j:=Aperture.Batch.encode e p
          have hlt:j<Aperture.Batch.encode x x+1:=Nat.lt_succ_of_le (Aperture.Batch.encode_mono he hp)
          have de:Aperture.Batch.decode j=(e,p):=Aperture.Batch.decoded e p
          have good:=boxPointCorrect C extra d v same hd hv x w j ok hlt
            (by rw [de];exact he) (by rw [de];exact hp) (by rw [de];exact acc)
          rw [de] at good
          rw [←good]
          exact prefixMaxBound f x j N hlt
      · have z:boundedCandidate C x q=0:=by simp [boundedCandidate,boundedF,p,hp]
        rw [z];exact Nat.zero_le _
    · have z:boundedCandidate C x q=0:=by simp [boundedCandidate,boundedF,e,he]
      rw [z];exact Nat.zero_le _

#print axioms boxReadoutMatches
end OrdinalProperties.Goodstein.Coded
