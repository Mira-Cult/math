import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralLeastOutput
import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralBoxMaximum

/-! The exact certified diagonal has a total original arithmetic graph
built from the canonical search receipt and the literal PR readout.
It is not an assertion that a particular unrelated universal
interpreter index has already been verified in the object calculus. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

theorem boxCheckExists (C:CertifiedPrograms) (extra:PALogic.Spec.PA.Form) (d:PR 3)
    (same:∀ e p,C.verify e p=sourceVerifier extra d e p)
    (hd:∀ e x k,d.eval (v3 e x k)=flag e x k) (x:Nat) :
    ∃ w,(boxCheck extra d).eval (v2 x w)=1 := by
  let f:=guardedPoint extra d
  have each (n:Nat) : ∃ k,at3 f n x k=O := by
    rw [show (O:Nat)=1 from rfl]
    let e:=(Aperture.Batch.decode n).1
    let p:=(Aperture.Batch.decode n).2
    have E:F n=e:=by change unary first n=_;rw [runFirst]
    have P':G n=p:=by change unary second n=_;rw [runSecond]
    cases acc:C.verify e p with
    | false=>
      refine ⟨0,?_⟩
      unfold f
      rw [guardedPointModel,E,P']
      have bad:sourceVerifier extra d e p=false:=by rw [←same];exact acc
      have ve:at2 (sourceVerifierLiteral extra d) e p=test (sourceVerifierLiteral extra d) e p:=rfl
      rw [ve,sourceVerifierLiteralExact,bad]
      exact (ite_eq_right (show ¬bit false=(O:Nat) from by decide)).trans rfl
    | true=>
      obtain ⟨k,hk⟩:=(flagTotality e x).mpr (C.sound e p acc x)
      refine ⟨k,?_⟩
      unfold f
      rw [guardedPointModel,E,P']
      have good:sourceVerifier extra d e p=true:=by rw [←same];exact acc
      have ve:at2 (sourceVerifierLiteral extra d) e p=test (sourceVerifierLiteral extra d) e p:=rfl
      rw [ve,sourceVerifierLiteralExact,good]
      have bo:bit true=(O:Nat):=rfl
      have he:at3 d e x k=d.eval (v3 e x k):=by
        change d.eval (push e (push x (push k Fin.elim0)))=_
        congr 1
        funext i
        exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i
      exact (ite_eq_left bo).trans (he.trans ((hd e x k).trans hk))
  have all (N:Nat) : ∃ w,at3 (witnessGuard f) N x w=O := by
    induction N with
    | zero=>exact ⟨0,witnessGuardBase f x 0⟩
    | succ N ih=>
      obtain ⟨w,hw⟩:=ih
      obtain ⟨k,hk⟩:=each N
      exact ⟨updateWord N k w,witnessGuardStep f N x w k hw hk⟩
  obtain ⟨w,hw⟩:=all (Aperture.Batch.encode x x+1)
  refine ⟨w,?_⟩
  have h:at2 (boxCheck extra d) x w=O:=by
    rw [boxCheckModel,boxBoundExact]
    exact hw
  change (boxCheck extra d).eval (push x (push w Fin.elim0))=1 at h
  have e:push x (push w Fin.elim0)=v2 x w:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rwa [e] at h

theorem leastBoxGraphExact (C:CertifiedPrograms) (extra:PALogic.Spec.PA.Form) (d v:PR 3)
    (same:∀ e p,C.verify e p=sourceVerifier extra d e p)
    (hd:∀ e x k,d.eval (v3 e x k)=flag e x k)
    (hv:∀ e x k,v.eval (v3 e x k)=evaluatorValue e x k)
    (x y:Nat) :
    (∃ w,test (leastAccept (boxAccept extra d)) w x=1∧
      (boxOutputProgram extra d v).eval (v2 x w)=y) ↔ y=OrdinalProperties.CertifiedDiagonal.diagonal C x := by
  have acceptExact (w:Nat) : test (boxAccept extra d) w x=(boxCheck extra d).eval (v2 x w) := by
    rw [boxAccept,test,runTwo]
    change test (boxCheck extra d) x w=_
    unfold test
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  constructor
  · rintro ⟨w,hw,hy⟩
    have b:=(leastAcceptExact _ _ _).mp hw
    rw [acceptExact] at b
    exact hy.symm.trans (boxReadoutMatches C extra d v same hd hv x w b.1)
  · intro h
    obtain ⟨w,hw⟩:=boxCheckExists C extra d same hd x
    obtain ⟨w',h'⟩:=leastAcceptExists (boxAccept extra d) x ⟨w,(acceptExact w).trans hw⟩
    have b:=(leastAcceptExact _ _ _).mp h'
    rw [acceptExact] at b
    exact ⟨w',h',(boxReadoutMatches C extra d v same hd hv x w' b.1).trans h.symm⟩

theorem actualTotalDiagonalGraph {T:L2Logic.L2.Form→Prop} (omegaProof:L2Logic.ACA0.Derives T omegaSentence)
    (extra:PALogic.Spec.PA.Form) (d:PR 3) (closed:(extraFormula extra).freeNumVars=[])
    (extraProof:L2Logic.ACA0.Derives T (extraFormula extra)) (C:CertifiedPrograms)
    (same:∀ e p,C.verify e p=sourceVerifier extra d e p)
    (hd:∀ e x k,d.eval (v3 e x k)=flag e x k) :
    ∃ v:PR 3, L2Logic.ACA0.Derives T (leastBoxOutputTotality extra d (boxOutputProgram extra d v)) ∧
      ∀ x y,(∃ w,test (leastAccept (boxAccept extra d)) w x=1∧
        (boxOutputProgram extra d v).eval (v2 x w)=y) ↔ y=OrdinalProperties.CertifiedDiagonal.diagonal C x := by
  obtain ⟨v,hv⟩:=literalValue
  exact ⟨v,omegaLeastBoxOutputTotal omegaProof extra d (boxOutputProgram extra d v) closed extraProof,
    fun x y=>leastBoxGraphExact C extra d v same hd hv x y⟩

#print axioms actualTotalDiagonalGraph
end OrdinalProperties.Goodstein.Coded
