import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralBoxReadout

/-! Standard numerical interpretation of the literal finite-box receipt.
The box uses Cantor pairing internally; its finite maximum agrees with
the square-box diagonal independently of the enumeration order. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

private theorem stdAt1 (p:PR 1) (x:Nat) : at1 p x=unary p x := rfl
private theorem stdAt2 (p:PR 2) (x y:Nat) : at2 p x y=test p x y := rfl

private theorem stdAt3 (p:PR 3) (a b c:Nat) : at3 p a b c=p.eval (v3 a b c) := by
  change p.eval (push a (push b (push c Fin.elim0)))=p.eval (v3 a b c)
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i

private theorem stdV2 (p:PR 2) (a b:Nat) : at2 p a b=p.eval (v2 a b) := by
  change p.eval (push a (push b Fin.elim0))=p.eval (v2 a b)
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i

theorem boxCheckModel {M:Type} [Ops M] [Model M] (extra:PALogic.Spec.PA.Form) (d:PR 3) (x w:M) :
    at2 (boxCheck extra d) x w=at3 (witnessGuard (guardedPoint extra d)) (at1 boxBound x) x w := by
  unfold at2
  rw [boxCheck,threeEActual,oneE,Equations.proj,Equations.proj]
  rfl

theorem boxBoundExact (x:Nat) : at1 boxBound x=Aperture.Batch.encode x x+1 := by
  rw [stdAt1]
  unfold unary boxBound
  rw [runInc,runPair]
  rfl

theorem boxWitnessFlag (extra:PALogic.Spec.PA.Form) (d:PR 3) (x w q:Nat)
    (ok:(boxCheck extra d).eval (v2 x w)=1) (inBox:q<Aperture.Batch.encode x x+1)
    (accepted:sourceVerifier extra d (Aperture.Batch.decode q).1 (Aperture.Batch.decode q).2=true) :
    d.eval (v3 (Aperture.Batch.decode q).1 x (test lookupLiteral w q))=1 := by
  have hk:at2 (boxCheck extra d) x w=O:=by rw [stdV2];exact ok
  rw [boxCheckModel,boxBoundExact] at hk
  have lt:q<ₚ(Aperture.Batch.encode x x+1):=by
    unfold LTh LEq subM
    rw [stdAt2,runMinus]
    change q+1-(Aperture.Batch.encode x x+1)=0
    omega
  have h:at3 (guardedPoint extra d) q x (lookupM w q)=O:=
    (witnessGuardIff _ _ _ _).mp hk q lt
  rw [guardedPointModel] at h
  have f:F q=(Aperture.Batch.decode q).1:=by change at1 first q=_;rw [stdAt1,runFirst]
  have g:G q=(Aperture.Batch.decode q).2:=by change at1 second q=_;rw [stdAt1,runSecond]
  have loo:lookupM w q=test lookupLiteral w q:=stdAt2 _ _ _
  rw [f,g,loo,stdAt2,sourceVerifierLiteralExact,accepted] at h
  have bo:bit true=(O:Nat):=rfl
  have h' : at3 d (Aperture.Batch.decode q).1 x (test lookupLiteral w q)=O :=
    (ite_eq_left bo).symm.trans h
  rw [stdAt3] at h'
  exact h' 

theorem boxPointCorrect (C:CertifiedPrograms) (extra:PALogic.Spec.PA.Form) (d v:PR 3)
    (same:∀ e p,C.verify e p=sourceVerifier extra d e p)
    (hd:∀ e x k,d.eval (v3 e x k)=flag e x k)
    (hv:∀ e x k,v.eval (v3 e x k)=evaluatorValue e x k)
    (x w q:Nat) (ok:(boxCheck extra d).eval (v2 x w)=1)
    (bound:q<Aperture.Batch.encode x x+1)
    (eBound:(Aperture.Batch.decode q).1≤x) (pBound:(Aperture.Batch.decode q).2≤x)
    (acc:C.verify (Aperture.Batch.decode q).1 (Aperture.Batch.decode q).2=true) :
    boxPointValue extra d v x w q=candidate C x (Aperture.Batch.decode q).1 (Aperture.Batch.decode q).2 := by
  let e:=(Aperture.Batch.decode q).1
  let p:=(Aperture.Batch.decode q).2
  let k:=test lookupLiteral w q
  have a:sourceVerifier extra d e p=true:=by rw [←same];exact acc
  have f:=boxWitnessFlag extra d x w q ok bound a
  rw [hd] at f
  have valid:flag e x k=1:=f
  obtain ⟨y,ev⟩ : ∃y,evaln k (ofNat Code e) x=some y := by
    cases hh:evaln k (ofNat Code e) x with
    | none=>simp [flag,hh] at valid
    | some y=>exact ⟨y,rfl⟩
  have out:y∈eval (ofNat Code e) x:=evaln_sound (k:=k) (by simp [ev])
  have candidateEq:=candidateCorrect C e p x y acc out
  unfold boxPointValue
  change (if e≤x ∧ p≤x ∧ sourceVerifier extra d e p=true then v.eval (v3 e x k) else 0)=_
  rw [ite_eq_left ⟨eBound,pBound,a⟩,hv]
  simp [evaluatorValue,ev]
  exact candidateEq.symm

#print axioms boxWitnessFlag
#print axioms boxPointCorrect
end OrdinalProperties.Goodstein.Coded
