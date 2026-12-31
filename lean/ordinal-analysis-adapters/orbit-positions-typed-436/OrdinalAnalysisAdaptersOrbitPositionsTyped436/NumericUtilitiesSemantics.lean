import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CourseTables
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ParametricCompilerSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LazyChoose
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR
open NativeLongAsk.ParametricPR.Typed (compile compileRep compileTerm rawCompile cn cnTerm cnSucc cnSuccTerm
  MaskRep CmpRep VTy CTy)
open Aperture.Bridge Aperture.Code
open OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Transfer an observational numeral representation along an actual
selected silent prefix. -/
theorem numRepPrefix {n : Nat} {t u : Term} (h : Silent t u) (r : NumRep n u) : NumRep n t := by
  obtain ⟨v,hv,hr⟩:=r
  exact ⟨v,silentTrans h hv,hr⟩

theorem zeroMaskRawRep : MaskRep (fun _=>0) (.lam CN (NativeLongAsk.numeral 0)) := by
  intro n t h
  obtain ⟨u,hu,hr⟩:=h
  have e:=silentBeta CN (NativeLongAsk.numeral 0) hr.1
  have eq:(NativeLongAsk.numeral 0).plug u=NativeLongAsk.numeral 0 := canonicalNumeralSub _ _
  rw [eq] at e
  exact numRepPrefix (silentTrans (silentAppR hu (f:=.lam CN (NativeLongAsk.numeral 0)) (.lam _ _)) e)
    (canonicalNumRep 0)

theorem zeroCmpRawRep : CmpRep (fun _ _=>0) (.lam CN (.lam CN (NativeLongAsk.numeral 0))) := by
  intro a b t u ht hu
  obtain ⟨x,hx,hrx⟩:=ht
  obtain ⟨y,hy,hry⟩:=hu
  have e:=silentBeta CN (.lam CN (NativeLongAsk.numeral 0)) hrx.1
  have eq:(Term.lam CN (NativeLongAsk.numeral 0)).plug x=.lam CN (NativeLongAsk.numeral 0) := by
    unfold Term.plug
    rw [Term.sub,canonicalNumeralSub]
  rw [eq] at e
  have f:=silentAppL (silentTrans (silentAppR hx (f:=.lam CN (.lam CN (NativeLongAsk.numeral 0))) (.lam _ _)) e) u
  have r:=zeroMaskRawRep b u ⟨y,hy,hry⟩
  exact numRepPrefix f r

def dummyMask : Tm g Δ Γ VTy := Tm.lam (cnGraded _ _) (cn 0)
def dummyCmp : Tm g Δ Γ CTy := Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))
theorem dummyMaskRep : MaskRep (fun _=>0) (dummyMask (g:=g) (Δ:=Δ) (Γ:=Γ)).term := by
  simp only [dummyMask,Tm.lam,cnTerm]
  exact zeroMaskRawRep
theorem dummyCmpRep : CmpRep (fun _ _=>0) (dummyCmp (g:=g) (Δ:=Δ) (Γ:=Γ)).term := by
  simp only [dummyCmp,Tm.lam,cnTerm]
  exact zeroCmpRawRep

theorem closedCompileRep {n : Nat} (p : PR n) (xs : Fin n→Tm g Δ Γ CN) (ν : Fin n→Nat)
    (h : ∀ i, NumRep (ν i) (xs i).term) :
    NumRep (p.eval ν) (compile (embed p) dummyMask dummyCmp xs).term := by
  have h' := compileRep (embed p) dummyMask dummyCmp (fun _=>0) (fun _ _=>0)
    dummyMaskRep dummyCmpRep xs ν h
  have e:=evalSpecialize (embed p) (.zero : PR 1) (.zero : PR 2) ν
  rw [specializeEmbed] at e
  exact e.symm ▸ h'

theorem codeUnaryRep (p : PR 1) (x : Tm g Δ Γ CN) (n : Nat) (h : NumRep n x.term) :
    NumRep (unary p n) (codeUnary p x).term := by
  have r:=closedCompileRep p (fun _=>x) (cons n Fin.elim0) (fun i=>Fin.cases h (fun j=>Fin.elim0 j) i)
  exact r

theorem codeBinaryRep (p : PR 2) (x y : Tm g Δ Γ CN) (a b : Nat)
    (hx : NumRep a x.term) (hy : NumRep b y.term) : NumRep (test p a b) (codeBinary p x y).term := by
  unfold codeBinary test
  exact closedCompileRep p (Fin.cases x (fun _=>y)) (cons a (cons b Fin.elim0))
    (fun i=>Fin.cases hx (fun j=>Fin.cases hy (fun k=>Fin.elim0 k) j) i)

theorem codeTernaryRep (p : PR 3) (x y z : Tm g Δ Γ CN) (a b c : Nat)
    (hx : NumRep a x.term) (hy : NumRep b y.term) (hz : NumRep c z.term) :
    NumRep (p.eval (cons a (cons b (cons c Fin.elim0)))) (codeTernary p x y z).term := by
  unfold codeTernary
  exact closedCompileRep p (Fin.cases x (Fin.cases y (fun _=>z))) (cons a (cons b (cons c Fin.elim0)))
    (fun i=>Fin.cases hx (fun j=>Fin.cases hy (fun k=>Fin.cases hz (fun q=>Fin.elim0 q) k) j) i)

theorem rawConsRep (i a t : Tm g Δ Γ CN) (j b s : Nat)
    (hi : NumRep j i.term) (ha : NumRep b a.term) (ht : NumRep s t.term) :
    NumRep (Aperture.Batch.encode j (Aperture.Batch.encode b s)+1) (rawCons i a t).term := by
  have h:=codeTernaryRep consPR i a t j b s hi ha ht
  simp only [consPR,runInc,runPair,PR.eval,cons,Fin.cases_zero] at h
  exact h

theorem numericEqualZeroRep (x y : Tm g Δ Γ CN) (a b : Nat) (hx : NumRep a x.term)
    (hy : NumRep b y.term) : NumRep (if a=b then 0 else 1) (numericEqualZero x y).term := by
  let p : Expr 2:=Ops.eqIf (.proj 0) (.proj 1) .zero (Ops.inc .zero)
  have h:=compileRep p dummyMask dummyCmp (fun _=>0) (fun _ _=>0) dummyMaskRep dummyCmpRep
    (Fin.cases x (fun _=>y)) (cons a (cons b Fin.elim0))
    (fun i=>Fin.cases hx (fun j=>Fin.cases hy (fun k=>Fin.elim0 k) j) i)
  have e:=evalSpecialize p (.zero : PR 1) (.zero : PR 2) (cons a (cons b Fin.elim0))
  simp only [p,Ops.specializeEq,Ops.specializeInc,specialize,runEq,runInc,PR.eval,cons,Fin.cases_zero] at e
  change (if a=b then 0 else 1) = eval p (fun _=>0) (fun _ _=>0) (cons a (cons b Fin.elim0)) at e
  rw [←e] at h
  exact h

theorem chooseNumeralRun {A : Ty} (n : Tm g Δ Γ CN) (z s : Tm g Δ Γ A) (ha : Graded g Δ A .star)
    {k : Nat} (h : NumRep k n.term) :
    Silent (chooseNumeral n z s ha).term (if k=0 then z.term else s.term) :=
  chooseLazyRun n z s ha h

#print axioms codeUnaryRep
#print axioms codeBinaryRep
#print axioms rawConsRep
#print axioms numericEqualZeroRep
#print axioms chooseNumeralRun
end NativeLongAsk.IterativeCollapseTerms
