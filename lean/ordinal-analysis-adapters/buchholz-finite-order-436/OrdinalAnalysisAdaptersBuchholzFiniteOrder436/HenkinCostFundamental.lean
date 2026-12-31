import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostEnv
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric FiniteTrace.GradeZeroProjection
open FiniteTrace.OperatorCertificate (Cert source)
open Aperture.Tier Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}

def EvalGood (P : Q B→Prop) (expr env : Q B) :=
  CostGood (nodeM 2 [expr,env]) ∧ ∃ r v,verifyM r (nodeM 1 [expr,env])=Aperture.PRA.S v ∧ P v

theorem evalVar {a : Ty} {α : Dict (Rel B)} {env : Q B} {i : Nat}
    (hα : ∀ i,Candidate (α 0 i)) (h : CostSem B (project a) α (slot (Aperture.PRA.lit i) env)) :
    EvalGood (CostSem B (project a) α) (exprM (.var i)) env := by
  refine ⟨?_,O,_,varReceiptM _ _ ((semCandidate _ (projectTypeF _) α hα).1 _ h),h⟩
  apply evalLeafGood
  simp [exprM,fieldNodeListM,litEqIff,show 0≠2 by decide]

theorem evalDraw (α : Dict (Rel B)) (env : Q B) (hα : ∀ i,Candidate (α 0 i)) :
    EvalGood (CostSem B N α) (exprM .draw) env := by
  refine ⟨?_,O,_,drawReceiptM env,drawSem α hα⟩
  apply evalLeafGood
  simp [exprM,fieldNodeListM,litEqIff,show 3≠2 by decide]

theorem evalLam {P Q' : Q B→Prop} (b env : Q B)
    (h : ∀ x,P x→EvalGood Q' b (consN x (takeM (Aperture.PRA.P (widthM b)) env))) :
    EvalGood (Arrow P Q') (nodeM 1 [b]) env := by
  refine ⟨?_,O,_,lamReceiptM b env,?_,?_⟩
  · apply evalLeafGood
    simp [fieldNodeListM,litEqIff,show 1≠2 by decide]
  · unfold nodeM; exact Aperture.PRA.Equations.nz _
  · intro x hx
    obtain ⟨hg,r,v,hr,hv⟩:=h x hx
    exact ⟨closureCallGood _ _ _ hg,_,v,closureReceiptM hr,hv⟩

theorem evalApp {P Q' : Q B→Prop} {f x env : Q B}
    (hf : EvalGood (Arrow P Q') f env) (hx : EvalGood P x env) :
    EvalGood Q' (nodeM 2 [f,x]) env := by
  obtain ⟨gf,a,fv,ef,pf⟩:=hf
  obtain ⟨gx,b,xv,ex,px⟩:=hx
  obtain ⟨gc,c,y,ec,py⟩:=pf.2 xv px
  exact ⟨evalAppGood _ _ _ gf gx (callTransferGood (headReceiptM _) (headReceiptM _) ef ex gc),
    _,y,evalAppReceiptM ef ex ec,py⟩

theorem candidateWitness (α : Dict (Rel B)) (ρ : Nat→Nat)
    (hρ : ∀ i,α 0 i=Mem B (ρ i)) (hα : ∀ i,Candidate (α 0 i)) :
    ∃ A : Nat,Candidate (Mem B A) := by
  obtain ⟨A,hA⟩:=semSet .ground rfl α ρ hρ
  exact ⟨A,hA.symm ▸ semCandidate .ground rfl α hα⟩

theorem projectedFundamental (p : Cert) {Γ : List Ty} {a : Ty}
    (hp : FiniteTrace.OperatorCertificate.infer 0 Γ p=some a)
    (α : Dict (Rel B)) (ρ : Nat→Nat)
    (hρ : ∀ i,α 0 i=Mem B (ρ i)) (hα : ∀ i,Candidate (α 0 i))
    (env : Q B) (he : Fits (Γ.map project) α env (exprM (source p))) :
    EvalGood (CostSem B (project a) α) (exprM (source p)) env := by
  induction p generalizing Γ a α ρ env with
  | var i=>
    apply evalVar hα
    exact Fits.var he (by simp [List.getElem?_map,FiniteTrace.OperatorCertificate.infer] at hp ⊢;simp [hp])
  | draw=>
    simp [FiniteTrace.OperatorCertificate.infer] at hp;subst a
    exact evalDraw α env hα
  | lam t b ih=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    cases hb : FiniteTrace.OperatorCertificate.infer 0 (t::Γ) b <;> simp [hb] at hp
    rename_i u;subst a
    apply evalLam
    intro x hx
    exact ih hb α ρ hρ hα _ (Fits.body he hx)
  | app f x ihf ihx=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    cases ef : FiniteTrace.OperatorCertificate.infer 0 Γ f <;> simp [ef] at hp
    rename_i tf
    cases ex : FiniteTrace.OperatorCertificate.infer 0 Γ x <;> simp [ex] at hp
    rename_i tx
    cases tf <;> simp at hp
    rename_i u v
    obtain ⟨rfl,rfl⟩:=hp
    exact evalApp (ihf ef α ρ hρ hα env (Fits.appl he)) (ihx ex α ρ hρ hα env (Fits.appr he))
  | gen j b ih =>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    split at hp
    · cases hb : FiniteTrace.OperatorCertificate.infer 0 (Γ.map (rename (Aperture.Tier.bump j))) b <;> simp [hb] at hp
      rename_i u;subst a
      cases j with
      | succ k=>
        have hh : (Γ.map (rename (Aperture.Tier.bump (k+1)))).map project=Γ.map project := by
          simp [List.map_map,Function.comp_def,projectInactive]
        exact ih hb α ρ hρ hα env (by rw [hh];exact he)
      | zero=>
        have run : ∀ A : Nat,Candidate (Mem B A)→EvalGood (CostSem B (project u) (pushReal α A)) (exprM (source b)) env := by
          intro A hA
          let ρ' : Nat→Nat := fun i=>match i with | 0=>A | i+1=>ρ i
          apply ih hb (pushReal α A) ρ'
          · intro i;cases i with
            | zero=>exact pushRealZero α A
            | succ i=>exact (pushRealSucc α A i).trans (hρ i)
          · intro i;cases i with
            | zero=>exact (pushRealZero α A).symm ▸ hA
            | succ i=>exact (pushRealSucc α A i).symm ▸ hα i
          · simpa [List.map_map,Function.comp_def,renameProject,source] using Fits.bump he A
        obtain ⟨A,hA⟩:=candidateWitness α ρ hρ hα
        obtain ⟨hg,r,w,hr,hw⟩:=run A hA
        refine ⟨hg,r,w,hr,(semCandidate _ (projectTypeF _) _ (by
          intro i;cases i with
          | zero=>exact (pushRealZero α A).symm ▸ hA
          | succ i=>exact (pushRealSucc α A i).symm ▸ hα i)).1 w hw,?_⟩
        intro C hC
        obtain ⟨_,s,z,hs,hz⟩:=run C hC
        exact (verifyUniqueM hr hs).2.symm ▸ hz
    · contradiction
  | spec j x b ih=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    cases hb : FiniteTrace.OperatorCertificate.infer 0 Γ b <;> simp [hb] at hp
    rename_i u; cases u <;> simp at hp
    rename_i k t
    obtain ⟨⟨rfl,hj⟩,rfl⟩ := hp
    have hk : k=0 := hj
    subst k
    obtain ⟨hg,r,v,hr,hv⟩:=ih hb α ρ hρ hα env he
    obtain ⟨A,hA⟩:=semSet (project x) (projectTypeF x) α ρ hρ
    have hCand : Candidate (Mem B A) := hA.symm ▸ semCandidate _ (projectTypeF x) α hα
    refine ⟨hg,r,v,hr,?_⟩
    rw [instantiate0]
    change sem (costAlg B) (inst 0 0 (project x) (project t)) α v
    rw [semInst (costAlgStrict B)]
    change CostSem B (project t) (push α 0 (CostSem B (project x) α)) v
    rw [← hA]
    exact hv.2 A hCand

def flatObj (P : Rel B) : (k : Nat) → Obj (Rel B) k
  | 0=>P
  | _+1=>fun _=>P
def flatDict (P : Rel B) : Dict (Rel B) := fun k _=>flatObj P k

theorem someCandidate : ∃ A : Nat,Candidate (Mem B A) := by
  have hv : UnaryVisible B (fun v=>v≠Z) := fun {_ _ _} hr tx=>
    (same tx (Term.fixed hr Z)).neg
  obtain ⟨A,hA⟩:=(unaryPredicate (B:=B) (P:=fun v=>v≠Z) hv).comprehension B.enough
  have eq : Mem B A=(fun v=>v≠Z) := by
    funext v;apply propext;simpa only [Mem,lit_raw] using hA (raw v)
  refine ⟨A,?_⟩
  rw [eq]
  exact ⟨fun _ h=>h,fun fam _=>by change Join fam≠Z;unfold Join nodeM;exact Aperture.PRA.Equations.nz _⟩

theorem closedRootGood (p : Cert) {a : Ty}
    (hp : FiniteTrace.OperatorCertificate.infer 0 [] p=some a)
    (hwidth : widthM (exprM (B:=B) (source p))=Z) :
    CostGood (B:=B) (rootCostM (exprM (source p))) := by
  obtain ⟨A,hA⟩:=someCandidate (B:=B)
  have hw : Fits [] (flatDict (Mem B A)) Z (exprM (source p)) :=
    ⟨by rw [hwidth];exact leZ _,fun _ _ h _=>by simp at h⟩
  exact rootGood _ (projectedFundamental p hp (flatDict (Mem B A)) (fun _=>A)
    (fun _=>rfl) (fun _=>hA) Z hw).1

#print axioms projectedFundamental
#print axioms closedRootGood
end
end FiniteOrderAnalysis.HenkinCostAccessibility
