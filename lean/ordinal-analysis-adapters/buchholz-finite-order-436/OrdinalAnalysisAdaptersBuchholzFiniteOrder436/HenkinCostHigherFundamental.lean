import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostHigherEnv
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostSourceNumerals
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric
open FiniteTrace.OperatorCertificate (Cert source)
open Aperture.Tier Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}

theorem numeralHigher (g : Nat) (α : Dict (Rel B)) (n : Q B) :
    HSem B g N α (nodeM 1 [n]) := by
  change nodeM 1 [n]≠Z ∧ (if 0≤g then ∀ X x,NameRep B 0 X x→NameGood B 0 X→
    Arrow (Arrow x x) (Arrow x x) (nodeM 1 [n]) else _)
  simp only [ite_eq_left (Nat.zero_le _)]
  refine ⟨by unfold nodeM;exact Aperture.PRA.Equations.nz _,?_⟩
  intro X x hx hg
  change x=Mem B X at hx
  rw [hx]
  exact numeralArrow (memVisible X) n

theorem drawHigher (g : Nat) (hb : g+2≤B.level) (α : Dict (Rel B)) (ρ : Names)
    (hα : EnvRep B g α ρ) (hg : GoodEnv B α) : HSem B g N α (Join (nodeM 0 [])) :=
  ((higherTypeFacts g hb N).candidate α ρ hα hg).2 _ (fun n=>⟨_,nodeM 1 [n],allNumeralsReceiptM n,numeralHigher g α n⟩)

theorem higherEvalVar {g : Nat} {a : Ty} {α : Dict (Rel B)} {env : Q B} {i : Nat}
    (hb : g+2≤B.level) (ρ : Names) (hα : EnvRep B g α ρ) (hg : GoodEnv B α)
    (h : HSem B g a α (slot (Aperture.PRA.lit i) env)) :
    EvalGood (HSem B g a α) (exprM (.var i)) env := by
  refine ⟨?_,O,_,varReceiptM _ _ (((higherTypeFacts g hb a).candidate α ρ hα hg).1 _ h),h⟩
  apply evalLeafGood
  simp [exprM,fieldNodeListM,litEqIff,show 0≠2 by decide]

theorem higherEvalDraw (g : Nat) (hb : g+2≤B.level) (α : Dict (Rel B)) (ρ : Names)
    (hα : EnvRep B g α ρ) (hg : GoodEnv B α) (env : Q B) :
    EvalGood (HSem B g N α) (exprM .draw) env := by
  refine ⟨?_,O,_,drawReceiptM env,drawHigher g hb α ρ hα hg⟩
  apply evalLeafGood
  simp [exprM,fieldNodeListM,litEqIff,show 3≠2 by decide]

/-- Fundamental result for every original finite-kind typing
certificate. Inactive high kinds use the constant candidate, since
specialization of those kinds is forbidden by the actual checker. -/
theorem higherFundamental (g : Nat) (hb : g+2≤B.level) (p : Cert)
    {Γ : List Ty} {a : Ty} (hp : FiniteTrace.OperatorCertificate.infer g Γ p=some a)
    (α : Dict (Rel B)) (ρ : Names) (hα : EnvRep B g α ρ) (hg : GoodEnv B α)
    (env : Q B) (he : HigherFits g Γ α env (exprM (source p))) :
    EvalGood (HSem B g a α) (exprM (source p)) env := by
  induction p generalizing Γ a α ρ env with
  | var i=>exact higherEvalVar hb ρ hα hg (RawFits.var he hp)
  | draw=>
    simp [FiniteTrace.OperatorCertificate.infer] at hp;subst a
    exact higherEvalDraw g hb α ρ hα hg env
  | lam t b ih=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    cases eb : FiniteTrace.OperatorCertificate.infer g (t::Γ) b <;> simp [eb] at hp
    rename_i u;subst a
    apply evalLam
    intro x hx
    exact ih eb α ρ hα hg _ (RawFits.body he hx)
  | app f x ihf ihx=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    cases ef : FiniteTrace.OperatorCertificate.infer g Γ f <;> simp [ef] at hp
    rename_i tf
    cases ex : FiniteTrace.OperatorCertificate.infer g Γ x <;> simp [ex] at hp
    rename_i tx
    cases tf <;> simp at hp
    rename_i u w
    obtain ⟨rfl,rfl⟩:=hp
    exact evalApp (ihf ef α ρ hα hg env (RawFits.appl he)) (ihx ex α ρ hα hg env (RawFits.appr he))
  | gen j b ih=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    split at hp
    · cases eb : FiniteTrace.OperatorCertificate.infer g (Γ.map (rename (bump j))) b <;> simp [eb] at hp
      rename_i u;subst a
      by_cases hj:j≤g
      · have run : ∀ X x,NameRep B j X x→NameGood B j X→EvalGood (HSem B g u (push α j x)) (exprM (source b)) env := by
          intro X x hx hgood
          exact ih eb (push α j x) (pushNames ρ j X) (pushRepLow hj hα hx)
            (pushGood hg ((nameGoodExact (kindBound g j hb hj) hx).mp hgood)) env (HigherFits.bump he x)
        let bound := kindBound g j hb hj
        obtain ⟨A,hA⟩:=someGoodName j bound
        let x := chosenObj j bound A hA.valid
        have hx:=chosenRep j bound A hA.valid
        obtain ⟨g0,r,w,hr,hw⟩:=run A x hx hA
        refine ⟨g0,r,w,hr,?_⟩
        change w≠Z∧(if j≤g then ∀ X x,NameRep B j X x→NameGood B j X→HSem B g u (push α j x) w else _)
        simp only [ite_eq_left hj]
        refine ⟨((higherTypeFacts g hb u).candidate _ _ (pushRepLow hj hα hx)
          (pushGood hg ((nameGoodExact bound hx).mp hA))).1 _ hw,?_⟩
        intro C y hy hC
        obtain ⟨_,s,z,hs,hz⟩:=run C y hy hC
        exact (verifyUniqueM hr hs).2.symm ▸ hz
      · have hlt : g<j := Nat.lt_of_not_ge hj
        let x := defaultObj B j
        have hr := pushRepHigh hlt hα
        have hgood := pushGood hg (defaultGood B j)
        obtain ⟨g0,r,w,hw,hv⟩:=ih eb (push α j x) ρ hr hgood env (HigherFits.bump he x)
        refine ⟨g0,r,w,hw,?_⟩
        change w≠Z∧(if j≤g then _ else HSem B g u (push α j (defaultObj B j)) w)
        rw [ite_eq_right hj]
        exact ⟨((higherTypeFacts g hb u).candidate _ _ hr hgood).1 _ hv,hv⟩
    · contradiction
  | spec j x b ih=>
    simp only [FiniteTrace.OperatorCertificate.infer] at hp
    cases eb : FiniteTrace.OperatorCertificate.infer g Γ b <;> simp [eb] at hp
    rename_i u;cases u <;> simp at hp
    rename_i k t
    obtain ⟨⟨rfl,hj⟩,rfl⟩:=hp
    obtain ⟨g0,rr,v,hr,hv⟩:=ih eb α ρ hα hg env he
    let hT := higherTypeFacts g hb x
    obtain ⟨A,hA⟩:=argSpecExists hT hb hj hα
    have hrep:=argSpecRep hT hb hj hα hA
    have hgood:=argGood hT hb hj hα hg hrep
    refine ⟨g0,rr,v,hr,?_⟩
    change sem (higherAlg B g) (inst k 0 x t) α v
    rw [semInst (higherStrict B g)]
    change v≠Z∧(if k≤g then ∀ X x,NameRep B k X x→NameGood B k X→HSem B g t (push α k x) v else _) at hv
    rw [ite_eq_left hj] at hv
    exact hv.2 A _ hrep ((nameGoodExact (kindBound g k hb hj) hrep).mpr hgood)

def initNames (B : Base) (g : Nat) (hb : g+2≤B.level) : Names := fun j _=>
  if hj:j≤g then Classical.choose (someGoodName j (kindBound g j hb hj)) else 0

def initDict (B : Base) (g : Nat) (hb : g+2≤B.level) : Dict (Rel B) := fun j _=>
  if hj:j≤g then
    chosenObj j (kindBound g j hb hj) (Classical.choose (someGoodName j (kindBound g j hb hj)))
      (Classical.choose_spec (someGoodName j (kindBound g j hb hj))).valid
  else defaultObj B j

theorem initRep (B : Base) (g : Nat) (hb : g+2≤B.level) :
    EnvRep B g (initDict B g hb) (initNames B g hb) := by
  constructor
  · intro j i hj
    unfold initDict initNames
    rw [dite_eq_left hj,dite_eq_left hj]
    exact chosenRep _ _ _ _
  · intro j i hj
    unfold initDict
    rw [dite_eq_right (Nat.not_le.mpr hj)]

theorem initGood (B : Base) (g : Nat) (hb : g+2≤B.level) : GoodEnv B (initDict B g hb) := by
  intro j i
  by_cases hj:j≤g
  · unfold initDict
    rw [dite_eq_left hj]
    exact (nameGoodExact (kindBound g j hb hj) (chosenRep _ _ _ _)).mp
      (Classical.choose_spec (someGoodName j (kindBound g j hb hj)))
  · unfold initDict
    rw [dite_eq_right hj]
    exact defaultGood B j

/-- Every actual admitted finite-order certificate at grade g has
an internally accessible exact coded cost root in Z_(g+2). -/
theorem closedGradeCertificateGood (B : Base) (g : Nat) (hb : g+2≤B.level)
    (p : Cert) {a : Ty} (hp : FiniteTrace.OperatorCertificate.infer g [] p=some a) :
    CostGood (B:=B) (rootCostM (Aperture.PRA.lit (exprCode (FiniteTrace.StructuralMajorant.emit (source p))))) := by
  rw [←exprLit B]
  obtain ⟨d⟩:=FiniteTrace.OperatorCertificate.sound p hp
  have hw:=Nat.eq_zero_of_le_zero (typedWidth d)
  have wz : widthM (exprM (B:=B) (source p))=Z := by rw [exprLit B,widthLit,hw];rfl
  have he : HigherFits g [] (initDict B g hb) Z (exprM (source p)) :=
    ⟨by rw [wz];exact leZ _,fun _ _ h _=>by simp at h⟩
  exact rootGood _ (higherFundamental g hb p hp (initDict B g hb) (initNames B g hb)
    (initRep B g hb) (initGood B g hb) Z he).1

#print axioms higherFundamental
#print axioms closedGradeCertificateGood
end
end FiniteOrderAnalysis.HenkinCostAccessibility
