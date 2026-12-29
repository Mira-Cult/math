import NativeFundamentalF
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress
noncomputable section
variable {B : Base}

def kindCode : Kind → Nat
  | .star => 0
  | .arr a b => forkLit (kindCode a) (forkLit (kindCode b) (atomLit 1))

def tyCode : Ty → Nat
  | .var i => forkLit (atomLit i) 0
  | .arr a b => forkLit (tyCode a) (forkLit (tyCode b) (atomLit 1))
  | .all k b => forkLit (kindCode k) (forkLit (tyCode b) (atomLit 2))
  | .lam k b => forkLit (kindCode k) (forkLit (tyCode b) (atomLit 3))
  | .app a b => forkLit (tyCode a) (forkLit (tyCode b) (atomLit 4))

def tmCode : NativeLongAsk.Term → Nat
  | .var i => forkLit (atomLit i) 0
  | .lam a b => forkLit (tyCode a) (forkLit (tmCode b) (atomLit 1))
  | .app a b => forkLit (tmCode a) (forkLit (tmCode b) (atomLit 2))
  | .gen k b => forkLit (kindCode k) (forkLit (tmCode b) (atomLit 3))
  | .spec f a => forkLit (tmCode f) (forkLit (tyCode a) (atomLit 4))
  | .ask f => forkLit (tmCode f) (atomLit 5)

def tyScoped (d : Nat) : Ty → Prop
  | .var i => i<d
  | .arr a b | .app a b => tyScoped d a ∧ tyScoped d b
  | .all _ b | .lam _ b => tyScoped (d+1) b

def tmScoped (d e : Nat) : NativeLongAsk.Term → Prop
  | .var i => i<d
  | .lam x b => tyScoped e x ∧ tmScoped (d+1) e b
  | .app a b => tmScoped d e a ∧ tmScoped d e b
  | .gen _ b => tmScoped d (e+1) b
  | .spec f a => tmScoped d e f ∧ tyScoped e a
  | .ask f => tmScoped d e f

theorem modelCtor2 (x y k : Nat) :
    ctor2 (Aperture.PRA.lit x : Q B) (Aperture.PRA.lit y) k =
      Aperture.PRA.lit (forkLit x (forkLit y (atomLit k))) := by
  unfold ctor2 ctor1
  rw [modelAtomLit,modelForkLit,modelForkLit]

theorem kindInstModel (k : Kind) : kindInst (B:=B) k = Aperture.PRA.lit (kindCode k) := by
  induction k with
  | star => rfl
  | arr a b ha hb =>
    change ctor2 (kindInst a) (kindInst b) 1 = _
    rw [ha,hb,modelCtor2]
    rfl

theorem varModelCode (i : Nat) :
    varN (Aperture.PRA.lit i : Q B) = Aperture.PRA.lit (forkLit (atomLit i) 0) := by
  unfold varN
  rw [modelAtomLit]
  exact modelForkLit (atomLit i) 0

theorem tyInstScopedModel (ρ : Nat → Q B) (t : Ty) (d : Nat) (ht : tyScoped d t) :
    tyInst ρ d t = Aperture.PRA.lit (tyCode t) := by
  induction t generalizing d with
  | var i =>
    change i<d at ht
    rw [tyInst,ite_eq_left ht,varModelCode]
    rfl
  | arr a b ha hb =>
    obtain ⟨h1,h2⟩ := ht
    rw [tyInst,ha _ h1,hb _ h2,modelCtor2]
    rfl
  | all k b hb =>
    rw [tyInst,kindInstModel,hb _ ht,modelCtor2]
    rfl
  | lam k b hb =>
    rw [tyInst,kindInstModel,hb _ ht,modelCtor2]
    rfl
  | app a b ha hb =>
    obtain ⟨h1,h2⟩ := ht
    rw [tyInst,ha _ h1,hb _ h2,modelCtor2]
    rfl

theorem tmInstScopedModel (ρ σ : Nat → Q B) (t : NativeLongAsk.Term) (d e : Nat) (ht : tmScoped d e t) :
    tmInst ρ σ d e t = Aperture.PRA.lit (tmCode t) := by
  induction t generalizing d e with
  | var i =>
    change i<d at ht
    rw [tmInst,ite_eq_left ht,varModelCode]
    rfl
  | lam a b hb =>
    obtain ⟨h1,h2⟩ := ht
    rw [tmInst,tyInstScopedModel _ _ _ h1,hb _ _ h2,modelCtor2]
    rfl
  | app a b ha hb =>
    obtain ⟨h1,h2⟩ := ht
    rw [tmInst,ha _ _ h1,hb _ _ h2]
    exact modelCtor2 _ _ _
  | gen k b hb =>
    rw [tmInst,kindInstModel,hb _ _ ht,modelCtor2]
    rfl
  | spec a b ha =>
    obtain ⟨h1,h2⟩ := ht
    rw [tmInst,ha _ _ h1,tyInstScopedModel _ _ _ h2,modelCtor2]
    rfl
  | ask a ha =>
    rw [tmInst,ha _ _ ht]
    unfold askN
    rw [modelAtomLit,modelForkLit]
    rfl

theorem defaultTyEnv (B : Base) : ∃ ρ : Nat → Q B, TyEnv ρ := by
  let a : Q B := ctor2 Aperture.PRA.Z (varN Aperture.PRA.Z) 2
  refine ⟨fun _ => a,fun _ => ⟨canonTyAll _ _ canonKindStar (canonTyVar _),?_⟩⟩
  exact closedTyBinder 2 (.inl rfl) _ _ _ (closedTyVar _ _ (Aperture.PRA.leR _))

theorem defaultTmEnv (B : Base) : ∃ σ : Nat → Q B, TmEnv σ := by
  let a : Q B := numN (iterBuild (Aperture.PRA.Z : Q B))
  refine ⟨fun _ => a,fun _ => ⟨⟨canonNum _, .inr ?_⟩,closedNum _⟩⟩
  exact ctor2Tag _ _ _

theorem fRootRelated (B : Base) (t : NativeLongAsk.Term) (a : FType)
    (ht : FTyped [] t a) (hscope : tmScoped 0 0 t) :
    ∃ C, CComp (B:=B) C (Aperture.PRA.lit (tmCode t)) := by
  obtain ⟨ρ,hρ⟩ := defaultTyEnv B
  obtain ⟨σ,hσ⟩ := defaultTmEnv B
  obtain ⟨A,hA⟩ := churchCandidateExists B
  let η : Nat → Nat := fun _ => A
  have hη : ∀ i, ClosedCandidate (B:=B) (η i) := fun _ => churchCandidateClosed A hA
  obtain ⟨C,hC⟩ := meaningExists (B:=B) η a
  have hrel : RelatedEnv [] η σ := by
    intro i b h
    cases i <;> simp at h
  have h := fundamentalF ht ρ σ η hρ hσ hη hrel C hC
  rw [tmInstScopedModel _ _ _ _ _ hscope] at h
  exact ⟨C,h⟩

theorem fRootHenkinTerminates {k : Nat} (h : 2 ≤ k) (M : Henkin k)
    (t : NativeLongAsk.Term) (a : FType) (ht : FTyped [] t a) (hscope : tmScoped 0 0 t) (qu : PR 1) :
    Terminates M (beforeCodePR (canonicalI qu) (tmCode t)) := by
  let B : Base := ⟨k,h,M⟩
  obtain ⟨C,hC⟩ := fRootRelated B t a ht hscope
  exact ccompToLiteralOrder qu _ _ hC

/-- For every fixed closed rank-zero derivation the actual padded native
history comparator has a well-ordering proof in the original Z₂
Stock calculus. No operational-calibration or host well-foundedness
premise appears. The result is a proof-existence theorem. -/
theorem fRootStock (t : NativeLongAsk.Term) (a : FType) (ht : FTyped [] t a)
    (hscope : tmScoped 0 0 t) (qu : PR 1) :
    ∃ p : Pf, infer (Ctx.empty 2) p = some ⟨[],[WO (formula (beforeCodePR (canonicalI qu) (tmCode t)))]⟩ :=
  (iffStock _ (by decide : 2 ≤ 2)).mpr (fun M => fRootHenkinTerminates (by decide) M t a ht hscope qu)

#print axioms fRootRelated
#print axioms fRootStock
end
end NativeLongAsk.FinitePlan.Numeric
