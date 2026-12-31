import OrderCPSBuilders
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeLongAsk OrderPotential OrderFormation

def lambdaComp (R a b : Ty) (p : Term) : Term :=
  returnValue R (V R (.arr a b)) (.lam (V R a) p)

theorem lambdaCompTyped {Δ : List Kind} {Γ : List Ty} {R a b : Ty} {p : Term}
    (hR : Kinded Δ R .star) (ha : Kinded Δ a .star) (hb : Kinded Δ b .star)
    (hp : Typed Δ (V R a::Γ) p (C R (V R b))) :
    Typed Δ Γ (lambdaComp R a b p) (C R (V R (.arr a b))) :=
  returnTyped hR (vKinded (.arr ha hb) hR) (.lam (vKinded ha hR) hp)

def genComp (R : Ty) (k : Kind) (b : Ty) (p : Term) : Term :=
  returnValue R (V R (.all k b)) (.gen k p)

theorem genCompTyped {Δ : List Kind} {Γ : List Ty} {R : Ty} {k : Kind} {b : Ty} {p : Term}
    (hR : Kinded Δ R .star) (hb : Kinded (k::Δ) b .star)
    (hp : Typed (k::Δ) (Γ.map (fun a=>a.ren (·+1))) p (C (R.ren (·+1)) (V (R.ren (·+1)) b))) :
    Typed Δ Γ (genComp R k b p) (C R (V R (.all k b))) :=
  returnTyped hR (vKinded (.all hb) hR) (.gen hp)

/-- Exact syntactic graph of the continuation compiler. Its type
annotations are supplied by the finite source formation derivation.
No observer or source semantics occurs in output syntax. -/
inductive Compiles : Ty → Term → Term → Term → Ty → Term → Term → Prop where
  | var {R : Ty} {one plus sum : Term} (a : Ty) (i : Nat) :
      Compiles R one plus sum a (.var i) (returnValue R (V R a) (.var i))
  | lam {R a b : Ty} {one plus sum t p : Term} :
      Compiles R (one.ren (·+1)) (plus.ren (·+1)) (sum.ren (·+1)) b t p →
      Compiles R one plus sum (.arr a b) (.lam a t) (lambdaComp R a b p)
  | app {R a b : Ty} {one plus sum f x p q : Term} :
      Compiles R one plus sum (.arr a b) f p →
      Compiles R one plus sum a x q →
      Compiles R one plus sum b (.app f x) (applyComp R (V R a) (V R b) p q)
  | gen {R b : Ty} {k : Kind} {one plus sum t p : Term} :
      Compiles (R.ren (·+1)) (one.tyRen (·+1)) (plus.tyRen (·+1)) (sum.tyRen (·+1)) b t p →
      Compiles R one plus sum (.all k b) (.gen k t) (genComp R k b p)
  | spec {R b a : Ty} {k : Kind} {one plus sum f p : Term} :
      Compiles R one plus sum (.all k b) f p →
      Compiles R one plus sum (b.plug a) (.spec f a) (typeApplyComp R k b a p)
  | ask {R a : Ty} {one plus sum f p : Term} :
      Compiles R one plus sum (.arr CN a) f p →
      Compiles R one plus sum a (.ask f) (askComp R (V R a) p one plus sum)
  | conv {R a b : Ty} {one plus sum t p : Term} :
      Compiles R one plus sum a t p → TyEq a b → Compiles R one plus sum b t p

def ContextKinded (Δ : List Kind) (Γ : List Ty) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]?=some a → Kinded Δ a .star

theorem ContextKinded.cons {Δ : List Kind} {Γ : List Ty} (h : ContextKinded Δ Γ)
    {a : Ty} (ha : Kinded Δ a .star) : ContextKinded Δ (a::Γ) := by
  intro i b hb
  cases i with
  | zero => simp at hb; subst b; exact ha
  | succ i => exact h i b hb

theorem ContextKinded.weak {Δ : List Kind} {Γ : List Ty} (h : ContextKinded Δ Γ) (k : Kind) :
    ContextKinded (k::Δ) (Γ.map (fun a=>a.ren (·+1))) := by
  intro i a ha
  simp at ha
  obtain ⟨b,hb,rfl⟩ := ha
  exact kindWeak (h i b hb) k

theorem sourceKinded {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : Typed Δ Γ t a) (hc : ContextKinded Δ Γ) : Kinded Δ a .star := by
  induction h with
  | var h => exact hc _ _ h
  | lam ha hb ih => exact .arr ha (ih (hc.cons ha))
  | app hf ha iff ia =>
    have q := iff hc
    cases q with | arr _ hb => exact hb
  | gen h ih => exact .all (ih (hc.weak _))
  | spec h ha ih =>
    have q := ih hc
    cases q with | all hb => exact kindPlug hb ha
  | ask h ih =>
    have q := ih hc
    cases q with | arr _ hb => exact hb
  | conv _ _ hb _ => exact hb

def ContextTranslates (R : Ty) (Γ Γ' : List Ty) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]?=some a → Γ'[i]?=some (V R a)

theorem ContextTranslates.cons {R : Ty} {Γ Γ' : List Ty} (h : ContextTranslates R Γ Γ') (a : Ty) :
    ContextTranslates R (a::Γ) (V R a::Γ') := by
  intro i b hb
  cases i with
  | zero => simp at hb; subst b; rfl
  | succ i => exact h i b hb

theorem ContextTranslates.weak {R : Ty} {Γ Γ' : List Ty} (h : ContextTranslates R Γ Γ') :
    ContextTranslates (R.ren (·+1)) (Γ.map (fun a=>a.ren (·+1))) (Γ'.map (fun a=>a.ren (·+1))) := by
  intro i a ha
  simp at ha
  obtain ⟨b,hb,rfl⟩ := ha
  simp [h i b hb,vRen]

theorem compilesTyped {Δ : List Kind} {Γ Γ' : List Ty} {t : Term} {A R : Ty}
    {one plus sum : Term} (h : Typed Δ Γ t A) (hc : ContextKinded Δ Γ)
    (hR : Kinded Δ R .star) (hΓ : ContextTranslates R Γ Γ')
    (ho : Typed Δ Γ' one R) (hp : Typed Δ Γ' plus (.arr R (.arr R R)))
    (hs : Typed Δ Γ' sum (.arr (.arr CN R) R))
    (po : Pure one) (pp : Pure plus) (ps : Pure sum) :
    ∃ p, Compiles R one plus sum A t p ∧ Typed Δ Γ' p (C R (V R A)) ∧ Pure p := by
  induction h generalizing R Γ' one plus sum with
  | var h =>
    exact ⟨_,.var _ _,returnTyped hR (vKinded (hc _ _ h) hR) (.var (hΓ _ _ h)),returnPure (.var _)⟩
  | lam ha hb ih =>
    have hk := sourceKinded hb (hc.cons ha)
    obtain ⟨p,cp,tp,qp⟩ := ih (hc.cons ha) hR (hΓ.cons _)
      (typedRen ho (·+1) (fun _ _ h=>h)) (typedRen hp (·+1) (fun _ _ h=>h))
      (typedRen hs (·+1) (fun _ _ h=>h))
      (pureRen po _) (pureRen pp _) (pureRen ps _)
    exact ⟨_,.lam cp,lambdaCompTyped hR ha hk tp,returnPure (.lam qp)⟩
  | app hf ha iff ia =>
    have ka := sourceKinded ha hc
    have kf := sourceKinded hf hc
    cases kf with
    | arr _ kb =>
      obtain ⟨f,cf,tf,pf⟩ := iff hc hR hΓ ho hp hs po pp ps
      obtain ⟨a,ca,ta,pa⟩ := ia hc hR hΓ ho hp hs po pp ps
      exact ⟨_,.app cf ca,applyCompTyped hR (vKinded ka hR) (vKinded kb hR) tf ta,applyCompPure pf pa⟩
  | gen hb ih =>
    rename_i Δ Γ k b t
    have hR' := kindWeak hR k
    have hbK := sourceKinded hb (hc.weak k)
    have ho' := typedTyRen ho (·+1) (Δ':=k::Δ) (fun _ _ h=>h)
    have hp' := typedTyRen hp (·+1) (Δ':=k::Δ) (fun _ _ h=>h)
    have hs' := typedTyRen hs (·+1) (Δ':=k::Δ) (fun _ _ h=>h)
    obtain ⟨p,cp,tp,qp⟩ := ih (hc.weak k) hR' hΓ.weak ho' hp' hs'
      (pureTyRen po _) (pureTyRen pp _) (pureTyRen ps _)
    exact ⟨_,.gen cp,genCompTyped hR hbK tp,returnPure (.gen qp)⟩
  | spec hf ha ih =>
    have kf := sourceKinded hf hc
    cases kf with
    | all hb =>
      obtain ⟨p,cp,tp,qp⟩ := ih hc hR hΓ ho hp hs po pp ps
      exact ⟨_,.spec cp,typeApplyCompTyped hR hb ha tp,typeApplyCompPure qp⟩
  | ask hf ih =>
    have kf := sourceKinded hf hc
    cases kf with
    | arr _ ha =>
      obtain ⟨p,cp,tp,qp⟩ := ih hc hR hΓ ho hp hs po pp ps
      exact ⟨_,.ask cp,askCompTyped hR (vKinded ha hR) tp ho hp hs,askCompPure qp po pp ps⟩
  | conv h he hb ih =>
    obtain ⟨p,cp,tp,qp⟩ := ih hc hR hΓ ho hp hs po pp ps
    exact ⟨p,.conv cp he,.conv tp (cEq (vEq he R)) (cKinded hR (vKinded hb hR)),qp⟩

theorem tyRenId (t : Term) : t.tyRen id=t := by
  induction t with
  | var => rfl
  | lam a b ih => simp [Term.tyRen,Ty.ren_id,ih]
  | app f a iff ia => simp [Term.tyRen,iff,ia]
  | gen k b ih =>
    have eq : upRen id = id := by funext i; cases i <;> rfl
    simp [Term.tyRen,eq,ih]
  | spec f a ih => simp [Term.tyRen,Ty.ren_id,ih]
  | ask f ih => simp [Term.tyRen,ih]

/-- The actual ordinary context for the answer type L. The remaining
primitives (zero, product, power) need not be used by the continuation
translation itself. -/
def answerType : Ty := .var 0
def orderCtx : List Ty :=
  [answerType,answerType,.arr answerType (.arr answerType answerType),
    .arr answerType (.arr answerType answerType),.arr answerType answerType,
    .arr (.arr CN answerType) answerType]

def finish (p : Term) : Term := .app p (.lam (V answerType CN) (.var 2))

theorem closedCompilesTyped {t : Term} (h : Typed [] [] t CN) :
    ∃ p, Compiles answerType (.var 1) (.var 2) (.var 5) CN t p ∧
      Typed [.star] orderCtx (finish p) answerType ∧ Pure (finish p) := by
  have h' : Typed [.star] [] t CN := by
    have q := typedTyRen h id (Δ':=[.star]) (fun _ _ h=>by simp at h)
    simpa [tyRenId,Ty.ren_id] using q
  have hR : Kinded [.star] answerType .star := .var rfl
  obtain ⟨p,cp,tp,qp⟩ := compilesTyped h' (fun _ _ h=>by simp at h)
    hR (Γ':=orderCtx) (fun _ _ h=>by simp at h)
    (Typed.var (i:=1) rfl) (Typed.var (i:=2) rfl) (Typed.var (i:=5) rfl)
    (.var _) (.var _) (.var _)
  have nK : Kinded [.star] CN .star :=
    .all (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))
  exact ⟨p,cp,.app tp (.lam (vKinded nK hR) (.var rfl)),.app qp (.lam (.var _))⟩

#print axioms closedCompilesTyped
#print axioms sourceKinded
#print axioms compilesTyped
end NativeLongAsk.OrderCPS