import L2Logic.ACA0Certificate

/-! Literal L2 syntax, axiom, and proof-tree renaming along an injective
map of number-variable identifiers. Set identifiers are unchanged.
The generic certificate transformer is independent of the choice of
extra axioms; a caller supplies their preservation law. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace L2Logic.NumberRenaming
open L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.ACA0 (AxCertificate Certificate)
variable (f : Nat → Nat)

def term : Term → Term
  | .zero => .zero
  | .var x => .var (f x)
  | .succ t => .succ (term t)
  | .add t u => .add (term t) (term u)
  | .mul t u => .mul (term t) (term u)

def form : Form → Form
  | .eq t u => .eq (term f t) (term f u)
  | .lt t u => .lt (term f t) (term f u)
  | .mem t X => .mem (term f t) X
  | .imp p q => .imp (form p) (form q)
  | .neg p => .neg (form p)
  | .all0 x p => .all0 (f x) (form p)
  | .all1 X p => .all1 X (form p)

@[simp] theorem termVars (t : Term) : (term f t).vars = t.vars.map f := by
  induction t <;> simp_all [term,Term.vars,List.map_append]

@[simp] theorem setVars (p : Form) : (form f p).freeSetVars = p.freeSetVars := by
  induction p <;> simp_all [form,Form.freeSetVars]

@[simp] theorem arith (p : Form) : IsArith (form f p) ↔ IsArith p := by
  induction p <;> simp_all [form,IsArith]

theorem injEq (inj : Function.Injective f) {x y : Nat} : f x = f y ↔ x = y :=
  ⟨fun h=>inj h,congrArg f⟩

theorem filterVars (inj : Function.Injective f) (xs : List Nat) (x : Nat) :
    (xs.map f).filter (fun v => v != f x) = (xs.filter (fun v => v != x)).map f := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : y=x
    · subst y; simp [ih]
    · have g : f y≠f x := fun h=>e (inj h)
      simp [e,g,ih]

theorem numVars (inj : Function.Injective f) (p : Form) : (form f p).freeNumVars = p.freeNumVars.map f := by
  induction p <;> simp_all [form,Form.freeNumVars,List.map_append,filterVars f inj]

theorem memMap (inj : Function.Injective f) (xs : List Nat) (x : Nat) : f x ∈ xs.map f ↔ x∈xs := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨y,h,e⟩
    cases inj e
    exact h
  · intro h
    exact ⟨x,h,rfl⟩

theorem termSubst (inj : Function.Injective f) (t u : Term) (x : Nat) :
    term f (t.subst x u) = (term f t).subst (f x) (term f u) := by
  induction t <;> simp_all [term,Term.subst]
  rename_i y
  by_cases e : y=x
  · simp [e,term]
  · simp [e,show f y≠f x from fun h=>e (inj h),term]

theorem subst0 (inj : Function.Injective f) (p : Form) (x : Nat) (t : Term) :
    form f (p.subst0 x t) = (form f p).subst0 (f x) (term f t) := by
  induction p <;> simp_all [form,Form.subst0,termSubst f inj]
  rename_i y p ih
  by_cases e : y=x
  · simp [e,form]
  · simp [e,show f y≠f x from fun h=>e (inj h),form,ih]

theorem subst1 (p : Form) (X Y : Nat) :
    form f (p.subst1 X Y) = (form f p).subst1 X Y := by
  induction p <;> simp_all [form,Form.subst1]
  split <;> simp_all [form]

theorem safe0 (inj : Function.Injective f) (p : Form) (x : Nat) (t : Term) :
    SafeSubst0 (f x) (term f t) (form f p) ↔ SafeSubst0 x t p := by
  induction p <;> simp_all [form,SafeSubst0,memMap f inj,injEq f inj]

theorem safe1 (p : Form) (X Y : Nat) :
    SafeSubst1 X Y (form f p) ↔ SafeSubst1 X Y p := by
  induction p <;> simp_all [form,SafeSubst1]

def ax : AxCertificate → AxCertificate
  | .k1 p q => .k1 (form f p) (form f q)
  | .k2 p q r => .k2 (form f p) (form f q) (form f r)
  | .k3 p q => .k3 (form f p) (form f q)
  | .all0Dist x p q => .all0Dist (f x) (form f p) (form f q)
  | .all0Vacuous x p => .all0Vacuous (f x) (form f p)
  | .all0Elim x t p => .all0Elim (f x) (term f t) (form f p)
  | .all1Dist X p q => .all1Dist X (form f p) (form f q)
  | .all1Vacuous X p => .all1Vacuous X (form f p)
  | .all1Elim X Y p => .all1Elim X Y (form f p)
  | .eqRefl t => .eqRefl (term f t)
  | .eqSubst x t u p => .eqSubst (f x) (term f t) (term f u) (form f p)
  | .pa1 t => .pa1 (term f t)
  | .pa2 t u => .pa2 (term f t) (term f u)
  | .pa3 t => .pa3 (term f t)
  | .pa4 t u => .pa4 (term f t) (term f u)
  | .pa5 t => .pa5 (term f t)
  | .pa6 t u => .pa6 (term f t) (term f u)
  | .ltZero t => .ltZero (term f t)
  | .ltSucc t u => .ltSucc (term f t) (term f u)
  | .ind x p => .ind (f x) (form f p)
  | .arithComp x X p => .arithComp (f x) X (form f p)

theorem axConclusion (inj : Function.Injective f) (a : AxCertificate) :
    (ax f a).conclusion = form f a.conclusion := by
  cases a <;> simp [ax,AxCertificate.conclusion,form,term,subst0 f inj,subst1,
    Form.iff,Form.and,Form.or,Form.ex1,L2Logic.L2.inductionAx,L2Logic.CodedOmega.arithCA]

theorem axValid (inj : Function.Injective f) (a : AxCertificate) : a.Valid → (ax f a).Valid := by
  cases a <;> simp [AxCertificate.Valid,ax,numVars f inj,memMap f inj,safe0 f inj,safe1,term]
  intro ha h0 hs
  exact ⟨⟨ha,(safe0 f inj _ _ .zero).mpr h0⟩,(safe0 f inj _ _ (.succ (.var _))).mpr hs⟩

/-- Actual tree transformation, separate from the Prop-valued theorem
above. It does not enumerate proofs, choose witnesses, or change the
source rule. -/
def certificate : Certificate → Certificate
  | .ax a => .ax (ax f a)
  | .extra p => .extra (form f p)
  | .mp p q a b => .mp (form f p) (form f q) (certificate a) (certificate b)
  | .gen0 x p c => .gen0 (f x) (form f p) (certificate c)
  | .gen1 X p c => .gen1 X (form f p) (certificate c)

theorem certificateConclusion (inj : Function.Injective f) (c : Certificate) :
    (certificate f c).conclusion = form f c.conclusion := by
  cases c <;> simp [certificate,Certificate.conclusion,axConclusion f inj,form]

theorem certificateValid (inj : Function.Injective f) {T U : Form → Prop}
    (extra : ∀ p, T p → U (form f p)) (c : Certificate)
    (h : c.Valid T) : (certificate f c).Valid U := by
  induction c with
  | ax a => exact axValid f inj a h
  | extra p => exact extra p h
  | mp p q a b ih jh =>
    obtain ⟨⟨⟨ha,hb⟩,e⟩,d⟩ := h
    exact ⟨⟨⟨ih ha,jh hb⟩,(certificateConclusion f inj a).trans (congrArg (form f) e)⟩,
      (certificateConclusion f inj b).trans (congrArg (form f) d)⟩
  | gen0 x p c ih | gen1 x p c ih =>
    exact ⟨ih h.1,(certificateConclusion f inj c).trans (congrArg (form f) h.2)⟩

theorem certificateAccepts (inj : Function.Injective f) {T U : Form → Prop}
    (extra : ∀ p, T p → U (form f p)) {c : Certificate} {p : Form}
    (h : c.Accepts T p) : (certificate f c).Accepts U (form f p) :=
  ⟨certificateValid f inj extra c h.1,
    (certificateConclusion f inj c).trans (congrArg (form f) h.2)⟩

/-- The transformed actual certificate is accepted by an independently
supplied target extra-axiom checker whenever its preservation law holds. -/
theorem checkPreserved (inj : Function.Injective f) {T U : Form → Prop}
    {sourceCheck targetCheck : Form → Bool}
    (sourceExact : ∀ p, sourceCheck p=true ↔ T p)
    (targetExact : ∀ p, targetCheck p=true ↔ U p)
    (extra : ∀ p, T p → U (form f p)) {c : Certificate} {p : Form}
    (h : c.check sourceCheck p = true) :
    (certificate f c).check targetCheck (form f p) = true :=
  (Certificate.checkExact targetExact _ _).mpr
    (certificateAccepts f inj extra ((Certificate.checkExact sourceExact _ _).mp h))

#print axioms certificate
#print axioms checkPreserved
end L2Logic.NumberRenaming
