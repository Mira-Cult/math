import OrdinalAnalysisAdaptersGroundReader436.DescentSource

/-!
# Restricted object derivations for descending number graphs

Search terms · RCA₀ | bounded-loop tuple endpoint | Σ₁ induction |
CodedOmega | primitive comparison | no descending graph | proof certificates

The no-descent argument of L2Logic.CodedNatDescent invokes least
witness for an arbitrary arithmetic predicate. Here only the restricted
RCA₀ checker is used. The induction predicate carries both the next
value and its actual Cantor pairing witness in a leading existential block.
-/
set_option autoImplicit false

namespace L2Logic.RCA0.Context
open L2Logic.L2 LogicCommon.Hilbert
open PALogic.Spec.PA (Term)

def hilbert : LogicCommon.Hilbert Form where
  derives := Derives false
  imp := Form.imp
  neg := Form.neg
  mp := Derives.mp
  k1 p q := .ax (.k1 p q) trivial trivial
  k2 p q r := .ax (.k2 p q r) trivial trivial
  k3 p q := .ax (.k3 p q) trivial trivial

abbrev D := LogicCommon.Hilbert.Context.D hilbert
abbrev under := LogicCommon.Hilbert.Context.under hilbert

def numQuant : LogicCommon.Hilbert.Context.Quantifier Nat hilbert where
  all := Form.all0
  fresh x p := x ∉ p.freeNumVars
  gen := Derives.gen0
  dist x p q := .ax (.all0Dist x p q) trivial trivial
  vacuous x p h := .ax (.all0Vacuous x p) h trivial

variable {Γ Δ : List Form}
theorem hyp {p : Form} (h : p∈Γ) : D Γ p :=
  LogicCommon.Hilbert.Context.hyp hilbert h
theorem lift {p : Form} (h : Derives false p) : D Γ p :=
  LogicCommon.Hilbert.Context.lift hilbert Γ h
theorem mp {p q : Form} (d : D Γ (.imp p q)) (h : D Γ p) : D Γ q :=
  LogicCommon.Hilbert.Context.mp hilbert d h
theorem weaken {p : Form} (d : D Γ p) (incl : ∀ q∈Γ,q∈Δ) : D Δ p :=
  LogicCommon.Hilbert.Context.weaken hilbert d incl
theorem introImp {p q : Form} (d : D (Γ++[p]) q) : D Γ (.imp p q) :=
  LogicCommon.Hilbert.Context.introImp hilbert d

theorem gen0 {x : Nat} {p : Form} (d : D Γ p) (fresh : ∀ f∈Γ,x∉f.freeNumVars) :
    D Γ (.all0 x p) :=
  LogicCommon.Hilbert.Context.gen hilbert numQuant d fresh

theorem all0Elim {x : Nat} {p : Form} (d : D Γ (.all0 x p)) (s : Term) (safe : SafeSubst0 x s p) :
    D Γ (p.subst0 x s) :=
  mp (lift (.ax (.all0Elim x s p) safe trivial)) d

theorem all0Self {x : Nat} {p : Form} (d : D Γ (.all0 x p)) : D Γ p := by
  simpa only [ACA0.Context.substNumSelf] using all0Elim d (.var x) (ACA0.Context.safeNumSelf x p)

theorem ex0Intro {x : Nat} {p : Form} {s : Term} (safe : SafeSubst0 x s p)
    (d : D Γ (p.subst0 x s)) : D Γ (.ex0 x p) := by
  let H := under Γ
  have a : D Γ (.imp (.all0 x (.neg p)) (.neg (p.subst0 x s))) :=
    lift (.ax (.all0Elim x s (.neg p)) safe trivial)
  exact H.mp (H.contrapos a) (H.mp (H.dni _) d)

theorem ex0Elim {x : Nat} {p q : Form} (d : D Γ (.ex0 x p))
    (branch : D (Γ++[p]) q) (fresh : ∀ f∈Γ,x∉f.freeNumVars)
    (freshQ : x∉q.freeNumVars) : D Γ q := by
  let H := under Γ
  have contra : D Γ (.imp (.neg q) (.neg p)) := H.contrapos (introImp branch)
  have a : D (Γ++[.neg q]) (.neg p) :=
    mp (weaken contra (fun a ha=>List.mem_append_left _ ha)) (hyp (by simp))
  have b : D (Γ++[.neg q]) (.all0 x (.neg p)) :=
    gen0 a (by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fresh f h
      · have eq : f=.neg q := by simpa using h
        subst f
        exact freshQ)
  exact H.mp (H.dne q) (H.mp (H.contrapos (introImp b)) d)

theorem ind {x : Nat} {p : Form}
    (guard : SigmaOne p) (safe0 : SafeSubst0 x .zero p) (safeS : SafeSubst0 x (.succ (.var x)) p)
    (base : D Γ (p.subst0 x .zero))
    (step : D (Γ++[p]) (p.subst0 x (.succ (.var x))))
    (fresh : ∀ f∈Γ,x∉f.freeNumVars) : D Γ (.all0 x p) := by
  have h : D Γ (.all0 x (.imp p (p.subst0 x (.succ (.var x))))) := gen0 (introImp step) fresh
  exact mp (mp (lift (.ax (.ind x p) ⟨⟨sigmaArith _ guard,safe0⟩,safeS⟩ guard)) base) h


theorem more {p : Form} (q : Form) (d : D Γ p) : D (Γ ++ [q]) p :=
  weaken d (fun _ h => List.mem_append_left _ h)

theorem ex0Self {p : Form} (x : Nat) (d : D Γ p) : D Γ (.ex0 x p) :=
  ex0Intro (ACA0.Context.safeNumSelf x p) (by rwa [ACA0.Context.substNumSelf])

theorem left {p q : Form} (h : D Γ (.and p q)) : D Γ p := mp ((under Γ).and_left p q) h
theorem right {p q : Form} (h : D Γ (.and p q)) : D Γ q := mp ((under Γ).and_right p q) h
theorem pair {p q : Form} (h : D Γ p) (k : D Γ q) : D Γ (.and p q) := (under Γ).and_intro h k


open PALogic.PAControls

/- Equality transport and the successor law are the proof steps of
ArithmeticContext, ArithmeticCongruence and ArithmeticOrder. Supply
the actual restricted axiom certificates and check the smaller guard. -/
theorem eqRefl (t : Term) : D Γ (.eq t t) := lift (.ax (.eqRefl t) trivial trivial)

theorem eqSymm {t u : Term} (h : D Γ (.eq t u)) : D Γ (.eq u t) := by
  let z:=freshVar t.vars
  have hz : z∉t.vars:=freshVar_not_mem t.vars
  let p:=Form.eq (.var z) t
  have d := lift (Γ:=Γ) (.ax (.eqSubst z t u p) ⟨trivial,trivial⟩ trivial)
  have e : D Γ (.imp (.eq t u) (.imp (.eq t t) (.eq u t))) := by
    simpa [ACA0.AxCertificate.conclusion,p,Form.subst0,Term.subst,term_subst_of_not_mem t z t hz,term_subst_of_not_mem t z u hz] using d
  exact mp (mp e h) (eqRefl t)

theorem eqTrans {t u v : Term} (h : D Γ (.eq t u)) (k : D Γ (.eq u v)) : D Γ (.eq t v) := by
  let z:=freshVar t.vars
  have hz : z∉t.vars:=freshVar_not_mem t.vars
  let p:=Form.eq t (.var z)
  have d := lift (Γ:=Γ) (.ax (.eqSubst z u v p) ⟨trivial,trivial⟩ trivial)
  have e : D Γ (.imp (.eq u v) (.imp (.eq t u) (.eq t v))) := by
    simpa [ACA0.AxCertificate.conclusion,p,Form.subst0,Term.subst,term_subst_of_not_mem t z u hz,term_subst_of_not_mem t z v hz] using d
  exact mp (mp e k) h

theorem congrSucc {t u : Term} (h : D Γ (.eq t u)) : D Γ (.eq (.succ t) (.succ u)) := by
  let z:=freshVar t.vars
  have hz : z∉t.vars:=freshVar_not_mem t.vars
  let p:=Form.eq (.succ t) (.succ (.var z))
  have d := lift (Γ:=Γ) (.ax (.eqSubst z t u p) ⟨trivial,trivial⟩ trivial)
  have e : D Γ (.imp (.eq t u) (.imp (.eq (.succ t) (.succ t)) (.eq (.succ t) (.succ u)))) := by
    simpa [ACA0.AxCertificate.conclusion,p,Form.subst0,Term.subst,term_subst_of_not_mem t z t hz,term_subst_of_not_mem t z u hz] using d
  exact mp (mp e h) (eqRefl _)

theorem succInject {t u : Term} (h : D Γ (.eq (.succ t) (.succ u))) : D Γ (.eq t u) :=
  mp (lift (.ax (.pa2 t u) trivial trivial)) h

theorem ltRwLeft {t₁ t₂ : Term} (u : Term) (ht : D Γ (.eq t₁ t₂)) :
    D Γ (.imp (.lt t₁ u) (.lt t₂ u)) := by
  let z := freshVar u.vars
  have hz : z ∉ u.vars := freshVar_not_mem u.vars
  let p := Form.lt (.var z) u
  have hsub := lift (Γ:=Γ) (.ax (.eqSubst z t₁ t₂ p) ⟨trivial,trivial⟩ trivial)
  have hp1 : p.subst0 z t₁ = Form.lt t₁ u := by
    simp [p, Form.subst0, Term.subst, term_subst_of_not_mem u z t₁ hz]
  have hp2 : p.subst0 z t₂ = Form.lt t₂ u := by
    simp [p, Form.subst0, Term.subst, term_subst_of_not_mem u z t₂ hz]
  rw [ACA0.AxCertificate.conclusion, hp1, hp2] at hsub
  exact mp hsub ht

theorem ltRwRight (t : Term) {u₁ u₂ : Term} (hu : D Γ (.eq u₁ u₂)) :
    D Γ (.imp (.lt t u₁) (.lt t u₂)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.lt t (.var z)
  have hsub := lift (Γ:=Γ) (.ax (.eqSubst z u₁ u₂ p) ⟨trivial,trivial⟩ trivial)
  have hp1 : p.subst0 z u₁ = Form.lt t u₁ := by
    simp [p, Form.subst0, Term.subst, term_subst_of_not_mem t z u₁ hz]
  have hp2 : p.subst0 z u₂ = Form.lt t u₂ := by
    simp [p, Form.subst0, Term.subst, term_subst_of_not_mem t z u₂ hz]
  rw [ACA0.AxCertificate.conclusion, hp1, hp2] at hsub
  exact mp hsub hu

theorem iffIntro {p q : Form} (h : D Γ (.imp p q)) (k : D Γ (.imp q p)) :
    D Γ (.iff p q) := (under Γ).and_intro h k

theorem iffTrans {p q r : Form} (h : D Γ (.iff p q)) (k : D Γ (.iff q r)) :
    D Γ (.iff p r) :=
  let H := under Γ
  iffIntro (H.imp_syl (H.iff_mp h) (H.iff_mp k)) (H.imp_syl (H.iff_mpr k) (H.iff_mpr h))

theorem iffOr {p q r s : Form} (a : D Γ (.iff p q)) (b : D Γ (.iff r s)) :
    D Γ (.iff (.or p r) (.or q s)) := by
  let H:=under Γ
  exact iffIntro (H.or_elim (H.imp_syl (H.iff_mp a) (H.or_inl_imp q s))
    (H.imp_syl (H.iff_mp b) (H.or_inr_imp q s)))
    (H.or_elim (H.imp_syl (H.iff_mpr a) (H.or_inl_imp p r))
      (H.imp_syl (H.iff_mpr b) (H.or_inr_imp p r)))

theorem iffNegated {p q : Form} (a : D Γ (.neg p)) (b : D Γ (.neg q)) :
    D Γ (.iff p q) :=
  let H:=under Γ
  iffIntro (H.mp (H.ex_falso p q) a) (H.mp (H.ex_falso q p) b)

theorem notOr {p q : Form} (a : D Γ (.neg p)) (b : D Γ (.neg q)) :
    D Γ (.neg (.or p q)) := by
  let H:=under Γ
  have k : D Γ (.imp (.or p q) q) := H.or_elim (H.mp (H.ex_falso p q) a) (H.imp_id q)
  exact H.mp (H.contrapos k) b

theorem succEqIff (t u : Term) : D Γ (.iff (.eq (.succ t) (.succ u)) (.eq t u)) := by
  exact iffIntro (lift (.ax (.pa2 t u) trivial trivial)) (introImp (congrSucc (hyp (by simp))))

theorem succLtSucc (t u : Term) :
    Derives false (.iff (.lt (.succ t) (.succ u)) (.lt t u)) := by
  let x:=freshVar t.vars
  have hx : x∉t.vars:=freshVar_not_mem t.vars
  let L (v : Term) := Form.lt (.succ t) (.succ v)
  let R (v : Term) := Form.lt t v
  let p := Form.iff (L (.var x)) (R (.var x))
  have subst (v : Term) : p.subst0 x v=.iff (L v) (R v) := by
    simp [p,L,R,Form.iff,Form.and,Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have b : D [] (p.subst0 x .zero) := by
    rw [subst]
    let H := under []
    have e : D [] (.iff (L .zero) (.or (.lt (.succ t) .zero) (.eq (.succ t) .zero))) :=
      lift (.ax (.ltSucc (.succ t) .zero) trivial trivial)
    have bad : D [] (.neg (L .zero)) :=
      H.mp (H.contrapos (H.iff_mp e)) (notOr (lift (.ax (.ltZero _) trivial trivial)) (lift (.ax (.pa1 _) trivial trivial)))
    exact iffNegated bad (lift (.ax (.ltZero t) trivial trivial))
  have s : D [p] (p.subst0 x (.succ (.var x))) := by
    rw [subst]
    have h : D [p] (.iff (L (.var x)) (R (.var x))) := hyp (by simp [p])
    have a : D [p] (.iff (L (.succ (.var x))) (.or (L (.var x)) (.eq (.succ t) (.succ (.var x))))) :=
      lift (.ax (.ltSucc (.succ t) (.succ (.var x))) trivial trivial)
    have b : D [p] (.iff (.or (L (.var x)) (.eq (.succ t) (.succ (.var x))))
        (.or (R (.var x)) (.eq t (.var x)))) := iffOr h (succEqIff t (.var x))
    let H:=under [p]
    have c : D [p] (.iff (R (.succ (.var x))) (.or (R (.var x)) (.eq t (.var x)))) :=
      lift (.ax (.ltSucc t (.var x)) trivial trivial)
    exact iffTrans (iffTrans a b) (iffIntro (H.iff_mpr c) (H.iff_mp c))
  have ds : D [] (.all0 x p) := ind
    (by simp [p,L,R,Form.iff,Form.and,SigmaOne,Bounded]) (by simp [p,L,R,Form.iff,Form.and,SafeSubst0])
    (by simp [p,L,R,Form.iff,Form.and,SafeSubst0]) b s (by simp)
  have f : D [] (p.subst0 x u) := all0Elim ds u (by simp [p,L,R,Form.iff,Form.and,SafeSubst0])
  rw [subst] at f
  exact f

theorem ltSuccRight {a b : Term} (h : D Γ (.lt a b)) : D Γ (.lt a (.succ b)) :=
  let H:=under Γ
  H.mp (H.iff_mpr (lift (.ax (.ltSucc a b) trivial trivial))) (H.or_inl h)

theorem ltSuccFromEq {a b : Term} (h : D Γ (.eq a b)) : D Γ (.lt a (.succ b)) :=
  let H:=under Γ
  H.mp (H.iff_mpr (lift (.ax (.ltSucc a b) trivial trivial))) (H.or_inr h)

theorem ltSuccCongr {a b : Term} (h : D Γ (.lt a b)) : D Γ (.lt (.succ a) (.succ b)) :=
  mp ((under Γ).iff_mpr (lift (succLtSucc a b))) h


/-- The only contextual inductions here have an atomic order conclusion. -/
theorem ltTrans {a b c : Term} (h : D Γ (.lt a b)) (k : D Γ (.lt b c)) :
    D Γ (.lt a c) := by
  let x := freshVar (a.vars ++ b.vars)
  have hx : x ∉ a.vars ∧ x ∉ b.vars := by
    simpa [x] using freshVar_not_mem (a.vars ++ b.vars)
  let P (t : Term) := Form.imp (.lt b t) (.lt a t)
  let p := P (.var x)
  have subst (t : Term) : p.subst0 x t = P t := by
    simp [p,P,Form.subst0, Term.subst, term_subst_of_not_mem a x t hx.1,
      term_subst_of_not_mem b x t hx.2]
  have base : D [.lt a b] (p.subst0 x .zero) := by
    rw [subst]
    exact mp ((under _).ex_falso _ _) (lift (.ax (.ltZero _) trivial trivial))
  have step : D [.lt a b,p] (p.subst0 x (.succ (.var x))) := by
    rw [subst]
    let H := under [.lt a b,p]
    have l : D [.lt a b,p] (.iff (.lt b (.succ (.var x)))
        (.or (.lt b (.var x)) (.eq b (.var x)))) :=
      lift (.ax (.ltSucc _ _) trivial trivial)
    have f : D [.lt a b,p] (.imp (.lt b (.var x)) (.lt a (.var x))) := hyp (by simp [p,P])
    have e : D [.lt a b,p] (.imp (.eq b (.var x)) (.lt a (.var x))) := by
      apply introImp
      exact mp (ltRwRight a (u₁ := b) (hyp (by simp))) (hyp (by simp))
    apply introImp
    exact ltSuccRight (mp (more _ (H.imp_syl (H.iff_mp l) (H.or_elim f e))) (hyp (by simp)))
  have d : D [.lt a b] (.all0 x p) := ind ⟨trivial,trivial⟩
    ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ base step
    (by simp [Form.freeNumVars,hx])
  have g := all0Elim d c ⟨trivial,trivial⟩
  rw [subst] at g
  exact mp (mp (lift (introImp (Γ := []) g)) h) k

theorem ltAddRight {t u : Term} (h : D Γ (.lt t u)) (w : Term) :
    D Γ (.lt t (.add u w)) := by
  let x := freshVar (t.vars ++ u.vars)
  have hx : x ∉ t.vars ∧ x ∉ u.vars := by
    simpa [x] using freshVar_not_mem (t.vars ++ u.vars)
  let P (v : Term) := Form.lt t (.add u v)
  let p := P (.var x)
  have sub (v : Term) : p.subst0 x v = P v := by
    simp [p,P,Form.subst0, Term.subst, term_subst_of_not_mem t x v hx.1,
      term_subst_of_not_mem u x v hx.2]
  have base : D [.lt t u] (p.subst0 x .zero) := by
    rw [sub]
    exact mp (ltRwRight t (eqSymm (lift (.ax (.pa3 u) trivial trivial)))) (hyp (by simp))
  have step : D [.lt t u,p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    have ih : D [.lt t u,p] p := hyp (by simp)
    exact mp (ltRwRight t (eqSymm (lift (.ax (.pa4 u (.var x)) trivial trivial)))) (ltSuccRight ih)
  have d : D [.lt t u] (.all0 x p) := ind trivial trivial trivial base step
    (by simp [Form.freeNumVars,hx])
  have g := all0Elim d w trivial
  rw [sub] at g
  exact mp (lift (introImp (Γ := []) g)) h

theorem ltAddBoth {t u : Term} (h : D Γ (.lt t u)) (w : Term) :
    D Γ (.lt (.add t w) (.add u w)) := by
  let x := freshVar (t.vars ++ u.vars)
  have hx : x ∉ t.vars ∧ x ∉ u.vars := by
    simpa [x] using freshVar_not_mem (t.vars ++ u.vars)
  let P (v : Term) := Form.lt (.add t v) (.add u v)
  let p := P (.var x)
  have sub (v : Term) : p.subst0 x v = P v := by
    simp [p,P,Form.subst0,Term.subst,term_subst_of_not_mem t x v hx.1,
      term_subst_of_not_mem u x v hx.2]
  have base : D [.lt t u] (p.subst0 x .zero) := by
    rw [sub]
    exact mp (ltRwLeft _ (eqSymm (lift (.ax (.pa3 t) trivial trivial))))
      (mp (ltRwRight t (eqSymm (lift (.ax (.pa3 u) trivial trivial)))) (hyp (by simp)))
  have step : D [.lt t u,p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    have ih : D [.lt t u,p] p := hyp (by simp)
    exact mp (ltRwLeft _ (eqSymm (lift (.ax (.pa4 t (.var x)) trivial trivial))))
      (mp (ltRwRight _ (eqSymm (lift (.ax (.pa4 u (.var x)) trivial trivial)))) (ltSuccCongr ih))
  have d : D [.lt t u] (.all0 x p) := ind trivial trivial trivial base step
    (by simp [Form.freeNumVars,hx])
  have g := all0Elim d w trivial
  rw [sub] at g
  exact mp (lift (introImp (Γ := []) g)) h

theorem ltAddImpossible (t w : Term) :
    Derives false (.neg (.lt (.add t w) w)) := by
  let x := freshVar t.vars
  have hx : x ∉ t.vars := freshVar_not_mem _
  let P (v : Term) := Form.neg (.lt (.add t v) v)
  let p := P (.var x)
  have sub (v : Term) : p.subst0 x v = P v := by
    simp [p,P,Form.subst0,Term.subst,term_subst_of_not_mem t x v hx]
  have base : D [] (p.subst0 x .zero) := by
    rw [sub]
    exact lift (.ax (.ltZero _) trivial trivial)
  have step : D [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let H := under [p]
    have down := H.imp_syl (ltRwLeft (.succ (.var x)) (lift (.ax (.pa4 t (.var x)) trivial trivial)))
      (H.iff_mp (lift (succLtSucc (.add t (.var x)) (.var x))))
    exact H.mp (H.contrapos down) (hyp (p := p) (by simp))
  have d : D [] (.all0 x p) := ind trivial trivial trivial base step (by simp)
  have g := all0Elim d w trivial
  rw [sub] at g
  exact g

end L2Logic.RCA0.Context

namespace L2Logic.RCA0.Context
open L2Logic.L2 LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
variable {Γ : List Form}

/-- If b ≤ c and a < b, then a < c. Here b ≤ c is the literal test b < S c. -/
theorem ltBelow {a b c : Term} (h : D Γ (.lt a b)) (k : D Γ (.lt b (.succ c))) :
    D Γ (.lt a c) := by
  let H := under Γ
  have l : D Γ (.iff (.lt b (.succ c)) (.or (.lt b c) (.eq b c))) :=
    lift (.ax (.ltSucc b c) trivial trivial)
  have f : D Γ (.imp (.lt b c) (.lt a c)) :=
    introImp (ltTrans (more _ h) (hyp (by simp)))
  have e : D Γ (.imp (.eq b c) (.lt a c)) :=
    introImp (mp (ltRwRight a (u₁:=b) (hyp (by simp))) (more _ h))
  exact mp (H.or_elim f e) (mp (H.iff_mp l) k)

theorem ltBudget {v u i c : Term} (h : D Γ (.lt v u))
    (k : D Γ (.lt (.add u i) (.succ c))) : D Γ (.lt (.add v (.succ i)) (.succ c)) :=
  mp (ltRwLeft _ (eqSymm (lift (.ax (.pa4 v i) trivial trivial))))
    (ltSuccCongr (ltBelow (ltAddBoth h i) k))

end L2Logic.RCA0.Context

namespace Ground.TupleProofs
open L2Logic L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context
open PALogic.Spec.PA (Term)
open L2Logic.CodedOmega
open LogicCommon.Hilbert

def lt : Form := .lt (.var 2) (.var 1)
def desc : Form := descendingGraph lt
def init : Form := graphMember 0 3 .zero (.var 4)

private theorem totalInit : D [totalGraph] (.ex0 4 init) := by
  have t : D [totalGraph] (.ex0 1 (graphMember 0 3 .zero (.var 1))) :=
    all0Elim (x:=0) (p:=.ex0 1 (g 0 1)) (hyp (by exact List.mem_cons_self)) .zero ((ACA0.safe0_exact _ _ _).mp rfl)
  apply ex0Elim t _ (by intro q h; obtain rfl := List.mem_singleton.mp h; decide) (by decide)
  apply ex0Intro (s:=.var 1) ((ACA0.safe0_exact _ _ _).mp rfl)
  exact hyp (by exact List.mem_cons_of_mem _ List.mem_cons_self)

private theorem totalNext : D [totalGraph] (.ex0 2 gNext) := by
  have t : D [totalGraph] (.ex0 1 (graphMember 0 3 (.succ (.var 0)) (.var 1))) :=
    all0Elim (x:=0) (p:=.ex0 1 (g 0 1)) (hyp (by exact List.mem_cons_self))
      (.succ (.var 0)) ((ACA0.safe0_exact _ _ _).mp rfl)
  apply ex0Elim t _ (by intro q h; obtain rfl := List.mem_singleton.mp h; decide) (by decide)
  apply ex0Intro (s:=.var 1) ((ACA0.safe0_exact _ _ _).mp rfl)
  exact hyp (by exact List.mem_cons_of_mem _ List.mem_cons_self)

def point (i u : Term) : Form := .and (pairFormula i u (.var 3)) (.mem (.var 3) 0)
def bound (i u : Term) : Form := .lt (.add u i) (.succ (.var 4))
def recorded (i u : Term) : Form := .ex0 3 (.and (point i u) (bound i u))
def budget (i : Term) : Form := .ex0 1 (recorded i (.var 1))

theorem budgetSigma : SigmaOne (budget (.var 0)) :=
  (sigmaExact _).mp rfl

private theorem makeRecord {Γ : List Form} {i u : Term}
    (g : D Γ (graphMember 0 3 i u)) (b : D Γ (bound i u))
    (fresh : ∀ q ∈ Γ, 3 ∉ q.freeNumVars)
    (goal : 3 ∉ (recorded i u).freeNumVars) : D Γ (recorded i u) := by
  apply ex0Elim (p := point i u) g _ fresh goal
  exact ex0Self 3 (RCA0.Context.pair (hyp (by simp)) (more _ b))

private theorem unpack {Γ : List Form}
    (h : D Γ (recorded (.var 0) (.var 1))) (fresh : ∀ q ∈ Γ, 3 ∉ q.freeNumVars) :
    D Γ (g 0 1) ∧ D Γ (bound (.var 0) (.var 1)) := by
  let f := Form.and (point (.var 0) (.var 1)) (bound (.var 0) (.var 1))
  have data : D (Γ ++ [f]) f := hyp (by simp)
  exact ⟨ex0Elim h (ex0Self 3 (left data)) fresh (by decide),
    ex0Elim h (right data) fresh (by decide)⟩

abbrev assumptions := [totalGraph,desc,init]

theorem base : D assumptions (budget .zero) := by
  have g : D assumptions init := hyp (by simp [assumptions])
  have b : D assumptions (bound .zero (.var 4)) :=
    ltSuccFromEq (lift (.ax (.pa3 (.var 4)) trivial trivial))
  apply ex0Intro (s:=.var 4) ((ACA0.safe0_exact _ _ _).mp rfl)
  exact makeRecord g b (by intro q h; simp [assumptions] at h; rcases h with rfl|rfl|rfl <;> decide) (by decide)

abbrev stepCtx := assumptions ++ [budget (.var 0)]
abbrev withValue := stepCtx ++ [recorded (.var 0) (.var 1)]

theorem step : D stepCtx (budget (.succ (.var 0))) := by
  have old : D stepCtx (budget (.var 0)) := hyp (by simp [stepCtx])
  apply ex0Elim old _ _ (by decide)
  · have r : D withValue (recorded (.var 0) (.var 1)) := hyp (by simp [withValue])
    obtain ⟨a,b⟩ := unpack r (by
      intro q h
      simp [withValue,stepCtx,assumptions] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)
    have t : D withValue (.ex0 2 gNext) := weaken totalNext (by
      intro q h
      obtain rfl := List.mem_singleton.mp h
      simp [withValue,stepCtx,assumptions])
    apply ex0Elim t _ _ (by decide)
    · let Γ := withValue ++ [gNext]
      have d : D Γ desc := hyp (by simp [Γ,stepCtx,assumptions])
      have v : D Γ gNext := hyp (by simp [Γ])
      have e : D Γ lt :=
        mp (mp (all0Self (all0Self (all0Self d))) (more _ a)) v
      have f : D Γ (bound (.succ (.var 0)) (.var 2)) := ltBudget e (more _ b)
      apply ex0Intro (s:=.var 2) ((ACA0.safe0_exact _ _ _).mp rfl)
      exact makeRecord v f (by
        intro q h
        simp [withValue,stepCtx,assumptions] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by decide)
    · intro q h
      simp [withValue,stepCtx,assumptions] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q h
    simp [stepCtx,assumptions] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide

/-- The endpoint inequality of §4 for a completely descending graph,
with the initial graph value in variable 4. -/
theorem endpoint : D assumptions (.all0 0 (budget (.var 0))) := by
  apply ind budgetSigma ((ACA0.safe0_exact _ _ _).mp rfl)
    ((ACA0.safe0_exact _ _ _).mp rfl) base step
  intro q h
  simp [assumptions] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem contradiction : D [totalGraph,desc] Form.bot := by
  have tc : D [totalGraph,desc] (.ex0 4 init) := more _ totalInit
  apply ex0Elim tc _ _ (by decide)
  · let endIndex := Term.succ (.var 4)
    have bad : D assumptions (budget endIndex) :=
      all0Elim endpoint endIndex ((ACA0.safe0_exact _ _ _).mp rfl)
    apply ex0Elim bad _ _ (by decide)
    · let Γ := assumptions ++ [recorded endIndex (.var 1)]
      have h : D Γ (recorded endIndex (.var 1)) := hyp (by simp [Γ])
      apply ex0Elim h _ _ (by decide)
      · let p := Form.and (point endIndex (.var 1)) (bound endIndex (.var 1))
        have b : D (Γ ++ [p]) (bound endIndex (.var 1)) :=
          right (hyp (p:=p) (by simp))
        exact mp (mp ((under _).ex_falso _ _) (lift (ltAddImpossible (.var 1) endIndex))) b
      · intro q h
        simp [Γ] at h
        rcases h with rfl|rfl|rfl|rfl <;> decide
    · intro q h
      simp [assumptions] at h
      rcases h with rfl|rfl|rfl <;> decide
  · intro q h
    simp at h
    rcases h with rfl|rfl <;> decide

private theorem allMap (x : Nat) {p q : Form} (h : Derives false (.imp p q)) :
    Derives false (.imp (.all0 x p) (.all0 x q)) :=
  .mp (.ax (.all0Dist x p q) trivial trivial) (.gen0 x h)

private theorem impMap (a : Form) {p q : Form} (h : Derives false (.imp p q)) :
    Derives false (.imp (.imp a p) (.imp a q)) :=
  .mp (.ax (.k2 a p q) trivial trivial) (.mp (.ax (.k1 (.imp p q) a) trivial trivial) h)

/-- Pull a refutation of total descending graphs through an implication
between literal comparison formulas. No semantic transfer is used. -/
theorem byProjectedComparison {cmp projected : Form}
    (reject : D [totalGraph,descendingGraph projected] Form.bot)
    (h : Derives false (.imp cmp projected)) :
    Derives false (wellOrderFormula (.eq .zero .zero) cmp) := by
  let bad := badGraph (.eq .zero .zero) cmp
  have b : D [bad] bad := hyp List.mem_cons_self
  have tot : D [bad] totalGraph := left b
  have d : D [bad] (descendingGraph projected) :=
    mp (lift (allMap 0 (allMap 1 (allMap 2 (impMap (g 0 1) (impMap gNext h))))))
      (right (right (right b)))
  have absurd : D [bad] Form.bot := mp (mp (lift reject) tot) d
  have n : D [] (.imp bad (.neg (.eq .zero .zero))) := introImp absurd
  have truth : D [] (.eq .zero .zero) := eqRefl _
  exact .gen1 0 ((under []).mp ((under []).contrapos n) ((under []).mp ((under []).dni _) truth))

theorem byComparison {cmp : Form} (h : Derives false (.imp cmp lt)) :
    Derives false (wellOrderFormula (.eq .zero .zero) cmp) :=
  byProjectedComparison contradiction h

/-- With the primitive order atom this checks directly. It does not assert
a certificate at the more complex arithmetic PR representation. -/
theorem primitive :
    ∃ c, check false c (wellOrderFormula (.eq .zero .zero) lt) = true := by
  exact (derivesIffCheck _ _).mp (byComparison (hilbert.imp_id _))

open L2Logic.ACA0.PRWellFoundedness

/-- Only the forward direction of the literal comparison graph is needed.
The very same tree is accepted under both guards. -/
theorem graphCheck (p : Aperture.Bridge.PR 2)
    (edge : Derives false (.imp (rel p (.var 2) (.var 1)) lt)) :
    ∃ c, Ground.Source.check false (p,c) = true ∧ Ground.Source.check true (p,c) = true := by
  obtain ⟨c,ok⟩ := acceptsComplete (byComparison edge)
  exact ⟨c,(checkExact _ _ _).mpr ok,(checkExact _ _ _).mpr (toWKL ok)⟩

end Ground.TupleProofs
