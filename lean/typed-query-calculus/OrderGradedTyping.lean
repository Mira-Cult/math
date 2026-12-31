import OrderPotentialSubstitution

/-! Grade-explicit ordinary typing. Unlike ungraded `Typed`, every
bound kind, annotation, specialization and conversion intermediate is
certified in the original finite ladder. Both conversion directions
are admitted when their endpoints are graded. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderGradedTyping
open OrderPotential

theorem gradedSub {g : Nat} {Δ Γ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) (f : Nat → Ty)
    (hf : ∀ i l, Δ[i]?=some l → Graded g Γ (f i) l) : Graded g Γ (t.sub f) k := by
  induction h generalizing Γ f with
  | var h a => exact hf _ _ h
  | arr _ _ ia ib => exact .arr (ia f hf) (ib f hf)
  | all a _ ih =>
    apply Graded.all a
    apply ih
    intro i l hi
    cases i with
    | zero => simp at hi; subst l; exact .var rfl a
    | succ i => exact (hf i l hi).weak _
  | lam a _ ih =>
    apply Graded.lam a
    apply ih
    intro i l hi
    cases i with
    | zero => simp at hi; subst l; exact .var rfl (allowedChildren a).1
    | succ i => exact (hf i l hi).weak _
  | app _ _ iff ia => exact .app (iff f hf) (ia f hf)


def ContextOK (g : Nat) (Δ : List Kind) : Prop := ∀ (i : Nat) (k : Kind), Δ[i]?=some k → AllowedKind g k

theorem ContextOK.cons {g : Nat} {Δ : List Kind} (h : ContextOK g Δ) {k : Kind}
    (hk : AllowedKind g k) : ContextOK g (k::Δ) := by
  intro i l hi
  cases i with
  | zero => change some k = some l at hi; cases hi; exact hk
  | succ i => exact h i l hi

theorem gradedPlug {g : Nat} {Δ : List Kind} {a b : Ty} {k l : Kind}
    (hΔ : ContextOK g Δ) (hb : Graded g (k::Δ) b l) (ha : Graded g Δ a k) :
    Graded g Δ (b.plug a) l := by
  apply gradedSub hb
  intro i m hi
  cases i with
  | zero => simp at hi; subst m; exact ha
  | succ i => exact .var hi (hΔ i m hi)

theorem stepSub {a b : Ty} (h : TyStep a b) (f : Nat → Ty) : TyStep (a.sub f) (b.sub f) := by
  induction h generalizing f with
  | beta k b a => rw [Ty.sub_plug]; exact .beta k _ _
  | arrL _ ih => exact .arrL (ih f)
  | arrR _ ih => exact .arrR (ih f)
  | all _ ih => exact .all (ih (Ty.upSub f))
  | lam _ ih => exact .lam (ih (Ty.upSub f))
  | appL _ ih => exact .appL (ih f)
  | appR _ ih => exact .appR (ih f)

inductive Conversion (g : Nat) (Δ : List Kind) (k : Kind) : Ty → Ty → Prop where
  | refl {a} : Graded g Δ a k → Conversion g Δ k a a
  | edge {a b} : TyStep a b → Graded g Δ a k → Graded g Δ b k → Conversion g Δ k a b
  | symm {a b} : Conversion g Δ k a b → Conversion g Δ k b a
  | trans {a b c} : Conversion g Δ k a b → Conversion g Δ k b c → Conversion g Δ k a c

theorem Conversion.endpoints {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty} (h : Conversion g Δ k a b) :
    Graded g Δ a k ∧ Graded g Δ b k := by
  induction h with
  | refl h => exact ⟨h,h⟩
  | edge _ ha hb => exact ⟨ha,hb⟩
  | symm _ ih => exact ⟨ih.2,ih.1⟩
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem Conversion.ren {g : Nat} {Δ Γ : List Kind} {k : Kind} {a b : Ty}
    (h : Conversion g Δ k a b) (r : Nat → Nat)
    (hr : ∀ i l, Δ[i]?=some l → Γ[r i]?=some l) : Conversion g Γ k (a.ren r) (b.ren r) := by
  induction h with
  | refl ha => exact .refl (ha.ren r hr)
  | edge e ha hb => exact .edge (stepRen e r) (ha.ren r hr) (hb.ren r hr)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

theorem Conversion.sub {g : Nat} {Δ Γ : List Kind} {k : Kind} {a b : Ty}
    (h : Conversion g Δ k a b) (f : Nat → Ty)
    (hf : ∀ i l, Δ[i]?=some l → Graded g Γ (f i) l) : Conversion g Γ k (a.sub f) (b.sub f) := by
  induction h with
  | refl ha => exact .refl (gradedSub ha f hf)
  | edge e ha hb => exact .edge (stepSub e f) (gradedSub ha f hf) (gradedSub hb f hf)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

theorem Conversion.arrL {g : Nat} {Δ : List Kind} {a b c : Ty}
    (h : Conversion g Δ .star a b) (hc : Graded g Δ c .star) : Conversion g Δ .star (.arr a c) (.arr b c) := by
  induction h with
  | refl ha => exact .refl (.arr ha hc)
  | edge e ha hb => exact .edge (.arrL e) (.arr ha hc) (.arr hb hc)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

theorem Conversion.arrR {g : Nat} {Δ : List Kind} {a b c : Ty}
    (h : Conversion g Δ .star a b) (hc : Graded g Δ c .star) : Conversion g Δ .star (.arr c a) (.arr c b) := by
  induction h with
  | refl ha => exact .refl (.arr hc ha)
  | edge e ha hb => exact .edge (.arrR e) (.arr hc ha) (.arr hc hb)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

theorem cnGraded (g : Nat) (Δ : List Kind) : Graded g Δ CN .star :=
  .all (allowedStar g) (.arr (.arr (.var rfl (allowedStar g)) (.var rfl (allowedStar g)))
    (.arr (.var rfl (allowedStar g)) (.var rfl (allowedStar g))))

inductive GTyped (g : Nat) : List Kind → List Ty → Term → Ty → Prop where
  | var {Δ Γ i a} : Γ[i]?=some a → Graded g Δ a .star → GTyped g Δ Γ (.var i) a
  | lam {Δ Γ a b m} : Graded g Δ a .star → GTyped g Δ (a::Γ) m b → GTyped g Δ Γ (.lam a m) (.arr a b)
  | app {Δ Γ f x a b} : GTyped g Δ Γ f (.arr a b) → GTyped g Δ Γ x a → GTyped g Δ Γ (.app f x) b
  | gen {Δ Γ k b m} : AllowedKind g k → GTyped g (k::Δ) (Γ.map (fun a=>a.ren (·+1))) m b →
      GTyped g Δ Γ (.gen k m) (.all k b)
  | spec {Δ Γ f k b a} : GTyped g Δ Γ f (.all k b) → Graded g Δ a k → GTyped g Δ Γ (.spec f a) (b.plug a)
  | ask {Δ Γ f a} : GTyped g Δ Γ f (.arr CN a) → GTyped g Δ Γ (.ask f) a
  | conv {Δ Γ m a b} : GTyped g Δ Γ m a → Conversion g Δ .star a b → GTyped g Δ Γ m b

theorem GTyped.result {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (hc : ContextOK g Δ) : Graded g Δ a .star := by
  induction h with
  | var _ ha => exact ha
  | lam ha _ ih => exact .arr ha (ih hc)
  | app hf _ iff _ => cases iff hc with | arr _ hb => exact hb
  | gen hk _ ih => exact .all hk (ih (hc.cons hk))
  | spec hf ha ih => cases ih hc with | all _ hb => exact gradedPlug hc hb ha
  | ask _ ih => cases ih hc with | arr _ hb => exact hb
  | conv _ c _ => exact c.endpoints.2

theorem GTyped.ren {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (r : Nat → Nat)
    (hr : ∀ i A, Γ[i]?=some A → Γ'[r i]?=some A) : GTyped g Δ Γ' (t.ren r) a := by
  induction h generalizing Γ' r with
  | var h ha => exact .var (hr _ _ h) ha
  | lam ha _ ih =>
    apply GTyped.lam ha; apply ih
    intro i A hi; cases i with
    | zero => exact hi
    | succ i => exact hr _ _ hi
  | app _ _ iff ia => exact .app (iff r hr) (ia r hr)
  | gen hk h ih =>
    rename_i Δ Γ k b m
    apply GTyped.gen hk
    apply ih
    intro i A hi
    rw [List.getElem?_map] at hi ⊢
    cases e : Γ[i]? with
    | none => simp [e] at hi
    | some a => simp [e] at hi; rw [hr _ _ e]; exact congrArg some hi
  | spec hf ha ih => exact .spec (ih r hr) ha
  | ask hf ih => exact .ask (ih r hr)
  | conv h c ih => exact .conv (ih r hr) c

theorem GTyped.tyRen {g : Nat} {Δ Γk : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (r : Nat → Nat)
    (hr : ∀ i k, Δ[i]?=some k → Γk[r i]?=some k) :
    GTyped g Γk (Γ.map (fun a=>a.ren r)) (t.tyRen r) (a.ren r) := by
  induction h generalizing Γk r with
  | var h ha => exact .var (by simp [h]) (ha.ren r hr)
  | lam ha _ ih => exact .lam (ha.ren r hr) (ih r hr)
  | app _ _ iff ia => exact .app (iff r hr) (ia r hr)
  | @gen Δ Γ k b m hk h ih =>
    apply GTyped.gen hk
    have hh := ih (Γk:=k::Γk) (upRen r) (by
      intro i l hi
      cases i with
      | zero => simpa [upRen] using hi
      | succ i => simpa [upRen] using hr i l hi)
    have eq : (fun a : Ty => (a.ren (·+1)).ren (upRen r)) =
        (fun a : Ty => (a.ren r).ren (·+1)) := by
      funext a; rw [Ty.ren_comp,Ty.ren_comp]; rfl
    simpa only [List.map_map,Function.comp_def,eq] using hh
  | spec hf hu ih => rw [Ty.ren_plug]; exact .spec (ih r hr) (hu.ren r hr)
  | ask hf ih =>
    have h' := ih r hr
    simp only [Ty.ren] at h'
    rw [show CN.ren r=CN from Ty.renClosed Ty.cnClosed (fun _ hi=>False.elim (Nat.not_lt_zero _ hi))] at h'
    exact .ask h'
  | conv h eq hb => exact .conv (hb r hr) (eq.ren r hr)

theorem GTyped.tySub {g : Nat} {Δ Γk : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (f : Nat → Ty)
    (hf : ∀ i k, Δ[i]?=some k → Graded g Γk (f i) k) :
    GTyped g Γk (Γ.map (fun a=>a.sub f)) (t.tySub f) (a.sub f) := by
  induction h generalizing Γk f with
  | var h ha => exact .var (by simp [h]) (gradedSub ha f hf)
  | lam ha _ ih => exact .lam (gradedSub ha f hf) (ih f hf)
  | app _ _ iff ia => exact .app (iff f hf) (ia f hf)
  | @gen Δ Γ k b m hk h ih =>
    apply GTyped.gen hk
    have hh := ih (Γk:=k::Γk) (Ty.upSub f) (by
      intro i l hi
      cases i with
      | zero => simp at hi; subst l; exact .var rfl hk
      | succ i => exact (hf i l hi).weak k)
    have eq : (fun a : Ty => (a.ren (·+1)).sub (Ty.upSub f)) =
        (fun a : Ty => (a.sub f).ren (·+1)) := funext (fun a=>Ty.sub_lift a f)
    simpa only [List.map_map,Function.comp_def,eq] using hh
  | spec hf hu ih => rw [Ty.sub_plug]; exact .spec (ih f hf) (gradedSub hu f hf)
  | ask hf ih =>
    have h' := ih f hf
    simp only [Ty.sub] at h'
    rw [show CN.sub f=CN from Ty.subClosed Ty.cnClosed (fun _ hi=>False.elim (Nat.not_lt_zero _ hi))] at h'
    exact .ask h'
  | conv h eq hb => exact .conv (hb f hf) (eq.sub f hf)

theorem GTyped.sub {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (f : Nat → Term)
    (hf : ∀ i A, Γ[i]?=some A → GTyped g Δ Γ' (f i) A) : GTyped g Δ Γ' (t.sub f) a := by
  induction h generalizing Γ' f with
  | var h _ => exact hf _ _ h
  | lam ha hb ih =>
    apply GTyped.lam ha; apply ih
    intro i A hi
    cases i with
    | zero => change some _ = some A at hi; cases hi; exact .var rfl ha
    | succ i => exact (hf i A hi).ren (·+1) (by intro j t e; exact e)
  | app _ _ iff ia => exact .app (iff f hf) (ia f hf)
  | gen hk h ih =>
    apply GTyped.gen hk; apply ih
    intro i A hi
    simp at hi
    obtain ⟨B,hB,rfl⟩ := hi
    exact (hf i B hB).tyRen (·+1) (fun i k hi=>by simpa using hi)
  | spec hf ha ih => exact .spec (ih f hf) ha
  | ask hf ih => exact .ask (ih f hf)
  | conv h eq ih => exact .conv (ih f hf) eq

#print axioms GTyped.tyRen
#print axioms GTyped.tySub
#print axioms GTyped.sub
#print axioms gradedSub
#print axioms GTyped.result
#print axioms GTyped.ren
end NativeLongAsk.OrderGradedTyping
