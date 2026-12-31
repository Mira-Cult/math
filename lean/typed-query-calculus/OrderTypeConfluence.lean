import NativeSubstitutionLaws
set_option autoImplicit false
namespace NativeLongAsk.TypeConfluence
open NativeLongAsk

/-- Parallel type-beta reduction, treating arrow and universal types
as inert constructors. No typing or normalization hypothesis. -/
inductive Par : Ty→Ty→Prop where
  | var (i : Nat) : Par (.var i) (.var i)
  | arr {a b c d} : Par a c→Par b d→Par (.arr a b) (.arr c d)
  | all {k a b} : Par a b→Par (.all k a) (.all k b)
  | lam {k a b} : Par a b→Par (.lam k a) (.lam k b)
  | app {f a g b} : Par f g→Par a b→Par (.app f a) (.app g b)
  | beta {k a b a' b'} : Par a a'→Par b b'→Par (.app (.lam k a) b) (a'.plug b')

theorem Par.refl (a : Ty) : Par a a := by
  induction a with
  | var i=>exact .var i
  | arr _ _ ih ig=>exact .arr ih ig
  | all _ _ ih=>exact .all ih
  | lam _ _ ih=>exact .lam ih
  | app _ _ ih ig=>exact .app ih ig

theorem Par.ren {a b : Ty} (h : Par a b) (r : Nat→Nat) : Par (a.ren r) (b.ren r) := by
  induction h generalizing r with
  | var i=>exact .var _
  | arr _ _ ih ig=>exact .arr (ih r) (ig r)
  | all _ ih=>exact .all (ih (upRen r))
  | lam _ ih=>exact .lam (ih (upRen r))
  | app _ _ ih ig=>exact .app (ih r) (ig r)
  | beta _ _ ih ig=>
    rw [Ty.ren_plug]
    exact .beta (ih (upRen r)) (ig r)

theorem liftParSubst (f g : Nat→Ty) (hr : ∀ i,Par (f i) (g i)) :
    ∀ i,Par (Ty.upSub f i) (Ty.upSub g i) := by
  intro i;cases i with | zero=>exact .var _ | succ i=>exact (hr i).ren _

theorem Par.sub {a b : Ty} (h : Par a b) (f g : Nat→Ty) (hr : ∀ i,Par (f i) (g i)) :
    Par (a.sub f) (b.sub g) := by
  induction h generalizing f g with
  | var i=>exact hr i
  | arr _ _ ih ig=>exact .arr (ih f g hr) (ig f g hr)
  | all _ ih=>exact .all (ih _ _ (liftParSubst _ _ hr))
  | lam _ ih=>exact .lam (ih _ _ (liftParSubst _ _ hr))
  | app _ _ ih ig=>exact .app (ih _ _ hr) (ig _ _ hr)
  | beta _ _ ih ig =>
    rw [Ty.sub_plug]
    exact .beta (ih _ _ (liftParSubst _ _ hr)) (ig _ _ hr)

theorem Par.plug {a b x y : Ty} (h : Par a b) (k : Par x y) :
    Par (a.plug x) (b.plug y) := by
  apply h.sub
  intro i;cases i with | zero=>exact k | succ i=>exact .var _

def develop : Ty→Ty
  | .var i=>.var i
  | .arr a b=>.arr (develop a) (develop b)
  | .all k a=>.all k (develop a)
  | .lam k a=>.lam k (develop a)
  | .app (.lam _ a) b=>(develop a).plug (develop b)
  | .app f a=>.app (develop f) (develop a)

theorem Par.develops {a b : Ty} (h : Par a b) : Par b (develop a) := by
  induction h with
  | var=>exact .var _
  | arr _ _ ih ig=>exact .arr ih ig
  | all _ ih=>exact .all ih
  | lam _ ih=>exact .lam ih
  | @app f a g b hf ha ih ig =>
    cases f with
    | lam k f =>
      cases hf with
      | lam hf =>
        cases ih with
        | lam hi=>exact .beta hi ig
    | _=>exact .app ih ig
  | beta _ _ ih ig=>exact ih.plug ig

theorem Par.diamond {a b c : Ty} (h : Par a b) (k : Par a c) :
    ∃ d,Par b d ∧ Par c d := ⟨develop a,h.develops,k.develops⟩

theorem stepPar {a b : Ty} (h : TyStep a b) : Par a b := by
  induction h with
  | beta=>exact .beta (.refl _) (.refl _)
  | arrL _ ih=>exact .arr ih (.refl _)
  | arrR _ ih=>exact .arr (.refl _) ih
  | all _ ih=>exact .all ih
  | lam _ ih=>exact .lam ih
  | appL _ ih=>exact .app ih (.refl _)
  | appR _ ih=>exact .app (.refl _) ih

inductive Multi {α : Type} (R : α→α→Prop) : α→α→Prop where
  | refl (a : α) : Multi R a a
  | next {a b c : α} : R a b→Multi R b c→Multi R a c

theorem Multi.trans {α : Type} {R : α→α→Prop} {a b c : α} (h : Multi R a b) (k : Multi R b c) : Multi R a c := by
  induction h with
  | refl=>exact k
  | next h _ ih=>exact .next h (ih k)

theorem Multi.map {α β : Type} {R : α→α→Prop} {S : β→β→Prop} {a b : α}
    (h : Multi R a b) (f : α→β) (hf : ∀ x y,R x y→S (f x) (f y)) : Multi S (f a) (f b) := by
  induction h with
  | refl=>exact .refl _
  | next h _ ih=>exact .next (hf _ _ h) ih

theorem Multi.strip {α : Type} {R : α→α→Prop} (diamond : ∀ {a b c},R a b→R a c→∃ d,R b d ∧ R c d)
    {a b c : α} (h : Multi R a b) (k : R a c) :
    ∃ d,R b d ∧ Multi R c d := by
  induction h generalizing c with
  | refl=>exact ⟨_,k,.refl _⟩
  | next h _ ih=>
    obtain ⟨d,hd,hc⟩ := diamond h k
    obtain ⟨z,hz,hz'⟩ := ih hd
    exact ⟨z,hz,.next hc hz'⟩

theorem Multi.confluence {α : Type} {R : α→α→Prop} (diamond : ∀ {a b c},R a b→R a c→∃ d,R b d ∧ R c d)
    {a b c : α} (h : Multi R a b) (k : Multi R a c) :
    ∃ d,Multi R b d ∧ Multi R c d := by
  induction k generalizing b with
  | refl=>exact ⟨b,.refl _,h⟩
  | next k _ ih =>
    obtain ⟨d,hd,hkd⟩ := h.strip diamond k
    obtain ⟨z,hz,hcz⟩ := ih hkd
    exact ⟨z,.next hd hz,hcz⟩

theorem tyEqCommon {a b : Ty} (h : TyEq a b) :
    ∃ c,Multi Par a c ∧ Multi Par b c := by
  induction h with
  | refl=>exact ⟨_,.refl _,.refl _⟩
  | edge h=>exact ⟨_,.next (stepPar h) (.refl _),.refl _⟩
  | symm h ih=>obtain ⟨c,h,k⟩ := ih;exact ⟨c,k,h⟩
  | trans h k ih ig =>
    obtain ⟨c,ha,hb⟩ := ih
    obtain ⟨d,hb',hc⟩ := ig
    obtain ⟨z,hz,hz'⟩ := hb.confluence Par.diamond hb'
    exact ⟨z,ha.trans hz,hc.trans hz'⟩

theorem Par.sequential {a b : Ty} (h : Par a b) : Multi TyStep a b := by
  induction h with
  | var=>exact .refl _
  | @arr a b c d _ _ ih ig =>
    exact (ih.map (fun x=>Ty.arr x b) (fun _ _ h=>.arrL h)).trans
      (ig.map (fun x=>Ty.arr c x) (fun _ _ h=>.arrR h))
  | @all k a b _ ih=>exact ih.map (Ty.all k) (fun _ _ h=>.all h)
  | @lam k a b _ ih=>exact ih.map (Ty.lam k) (fun _ _ h=>.lam h)
  | @app f a g b _ _ ih ig=>
    exact (ih.map (fun x=>Ty.app x a) (fun _ _ h=>.appL h)).trans
      (ig.map (Ty.app g) (fun _ _ h=>.appR h))
  | @beta k a b a' b' _ _ ih ig=>
    exact ((ih.map (fun x=>Ty.app (.lam k x) b) (fun _ _ h=>.appL (.lam h))).trans
      (ig.map (Ty.app (.lam k a')) (fun _ _ h=>.appR h))).trans
      (.next (.beta _ _ _) (.refl _))

theorem Multi.sequential {a b : Ty} (h : Multi Par a b) : Multi TyStep a b := by
  induction h with
  | refl=>exact .refl _
  | next h _ ih=>exact h.sequential.trans ih

#print axioms tyEqCommon
#print axioms Multi.sequential
end NativeLongAsk.TypeConfluence