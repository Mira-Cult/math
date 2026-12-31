import OrdinalAnalysisAdaptersOrbitPositionsTyped436.AbstractClassTrees
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open OrderFormation OrderPotential TypeConfluence

/-- Only pure edges may be used in either direction. In particular a
backward ask-reply edge can never make two distinct pure values equal. -/
inductive PureConv : Term → Term → Prop where
  | refl (t : Term) : PureConv t t
  | edge {a b : Term} : OrderFormation.Pure a → Step a b → OrderFormation.Pure b → PureConv a b
  | symm {a b : Term} : PureConv a b → PureConv b a
  | trans {a b c : Term} : PureConv a b → PureConv b c → PureConv a c

theorem pureTySub {t : Term} (h : OrderFormation.Pure t) (f : Nat → Ty) : OrderFormation.Pure (t.tySub f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ ih => exact .lam (ih f)
  | app _ _ ih ik => exact .app (ih f) (ik f)
  | gen _ ih => exact .gen (ih _)
  | spec _ ih => exact .spec (ih f)

theorem pureStep {a b : Term} (h : Step a b) (ha : OrderFormation.Pure a) : OrderFormation.Pure b := by
  induction h with
  | beta A body x =>
    cases ha with
    | app hf hx =>
      cases hf with
      | lam hb => exact pureSub hb _ (fun i => by cases i with | zero => exact hx | succ i => exact .var _)
  | typeBeta k b A =>
    cases ha with
    | spec h => cases h with | gen h => exact pureTySub h _
  | reply f n => cases ha
  | lam h ih => cases ha with | lam h => exact .lam (ih h)
  | appL h ih => cases ha with | app hf hx => exact .app (ih hf) hx
  | appR h ih => cases ha with | app hf hx => exact .app hf (ih hx)
  | gen h ih => cases ha with | gen h => exact .gen (ih h)
  | spec h ih => cases ha with | spec h => exact .spec (ih h)
  | ask h ih => cases ha

theorem Red.pureConv {a b : Term} (h : Red a b) (ha : OrderFormation.Pure a) : PureConv a b := by
  induction h with
  | refl => exact .refl _
  | next h k ih =>
    have hb := pureStep h ha
    exact .trans (.edge ha h hb) (ih hb)

theorem PureConv.map {a b : Term} (h : PureConv a b) (f : Term→Term)
    (fp : ∀ t,OrderFormation.Pure t→OrderFormation.Pure (f t)) (fs : ∀ t u,Step t u→Step (f t) (f u)) : PureConv (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | edge ha h hb => exact .edge (fp _ ha) (fs _ _ h) (fp _ hb)
  | symm h ih => exact .symm ih
  | trans h k ih ik => exact .trans ih ik

theorem PureConv.appL {a b x : Term} (h : PureConv a b) (hx : OrderFormation.Pure x) :
    PureConv (.app a x) (.app b x) := h.map (fun t => .app t x) (fun _ p => .app p hx) (fun _ _ h => .appL h)
theorem PureConv.appR {a b x : Term} (h : PureConv a b) (hx : OrderFormation.Pure x) :
    PureConv (.app x a) (.app x b) := h.map (.app x) (fun _ p => .app hx p) (fun _ _ h => .appR h)
theorem PureConv.lam {a b : Term} (h : PureConv a b) (A : Ty) :
    PureConv (.lam A a) (.lam A b) := h.map (.lam A) (fun _ p => .lam p) (fun _ _ h => .lam h)
theorem PureConv.spec {a b : Term} (h : PureConv a b) (A : Ty) :
    PureConv (.spec a A) (.spec b A) := h.map (fun t=>.spec t A) (fun _ p=>.spec p) (fun _ _ h=>.spec h)
theorem PureConv.gen {a b : Term} (h : PureConv a b) (k : Kind) :
    PureConv (.gen k a) (.gen k b) := h.map (.gen k) (fun _ p => .gen p) (fun _ _ h => .gen h)

#print axioms Red.pureConv
end NativeLongAsk.IterativeCollapseTerms
