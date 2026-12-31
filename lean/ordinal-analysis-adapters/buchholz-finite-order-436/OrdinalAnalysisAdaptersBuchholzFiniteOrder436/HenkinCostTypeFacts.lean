import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostKindEnv
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteTrace.LazyNumeric
open Aperture.Tier
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

theorem kindBound (g j : Nat) (hb : g+2≤B.level) (hj : j≤g) :
    (kindSort j).level<B.level := by rw [kindLevel];omega

theorem formGuardDep {Y : Type} {a : Y→Assign.Map} {P : Y→Prop} {Q : (y : Y)→P y→Prop}
    (hp : Form B.table a P)
    (hq : Form B.table (fun y : {y // P y}=>a y.val) (fun y=>Q y.val y.property)) :
    Form B.table a (fun y=>∃ h : P y,Q y h) := by
  obtain ⟨x,hx,ht⟩:=hq
  have h : Form B.table a (fun y=>B.table.truth (Assign.fm (a y) x)) :=
    ⟨x,hx,fun _=>Iff.rfl⟩
  exact (Form.conj hp h).iffOf (fun y=>⟨fun ⟨hp,hq⟩=>⟨hp,(ht ⟨y,hp⟩).mp hq⟩,
    fun ⟨hp,hq⟩=>⟨hp,(ht ⟨y,hp⟩).mpr hq⟩⟩)

/-- Simultaneous induction: coherence depends only on source names,
each fixed type has a source formula, and semantic candidates are
closed under the original constructors. -/
structure TypeFacts (B : Base) (g : Nat) (t : Ty) : Prop where
  coherent : ∀ α β ρ,EnvRep B g α ρ→EnvRep B g β ρ→HSem B g t α=HSem B g t β
  visible : ∀ {Y : Type} {a : Y→Assign.Map} (α : Y→Dict (Rel B)) (ρ : Y→Names),
    (∀ y,EnvRep B g (α y) (ρ y))→
    (∀ j i,j≤g→Atom a (kindSort j) (fun y=>ρ y j i))→
    (hr : Rich a)→∀ {v : Y→Q B},Term a v→Form B.table a (fun y=>HSem B g t (α y) (v y))
  candidate : ∀ α ρ,EnvRep B g α ρ→GoodEnv B α→Candidate (HSem B g t α)

def ArgAt (B : Base) (g j : Nat) (bound : (kindSort j).level<B.level)
    (t : Ty) (α : Dict (Rel B)) (w : Nat) : Prop :=
  ∃ X : Nat,∃ h : NameValid B j X,∃ n : NumTm,
    Tag B.table (kindSort j) X n w ∧
    HSem B g t (push α j (chosenObj j bound X h)) (lit B n)

def ArgSpec (B : Base) (g : Nat) (hb : g+2≤B.level) (t : Ty) (α : Dict (Rel B)) :
    (k : Nat)→k≤g→Nat→Prop
  | 0,_,A=>∀ n : NumTm,Aperture.Names.Mixed.Member B.table .nat n A↔HSem B g t α (lit B n)
  | j+1,h,A=>∀ w : Nat,Aperture.Names.Mixed.Member B.table (kindSort j) w A↔
      ArgAt B g j (kindBound g j hb (Nat.le_trans (Nat.le_succ _) h)) t α w

theorem argAtCongr {g j : Nat} {t : Ty} (h : TypeFacts B g t) {α β : Dict (Rel B)} {ρ : Names}
    (ha : EnvRep B g α ρ) (hc : EnvRep B g β ρ) (hj : j≤g)
    (bound : (kindSort j).level<B.level) (w : Nat) :
    ArgAt B g j bound t α w↔ArgAt B g j bound t β w := by
  constructor
  · rintro ⟨X,hX,n,ht,hv⟩
    have hr:=chosenRep j bound X hX
    refine ⟨X,hX,n,ht,?_⟩
    exact (h.coherent _ _ _ (pushRepLow hj ha hr) (pushRepLow hj hc hr)) ▸ hv
  · rintro ⟨X,hX,n,ht,hv⟩
    have hr:=chosenRep j bound X hX
    refine ⟨X,hX,n,ht,?_⟩
    exact (h.coherent _ _ _ (pushRepLow hj hc hr) (pushRepLow hj ha hr)) ▸ hv

theorem argSpecCongr {g k A : Nat} {t : Ty} (h : TypeFacts B g t) (hb : g+2≤B.level) (hk : k≤g)
    {α β : Dict (Rel B)} {ρ : Names} (ha : EnvRep B g α ρ) (hc : EnvRep B g β ρ) :
    ArgSpec B g hb t α k hk A↔ArgSpec B g hb t β k hk A := by
  cases k with
  | zero=>
    change (∀ n,Aperture.Names.Mixed.Member B.table .nat n A↔HSem B g t α (lit B n))↔
      (∀ n,Aperture.Names.Mixed.Member B.table .nat n A↔HSem B g t β (lit B n))
    rw [h.coherent _ _ _ ha hc]
  | succ j=>
    change (∀ w,Aperture.Names.Mixed.Member B.table (kindSort j) w A↔ArgAt B g j _ t α w)↔
      (∀ w,Aperture.Names.Mixed.Member B.table (kindSort j) w A↔ArgAt B g j _ t β w)
    exact ⟨fun hA w=>(hA w).trans (argAtCongr h ha hc (Nat.le_trans (Nat.le_succ _) hk) _ w),
      fun hA w=>(hA w).trans (argAtCongr h hc ha (Nat.le_trans (Nat.le_succ _) hk) _ w)⟩

theorem argSpecRep {g k A : Nat} {t : Ty} (h : TypeFacts B g t) (hb : g+2≤B.level) (hk : k≤g)
    {α : Dict (Rel B)} {ρ : Names} (hα : EnvRep B g α ρ)
    (hs : ArgSpec B g hb t α k hk A) :
    NameRep B k A (arg (HSem B g t) α k) := by
  cases k with
  | zero=>
    change HSem B g t α=Mem B A
    funext v;apply propext
    have hh:=hs (raw v)
    exact (by simpa only [Mem,lit_raw] using hh.symm)
  | succ j=>
    let hj : j≤g:=Nat.le_trans (Nat.le_succ _) hk
    let low := kindBound g j hb hj
    let high := kindBound g (j+1) hb hk
    refine ⟨?_,?_⟩
    · intro w hw
      obtain ⟨X,hX,n,ht,_⟩:=(hs w).mp hw
      exact ⟨X,hX,n,ht⟩
    · intro X x hx
      change HSem B g t (push α j x)=AppName B j A X
      funext v;apply propext
      constructor
      · intro hv
        obtain ⟨w,hw⟩:=tagExists B.table B.enough low X (raw v)
        refine ⟨w,hw,(hs w).mpr ⟨X,hx.valid,raw v,hw,?_⟩⟩
        have hrep:=chosenRep j low X hx.valid
        have eq := h.coherent _ _ _ (pushRepLow hj hα hx) (pushRepLow hj hα hrep)
        exact eq ▸ (lit_raw v).symm ▸ hv
      · rintro ⟨w,ht,hw⟩
        obtain ⟨Y,hY,n,hu,hv⟩:=(hs w).mp hw
        have eq := Tag.inj B.enough low hu ht
        have he : lit B n=v := (lit_eq.mpr eq.2).trans (lit_raw _)
        have hy : NameRep B j X (chosenObj j low Y hY) :=
          NameRep.move low (chosenRep j low Y hY) eq.1
        have eq' := h.coherent _ _ _ (pushRepLow hj hα hy) (pushRepLow hj hα hx)
        exact he ▸ eq' ▸ hv

theorem argGood {g k A : Nat} {t : Ty} (h : TypeFacts B g t) (_hb : g+2≤B.level) (hk : k≤g)
    {α : Dict (Rel B)} {ρ : Names} (hα : EnvRep B g α ρ) (hg : GoodEnv B α)
    (_hrep : NameRep B k A (arg (HSem B g t) α k)) :
    ObjGood B k (arg (HSem B g t) α k) := by
  cases k with
  | zero=>exact h.candidate α ρ hα hg
  | succ j=>
    intro X x hx hxg
    exact h.candidate _ _ (pushRepLow (Nat.le_trans (Nat.le_succ _) hk) hα hx) (pushGood hg hxg)

#print axioms argSpecRep
#print axioms argSpecCongr
end
end FiniteOrderAnalysis.HenkinCostAccessibility
