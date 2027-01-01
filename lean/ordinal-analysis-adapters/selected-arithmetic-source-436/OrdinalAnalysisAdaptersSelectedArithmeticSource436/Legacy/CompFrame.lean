import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.Congruence
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedRep

/-! The original witness block introduces its binders in reverse order
of the arithmetic beta compiler. These are actual source logical
equivalences, including the empty conjunction convention. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open PALogic.PAControls PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open Aperture.Bridge
variable {T:Form→Prop}{Γ:List Form}
private theorem selfEx (x:Nat)(P:Form)(d:D T Γ P):D T Γ (.ex0 x P):=by
  apply ex0Intro (safeNumSelf x P)
  rwa [substNumSelf]

theorem exSwap (x y:Nat)(P:Form)(neq:x≠y):Eqv T (.ex0 x (.ex0 y P)) (.ex0 y (.ex0 x P)):=by
  have go (a b:Nat)(ne:a≠b):D T [] (.imp (.ex0 a (.ex0 b P)) (.ex0 b (.ex0 a P))):=by
    apply introImp
    let A:=Form.ex0 a (.ex0 b P)
    let B:=Form.ex0 b P
    let C:=Form.ex0 b (.ex0 a P)
    have h:D T [A] A:=hyp (by simp)
    apply ex0Elim h
    · have hb:D T ([A]++[B]) B:=hyp (by simp)
      apply ex0Elim hb
      · exact selfEx b _ (selfEx a _ (hyp (by simp)))
      · intro f hf
        simp only [List.mem_append,List.mem_singleton] at hf
        rcases hf with rfl|rfl <;> simp [A,B,Form.ex0,Form.freeNumVars]
      · simp [Form.ex0,Form.freeNumVars]
    · intro f hf
      have e:f=A:=by simpa using hf
      subst f
      simp [A,Form.ex0,Form.freeNumVars]
    · simp [Form.ex0,Form.freeNumVars]
  exact ⟨go x y neq,go y x (Ne.symm neq)⟩

theorem quantifyCongr {P Q:Form}(h:Eqv T P Q)(lo m:Nat):
    Eqv T (quantifyL2 lo m P) (quantifyL2 lo m Q):=by
  induction m generalizing lo with
  | zero=>exact h
  | succ m ih=>exact (ih (lo+1)).ex0 lo

theorem reverseCongr {P Q:Form}(h:Eqv T P Q)(lo m:Nat):
    Eqv T (legacyExVec lo m P) (legacyExVec lo m Q):=by
  induction m generalizing lo P Q with
  | zero=>exact h
  | succ m ih=>exact ih (h.ex0 lo) (lo+1)

theorem moveEx (x lo m:Nat)(P:Form)(hx:x<lo):
    Eqv T (quantifyL2 lo m (.ex0 x P)) (.ex0 x (quantifyL2 lo m P)):=by
  induction m generalizing lo with
  | zero=>exact Eqv.refl _
  | succ m ih=>
    exact ((ih (lo+1) (by omega)).ex0 lo).trans (exSwap lo x _ (by omega))

theorem legacyExForward (lo m:Nat)(P:Form):
    Eqv T (legacyExVec lo m P) (quantifyL2 lo m P):=by
  induction m generalizing lo P with
  | zero=>exact Eqv.refl _
  | succ m ih=>
    exact (ih (lo+1) (.ex0 lo P)).trans (moveEx lo (lo+1) m P (by omega))

private theorem trueNeg : D T Γ (.neg Form.bot):=
  (under T Γ).mp ((under T Γ).dni (.eq .zero .zero)) (eqRefl _)

theorem conjunctionOfPA {m:Nat}(p:Fin m→PALogic.Spec.PA.Form):
    Eqv T (legacyConjunction m (fun i=>ofPA (p i))) (ofPA (conjList (List.ofFn p))) :=by
  induction m with
  | zero=>
    apply Eqv.ofRules
    · intro Δ _;exact eqRefl _
    · intro Δ _;exact trueNeg
  | succ m ih=>
    cases m with
    | zero=>
      simp only [List.ofFn_succ,List.ofFn_zero,conjList,legacyConjunction]
      apply Eqv.ofRules
      · intro Δ h;exact (under T Δ).mp ((under T Δ).and_left _ _) h
      · intro Δ h;exact (under T Δ).and_intro h trueNeg
    | succ m=>
      have ee:conjList (List.ofFn p)=.and (p 0) (conjList (List.ofFn (fun i:Fin (m+1)=>p i.succ))):=by
        rw [List.ofFn_succ]
        have hn:List.ofFn (fun i:Fin (m+1)=>p i.succ)≠[]:=by simp
        cases h:List.ofFn (fun i:Fin (m+1)=>p i.succ) with
        | nil=>exact (hn h).elim
        | cons x xs=>rfl
      rw [ee,legacyConjunction]
      change Eqv T (.and (ofPA (p 0)) (legacyConjunction (m+1) (fun i=>ofPA (p i.succ))))
        (.and (ofPA (p 0)) (ofPA (conjList (List.ofFn (fun i:Fin (m+1)=>p i.succ)))))
      exact (Eqv.refl _).and (ih (fun i=>p i.succ))

theorem legacyConjunctionCongr {m:Nat}(p q:Fin m→Form)(h:∀ i,Eqv T (p i) (q i)):
    Eqv T (legacyConjunction m p) (legacyConjunction m q):=by
  induction m with
  | zero=>exact Eqv.refl _
  | succ m ih=>exact (h 0).and (ih _ _ (fun i=>h i.succ))

theorem quantifyOfPA (lo m:Nat)(P:PALogic.Spec.PA.Form):
    quantifyL2 lo m (ofPA P)=ofPA (quantify lo m P):=by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>simp [quantifyL2,quantify,ih,ofPA,PALogic.Spec.PA.Form.ex,Form.ex0]

#print axioms legacyExForward
#print axioms conjunctionOfPA
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
