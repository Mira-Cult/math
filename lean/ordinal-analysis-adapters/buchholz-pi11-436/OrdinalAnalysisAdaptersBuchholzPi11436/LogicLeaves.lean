import OrdinalAnalysisAdaptersBuchholzPi11436.RowLeaves
import ParameterFreeReaders.ClosedLogic

/-! Literal logical source trace leaves. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context

variable {A : AtomFamily}

theorem allCloseDerives (T : F→Prop) (n : Nat) (p : Formula)
    (base : ∀ e,good e→∀ P,Tr A e p P→L2Logic.ACA0.Derives T P)
    {e P} (ge : good e) (h : Tr A e (allClose n p) P) :
    L2Logic.ACA0.Derives T P := by
  induction n generalizing e P with
  | zero => exact base e ge _ h
  | succ n ih =>
    cases h with
    | all ey fy h =>
      exact .gen0 _ (ih (goodConsVar ge ey) h)

theorem dneLeafBase (T : F→Prop) (Q : Formula) {e P}
    (ge : good e) (h : Tr A e (dneStatement Q) P) :
    L2Logic.ACA0.Derives T P := by
  cases h with
  | imp hNN hQ2 =>
    cases hNN with
    | imp hN hBot =>
      cases hN with
      | imp hQ1 hBot1 =>
        cases hBot
        cases hBot1
        rename_i P2 P1
        let B : F := .neg (.eq .zero .zero)
        let NN : F := .imp (.imp P1 B) B
        let Γ := [NN]
        let Δ := Γ++[Form.neg P1]
        have nP : D T Δ (.neg P1) := hyp (by simp [Δ])
        have pBot : D T Δ (.imp P1 B) := mp ((under T Δ).ex_falso P1 B) nP
        have bot : D T Δ B := mp (hyp (by simp [Δ,Γ,NN])) pBot
        have t : D T Δ (.eq .zero .zero) := lift (.ax (.eqRefl .zero))
        have p1 : D T Δ P1 := mp (mp ((under T Δ).ex_falso (.eq .zero .zero) P1) bot) t
        have p1' : D T Γ P1 := mp ((under T Γ).clavius P1) (introImp p1)
        have p2 : D T Γ P2 := mp (lift (hQ1.implies ge hQ2 T)) p1'
        exact introImp (Γ:=[]) p2

theorem dneLeaf (T : F→Prop) (n : Nat) (Q : Formula) {e P}
    (ge : good e) (h : Tr A e (allClose n (dneStatement Q)) P) :
    L2Logic.ACA0.Derives T P :=
  allCloseDerives T n _ (fun _ ge _ h=>dneLeafBase T Q ge h) ge h

private theorem termCompose (t : NTerm) (x y : Nat) (s : NTerm) (_h : x≠y)
    (fresh : y∉t.vars) :
    (t.subst x (.var y)).subst y s=t.subst x s := by
  induction t <;> simp_all [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.vars]
  split <;> simp_all [PALogic.Spec.PA.Term.subst]
  omega

private theorem formCompose (p : F) (x y : Nat) (s : NTerm) (h : x≠y)
    (fresh : y∉allNames p) :
    (p.subst0 x (.var y)).subst0 y s=p.subst0 x s := by
  induction p with
  | eq t u | lt t u =>
    simp only [allNames,List.mem_append,not_or] at fresh
    simp [Form.subst0,termCompose t x y s h fresh.1,termCompose u x y s h fresh.2]
  | mem t X => simp [Form.subst0,termCompose t x y s h fresh]
  | imp p q ih jh =>
    simp only [allNames,List.mem_append,not_or] at fresh
    simp [Form.subst0,ih fresh.1,jh fresh.2]
  | neg p ih => simp [Form.subst0,ih fresh]
  | all0 z p ih =>
    simp only [allNames,List.mem_cons,not_or] at fresh
    by_cases he : z=x
    · subst z
      have hf : y∉p.freeNumVars := fun h=>fresh.2 (freeInAll _ _ h)
      simp [Form.subst0,h,substNumFresh p y s hf]
    · simp [Form.subst0,he,Ne.symm fresh.1,ih fresh.2]
  | all1 X p ih => simp [Form.subst0,ih fresh]

private theorem boundNamesSubst (p : F) (x : Nat) (s : NTerm) :
    boundNames (p.subst0 x s)=boundNames p := by
  induction p <;> simp_all [Form.subst0,boundNames]
  split <;> simp_all [boundNames]

private theorem safeBound (p : F) (x : Nat) (s : NTerm)
    (h : ∀ v∈s.vars,v∉boundNames p) : SafeSubst0 x s p := by
  induction p with
  | eq | lt | mem => trivial
  | imp p q ih jh =>
    exact ⟨ih (fun v hv hP=>h v hv (List.mem_append_left _ hP)),
      jh (fun v hv hQ=>h v hv (List.mem_append_right _ hQ))⟩
  | neg p ih => exact ih h
  | all0 y p ih =>
    exact .inr ⟨fun hy=>h y hy (by simp [boundNames]),ih (fun v hv hP=>h v hv (List.mem_cons_of_mem _ hP))⟩
  | all1 X p ih => exact ih h

private theorem underYRen (e : E) (x y : Nat) :
    RenEnv (liftRen Nat.succ) (.var y::e) (.var y::.var x::e) := by
  intro k; cases k <;> rfl

private theorem subZeroEnv (e : E) : SubEnv (numeralSub 0) (.zero::e) e := by
  intro k; cases k <;> rfl

private theorem succAtomTr (other : Aperture.Bridge.PR 2) (e : E) (x y : Nat) :
    Tr (buchholzAtoms other) (.var y::.var x::e) (succGraph 0 (.var 1) (.var 0))
      (.eq (.succ (.var x)) (.var y)) := by
  exact .atom

/-- Actual arithmetical induction in ACA₀ for any source predicate,
including earlier accessibility rows. The relational successor atom
is literal numerical equality, and the translated predicate has
checked arithmetical syntax. -/
theorem inductionLeafBase (other : Aperture.Bridge.PR 2) (T : F→Prop)
    (Q : Formula) {e R} (ge : good e)
    (h : Tr (buchholzAtoms other) e (inductionStatement 0 Q) R) :
    L2Logic.ACA0.Derives T R := by
  cases h with
  | @imp _ _ _ B Rem hBase hRest =>
    cases hRest with
    | @imp _ _ _ S G hStep hAll =>
      cases hAll with
      | @all _ _ P x ex fx hp =>
        let Γ := [B,S]
        have xbound : x∉boundNames P := hp.noBound x ex (by simp [namesCons])
        have gx := goodConsVar ge ex
        obtain ⟨sz,tz⟩:=hp.substNum x .zero gx ex (by simp [EvenTerm,PALogic.Spec.PA.Term.vars])
          (by simp [namesCons]) (by simp [PALogic.Spec.PA.Term.vars])
        rw [envSubHead e x _ fx] at tz
        have trB := tz.sourceSubst (numeralSub 0) e (subZeroEnv e)
          (fun v _ hv=>List.mem_append_right _ hv)
        have b : D T Γ (P.subst0 x .zero) :=
          mp (lift (hBase.implies ge trB T)) (hyp (by simp [Γ]))
        obtain ⟨y,ey,hy⟩:=freshEven (x::names e++allNames P)
        have yne : y≠x := fun h=>hy (by simp [h])
        have yf : y∉names e := fun h=>hy (by simp [h])
        have yP : y∉allNames P := fun h=>hy (by simp [h])
        have gy : EvenTerm (.var y) := by simpa [EvenTerm,PALogic.Spec.PA.Term.vars] using ey
        obtain ⟨sy,ty⟩:=hp.substNum x (.var y) gx ex gy (by simp [namesCons])
          (by
            intro v hv ha
            have eq : v=y := by simpa [PALogic.Spec.PA.Term.vars] using hv
            exact False.elim (yP (eq ▸ ha)))
        rw [envSubHead e x _ fx] at ty
        have xPy : x∉allNames (P.subst0 x (.var y)) := by
          intro hx
          rcases allInFreeOrBound _ _ hx with hf|hb
          · have := ty.scope x hf
            simp [namesCons,Ne.symm yne,fx] at this
          · rw [boundNamesSubst] at hb
            exact xbound hb
        have tQx := hp.rename Nat.succ (.var y::.var x::e) (fun _=>rfl)
          (by
            intro v hv hn
            rw [namesCons] at hn
            rcases List.mem_cons.mp hn with rfl|hn
            · contradiction
            · exact hn)
        have tQy := ty.rename (liftRen Nat.succ) (.var y::.var x::e) (underYRen e x y)
          (by
            intro v hv hn
            rw [namesCons,namesCons] at hn
            rw [namesCons]
            rcases List.mem_cons.mp hn with e|hn
            · exact List.mem_cons.mpr (.inl e)
            · rcases List.mem_cons.mp hn with rfl|hn
              · contradiction
              · exact List.mem_cons.mpr (.inr hn))
        let Step : F := .all0 x (.all0 y (.imp (.eq (.succ (.var x)) (.var y))
          (.imp P (P.subst0 x (.var y)))))
        have tStep : Tr (buchholzAtoms other) e (inductionStep 0 Q) Step :=
          .all ex fx (.all ey (by simp [namesCons,yne,yf])
            (.imp (succAtomTr other e x y) (.imp tQx tQy)))
        have hs : D T Γ Step := mp (lift (hStep.implies ge tStep T)) (hyp (by simp [Γ]))
        have inner : D T Γ (.all0 y (.imp (.eq (.succ (.var x)) (.var y))
          (.imp P (P.subst0 x (.var y))))) := all0Self hs
        have safe : SafeSubst0 y (.succ (.var x)) (.imp (.eq (.succ (.var x)) (.var y))
          (.imp P (P.subst0 x (.var y)))) := by
          apply safeBound
          intro v hv
          have eq : v=x := by simpa [PALogic.Spec.PA.Term.vars] using hv
          subst v
          simp [boundNames,boundNamesSubst,xbound]
        have sub : D T Γ (.imp (.eq (.succ (.var x)) (.succ (.var x)))
          (.imp P (P.subst0 x (.succ (.var x))))) := by
          have hh := all0Elim inner _ safe
          simpa [Form.subst0,PALogic.Spec.PA.Term.subst,yne,Ne.symm yne,
            substNumFresh P y (.succ (.var x)) (fun h=>yP (freeInAll _ _ h)),
            formCompose P x y (.succ (.var x)) (Ne.symm yne) yP] using hh
        have hImp := mp sub (lift (.ax (.eqRefl (.succ (.var x)))))
        have step : D T (Γ++[P]) (P.subst0 x (.succ (.var x))) :=
          mp (weaken hImp (fun a ha=>List.mem_append_left _ ha)) (hyp (by simp))
        have safeS := safeBound P x (.succ (.var x))
          (by
            intro v hv
            have eq : v=x := by simpa [PALogic.Spec.PA.Term.vars] using hv
            exact fun h=>xbound (eq ▸ h))
        have result : D T Γ (.all0 x P) := induction hp.arith sz safeS b step (by
          intro f hf hF
          simp [Γ] at hf
          rcases hf with rfl|rfl
          · exact fx (hBase.scope x hF)
          · exact fx (hStep.scope x hF))
        exact introImp (Γ:=[]) (introImp (Γ:=[B]) result)

theorem inductionLeaf (other : Aperture.Bridge.PR 2) (T : F→Prop) (n : Nat) (Q : Formula)
    {e P} (ge : good e) (h : Tr (buchholzAtoms other) e (allClose n (inductionStatement 0 Q)) P) :
    L2Logic.ACA0.Derives T P :=
  allCloseDerives T n _ (fun _ ge _ h=>inductionLeafBase other T Q ge h) ge h

#print axioms inductionLeaf
#print axioms dneLeaf
end ParameterFreeReaders.ObjectID.Named
