import L2Logic.ACA0Context

/-! Strong induction in the actual arithmetic-comprehension Hilbert
calculus. Substitution guards are syntactic data only; no correctness
or strong-induction axiom is assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA LogicCommon.Hilbert

variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem substNumFresh (p : L2.Form) (x : Nat) (s : Term)
    (h : x∉p.freeNumVars) : p.subst0 x s=p := by
  induction p with
  | eq t u =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at h
    simp [L2.Form.subst0,PALogic.PAControls.term_subst_of_not_mem _ _ _ h.1,
      PALogic.PAControls.term_subst_of_not_mem _ _ _ h.2]
  | lt t u =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at h
    simp [L2.Form.subst0,PALogic.PAControls.term_subst_of_not_mem _ _ _ h.1,
      PALogic.PAControls.term_subst_of_not_mem _ _ _ h.2]
  | mem t X =>
    exact congrArg (fun v => L2.Form.mem v X)
      (PALogic.PAControls.term_subst_of_not_mem _ _ _ h)
  | imp p q ih jh =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at h
    simp [L2.Form.subst0,ih h.1,jh h.2]
  | neg p ih=>exact congrArg L2.Form.neg (ih h)
  | all0 y p ih =>
    by_cases e : y=x
    · simp [L2.Form.subst0,e]
    · have h' : x∉p.freeNumVars := by
        intro hx
        apply h
        simp [L2.Form.freeNumVars,hx,Ne.symm e]
      simp [L2.Form.subst0,e,ih h']
  | all1 X p ih=>exact congrArg (L2.Form.all1 X) (ih h)

theorem eqSymmVar (x y : Nat) : D T Γ (.imp (.eq (.var x) (.var y)) (.eq (.var y) (.var x))) := by
  let z := x+1
  have hzx : x≠z := by omega
  let p := L2.Form.eq (.var z) (.var x)
  have h : D T Γ (.imp (.eq (.var x) (.var y)) (.imp (.eq (.var x) (.var x)) (.eq (.var y) (.var x)))) := by
    simpa [p,L2.Form.subst0,Term.subst,hzx,z] using
      (lift (T:=T) (Γ:=Γ) (.ax (.eqSubst z (.var x) (.var y) p trivial trivial)))
  exact (under T Γ).mp ((under T Γ).imp_swap h) (lift (.ax (.eqRefl (.var x))))

theorem safeNumZero (x : Nat) (p : L2.Form) : SafeSubst0 x .zero p := by
  induction p <;> simp_all [SafeSubst0,Term.vars]

def indPrefix (x y : Nat) (p : L2.Form) : L2.Form :=
  .all0 x (.imp (.lt (.var x) (.var y)) p)

/-- Prefix induction is an actual derivation of the original arithmetic
induction schema. The input is the exact progressive formula with
literal substitution, not a semantic induction principle. -/
theorem strongInduction {x y : Nat} {p : L2.Form}
    (xy : x≠y) (arith : IsArith p) (yf : y∉p.freeNumVars)
    (fy : ∀ f∈Γ,y∉f.freeNumVars) (fx : ∀ f∈Γ,x∉f.freeNumVars)
    (safeY : SafeSubst0 x (.var y) p)
    (safeS : SafeSubst0 y (.succ (.var y)) p)
    (progress : D T Γ (.all0 y (.imp (indPrefix x y p) (p.subst0 x (.var y))))) :
    D T Γ (.all0 y (p.subst0 x (.var y))) := by
  let P := indPrefix x y p
  have pa : IsArith P := ⟨trivial,arith⟩
  have s0 : SafeSubst0 y .zero P := by
    exact safeNumZero y P
  have ss : SafeSubst0 y (.succ (.var y)) P := by
    simp [P,indPrefix,SafeSubst0,Term.vars,xy,safeS]
  have p0 : P.subst0 y .zero=.all0 x (.imp (.lt (.var x) .zero) p) := by
    simp [P,indPrefix,L2.Form.subst0,Term.subst,xy,substNumFresh p y .zero yf]
  have ps : P.subst0 y (.succ (.var y))=.all0 x (.imp (.lt (.var x) (.succ (.var y))) p) := by
    simp [P,indPrefix,L2.Form.subst0,Term.subst,xy,substNumFresh p y _ yf]
  have b : D T Γ (P.subst0 y .zero) := by
    rw [p0]
    let H := under T Γ
    exact gen0 (H.mp (H.ex_falso _ _) (lift (.ax (.ltZero (.var x))))) fx
  have step : D T (Γ++[P]) (P.subst0 y (.succ (.var y))) := by
    rw [ps]
    let H := under T (Γ++[P])
    have hp : D T (Γ++[P]) P := hyp (by simp)
    have hl : D T (Γ++[P]) (.imp (.lt (.var x) (.var y)) p) := all0Self hp
    have hy : D T (Γ++[P]) (p.subst0 x (.var y)) :=
      mp (all0Self (weaken progress (fun f hf=>List.mem_append_left _ hf))) hp
    have sub : D T (Γ++[P]) (.imp (.eq (.var y) (.var x)) (.imp (p.subst0 x (.var y)) p)) := by
      simpa only [substNumSelf] using
        (lift (T:=T) (Γ:=Γ++[P]) (.ax (.eqSubst x (.var y) (.var x) p safeY (safeNumSelf x p))))
    have he : D T (Γ++[P]) (.imp (.eq (.var x) (.var y)) p) :=
      H.imp_syl (eqSymmVar x y) (H.mp (H.imp_swap sub) hy)
    have bound : D T (Γ++[P]) (.imp (.lt (.var x) (.succ (.var y)))
        (.or (.lt (.var x) (.var y)) (.eq (.var x) (.var y)))) :=
      H.iff_mp (lift (.ax (.ltSucc (.var x) (.var y))))
    exact gen0 (H.imp_syl bound (H.or_elim hl he)) (by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fx f h
      · have e : f=P := by simpa using h
        subst f
        simp [P,indPrefix,L2.Form.freeNumVars])
  have d : D T Γ (.all0 y P) := induction pa s0 ss b step fy
  have hs : D T Γ (.all0 x (.imp (.lt (.var x) (.succ (.var y))) p)) := by
    rw [← ps]
    exact all0Elim d (.succ (.var y)) ss
  have h : D T Γ (.imp (.lt (.var y) (.succ (.var y))) (p.subst0 x (.var y))) := by
    simpa [L2.Form.subst0,Term.subst,Ne.symm xy] using
      (all0Elim hs (.var y) (by simp [SafeSubst0,safeY]))
  let H := under T Γ
  have lt : D T Γ (.lt (.var y) (.succ (.var y))) :=
    H.mp (H.iff_mpr (lift (.ax (.ltSucc (.var y) (.var y)))))
      (H.or_inr (lift (.ax (.eqRefl (.var y)))))
  exact gen0 (mp h lt) fy

#print axioms substNumFresh
#print axioms eqSymmVar
#print axioms strongInduction
end L2Logic.ACA0.Context
