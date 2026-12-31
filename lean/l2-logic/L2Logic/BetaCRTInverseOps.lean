import L2Logic.BetaCRTAccess

/-! Fresh actual inverse witnesses for the bounded future-inverse
clause. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

def invCong (F : CRTData) (P i X : Term) :=
  congFormula F.uName F.vName (F.modulusAt i) (P *ₜ X) (.num 1)
def invBody (F : CRTData) (P i X U V : Term) : L2.Form :=
  .eq (P *ₜ X +ₜ F.modulusAt i *ₜ U) (.num 1 +ₜ F.modulusAt i *ₜ V)
def invContext (F : CRTData) (Γ : List L2.Form) (P i X U V : Term) : List L2.Form :=
  Γ++[F.invCong P i X]++[.ex0 F.vName (F.invBody P i X U (.var F.vName))]++[F.invBody P i X U V]

theorem modNoX {F : CRTData} (ready : F.Ready) {i : Term} (hi : F.IndexClean i) :
    F.xName∉(F.modulusAt i).vars := by
  simp [modulusAt,betaMod,betaProduct,Term.vars,Term.num,indexX hi,noX ready.2.2.2.2.2]
theorem modNoU {F : CRTData} (ready : F.Ready) {i : Term} (hi : F.IndexClean i) :
    F.uName∉(F.modulusAt i).vars := by
  simp [modulusAt,betaMod,betaProduct,Term.vars,Term.num,indexU hi,noU ready.2.2.2.2.2]
theorem modNoV {F : CRTData} (ready : F.Ready) {i : Term} (hi : F.IndexClean i) :
    F.vName∉(F.modulusAt i).vars := by
  simp [modulusAt,betaMod,betaProduct,Term.vars,Term.num,indexV hi,noV ready.2.2.2.2.2]

theorem inverseAtIntro {F : CRTData} (ready : F.Ready) {P i X : Term}
    (hp : F.Clean P) (hi : F.IndexClean i) (hX : F.Clean X)
    (p : Congruence T Γ (F.modulusAt i) (P *ₜ X) (.num 1)) (hvl : F.vName∉p.left.vars) :
    D T Γ (F.inverseAt P i) :=
  inverseIntro p (by unfold xName uName; omega) (by unfold xName vName; omega) (by unfold uName vName; omega)
    ⟨modNoX ready hi,noX hp⟩ ⟨modNoU ready hi,noU hp,noU hX⟩ ⟨modNoV ready hi,noV hp,noV hX⟩ hvl

theorem withInverse {F : CRTData} (ready : F.Ready) {P i : Term} (hp : F.Clean P) (hi : F.IndexClean i)
    {goal : L2.Form} (d : D T Γ (F.inverseAt P i)) (avoid : List Nat)
    (branch : ∀ x u v : Nat, x∉avoid → u∉avoid → v∉avoid →
      F.Clean (.var x) → F.Clean (.var u) → F.Clean (.var v) →
      D T (F.invContext Γ P i (.var x) (.var u) (.var v)) goal) :
    D T Γ goal := by
  have nShadowX : F.xName∉boundNums (F.invCong P i (.var F.xName)) := by
    simp [invCong,congFormula,L2.Form.ex0,boundNums,xName,uName,vName]
  apply withExistsFresh (p:=F.invCong P i (.var F.xName)) d nShadowX (F.names++avoid)
  intro x _ hx _ _
  have cleanX := cleanVar F (fun h=>hx (List.mem_append_left _ h))
  have eX : (F.invCong P i (.var F.xName)).subst0 F.xName (.var x)=F.invCong P i (.var x) := by
    have hu : F.uName≠F.xName:=by unfold uName xName; omega
    have hv : F.vName≠F.xName:=by unfold vName xName; omega
    simp [invCong,congFormula,L2.Form.ex0,L2.Form.subst0,Term.subst,Term.num,hu,hv,
      term_subst_of_not_mem (F.modulusAt i) _ _ (modNoX ready hi),term_subst_of_not_mem P _ _ (noX hp)]
  rw [eX]
  let Δ:=Γ++[F.invCong P i (.var x)]
  have dx : D T Δ (F.invCong P i (.var x)):=hyp (by simp [Δ])
  let E:=L2.Form.ex0 F.vName (F.invBody P i (.var x) (.var F.uName) (.var F.vName))
  have nShadowU : F.uName∉boundNums E := by
    have hxu : x≠F.uName := Ne.symm (by simpa [Term.vars] using noU cleanX)
    simp [E,invBody,L2.Form.ex0,boundNums,uName,vName]
  apply withExistsFresh (p:=E) dx nShadowU (F.names++avoid)
  intro u _ hu _ _
  have cleanU := cleanVar F (fun h=>hu (List.mem_append_left _ h))
  have eU : E.subst0 F.uName (.var u)=.ex0 F.vName (F.invBody P i (.var x) (.var u) (.var F.vName)) := by
    have hv : F.vName≠F.uName:=by unfold vName uName; omega
    have hxu : x≠F.uName := Ne.symm (by simpa [Term.vars] using noU cleanX)
    simp [E,invBody,L2.Form.ex0,L2.Form.subst0,Term.subst,Term.num,hv,
      term_subst_of_not_mem (F.modulusAt i) _ _ (modNoU ready hi),term_subst_of_not_mem P _ _ (noU hp),
      hxu]
  rw [eU]
  let E2:=L2.Form.ex0 F.vName (F.invBody P i (.var x) (.var u) (.var F.vName))
  let Δ':=Δ++[E2]
  have du : D T Δ' E2:=hyp (by simp [Δ'])
  apply withExistsFresh (p:=F.invBody P i (.var x) (.var u) (.var F.vName)) du
    (by simp [invBody,boundNums]) (F.names++avoid)
  intro v _ hv _ _
  have cleanV := cleanVar F (fun h=>hv (List.mem_append_left _ h))
  have eV : (F.invBody P i (.var x) (.var u) (.var F.vName)).subst0 F.vName (.var v)=
      F.invBody P i (.var x) (.var u) (.var v) := by
    have hxv : x≠F.vName := Ne.symm (by simpa [Term.vars] using noV cleanX)
    have huv : u≠F.vName := Ne.symm (by simpa [Term.vars] using noV cleanU)
    simp [invBody,L2.Form.subst0,Term.subst,Term.num,
      term_subst_of_not_mem (F.modulusAt i) _ _ (modNoV ready hi),term_subst_of_not_mem P _ _ (noV hp),
      hxv,huv]
  rw [eV]
  exact branch x u v (fun h=>hx (List.mem_append_right _ h)) (fun h=>hu (List.mem_append_right _ h))
    (fun h=>hv (List.mem_append_right _ h)) cleanX cleanU cleanV

#print axioms inverseAtIntro
#print axioms withInverse
end L2Logic.ACA0.Context.CRTData
