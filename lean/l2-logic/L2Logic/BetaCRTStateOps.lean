import L2Logic.BetaCRTInvariant

/-! Checked syntax and fresh witness operations for the exact finite
CRT invariant. These are all source calculus derivation transformers. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem stateSubst (F : CRTData) (A P k : Term) (x : Nat) (t : Term)
    (h11 : x≠11) (hi : x≠F.iName) (hr : x≠F.rName) (hd : x≠F.dName)
    (hx : x≠F.xName) (hu : x≠F.uName) (hv : x≠F.vName)
    (hb : x∉F.b.vars) (hc : x∉F.c.vars) (hn : x∉F.n.vars)
    (hw : x∉F.w.vars) (hC : x∉F.C.vars) :
    (F.state A P k).subst0 x t=F.state (A.subst x t) (P.subst x t) (k.subst x t) := by
  simp [state,prefixState,row,bodyRow,residueAt,residue,multiples,multipleAt,inverses,inverseAt,modulusAt,
    inverseFormula,congFormula,divides,betaMod,betaProduct,L2.Form.and,L2.Form.or,L2.Form.ex0,L2.Form.subst0,
    betaSubst _ _ _ _ _ _ h11,Term.subst,Term.num,Ne.symm hi,Ne.symm hr,Ne.symm hd,Ne.symm hx,Ne.symm hu,Ne.symm hv,
    term_subst_of_not_mem F.b x t hb,term_subst_of_not_mem F.c x t hc,term_subst_of_not_mem F.n x t hn,
    term_subst_of_not_mem F.w x t hw,term_subst_of_not_mem F.C x t hC]

theorem stateSafe (F : CRTData) (A P k : Term) (x : Nat) {t : Term} (h : F.Clean t) :
    SafeSubst0 x t (F.state A P k) := by
  simp [state,prefixState,row,bodyRow,residueAt,residue,multiples,multipleAt,inverses,inverseAt,modulusAt,
    inverseFormula,congFormula,divides,L2.Form.and,L2.Form.or,L2.Form.ex0,SafeSubst0,betaSafe _ _ _ _ _ _ (no11 h),
    (noI h),(noR h),(noD h),(noX h),(noU h),(noV h)]

theorem stateNoA (F : CRTData) (A P k : Term) (ready : F.Ready) : F.aName∉boundNums (F.state A P k) := by
  have h:=ready.1
  simp [state,prefixState,row,bodyRow,residueAt,residue,multiples,multipleAt,inverses,inverseAt,
    inverseFormula,congFormula,divides,L2.Form.and,L2.Form.or,L2.Form.ex0,boundNums,
    aName,iName,rName,dName,xName,uName,vName]
  omega

theorem stateNoP (F : CRTData) (A P k : Term) (ready : F.Ready) : F.pName∉boundNums (F.state A P k) := by
  have h:=ready.1
  simp [state,prefixState,row,bodyRow,residueAt,residue,multiples,multipleAt,inverses,inverseAt,
    inverseFormula,congFormula,divides,L2.Form.and,L2.Form.or,L2.Form.ex0,boundNums,
    pName,iName,rName,dName,xName,uName,vName]
  omega

theorem stateSubA (F : CRTData) (ready : F.Ready) (P k a : Term) (hP : F.aName∉P.vars) (hk : F.Clean k) :
    (F.state (.var F.aName) P k).subst0 F.aName a=F.state a P k := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  rw [stateSubst F _ _ _ _ _ (by unfold aName; omega) (by simp [aName,iName])
    (by simp [aName,rName]) (by simp [aName,dName]) (by simp [aName,xName]) (by simp [aName,uName])
    (by simp [aName,vName]) (noA hb) (noA hc) (noA hn) (noA hw) (noA hC)]
  simp [Term.subst,term_subst_of_not_mem P _ _ hP,term_subst_of_not_mem k _ _ (noA hk)]

theorem stateSubP (F : CRTData) (ready : F.Ready) (A k p : Term) (hA : F.Clean A) (hk : F.Clean k) :
    (F.state A (.var F.pName) k).subst0 F.pName p=F.state A p k := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  rw [stateSubst F _ _ _ _ _ (by unfold pName; omega) (by unfold pName iName; omega)
    (by unfold pName rName; omega) (by unfold pName dName; omega)
    (by unfold pName xName; omega) (by unfold pName uName; omega)
    (by unfold pName vName; omega) (noP hb) (noP hc) (noP hn) (noP hw) (noP hC)]
  simp [Term.subst,term_subst_of_not_mem A _ _ (noP hA),term_subst_of_not_mem k _ _ (noP hk)]

theorem stateIntro {F : CRTData} (ready : F.Ready) {A P k : Term} (hA : F.Clean A) (hP : F.Clean P) (hk : F.Clean k)
    (d : StateProof T Γ F A P k) : D T Γ (F.stateEx k) := by
  have e : D T Γ (.ex0 F.pName (F.state A (.var F.pName) k)) :=
    ex0Intro (s:=P) (stateSafe F _ _ _ _ hP) (by rw [stateSubP F ready A k P hA hk]; exact d.toDerives)
  apply ex0Intro (s:=A)
  · simp [L2.Form.ex0,SafeSubst0,(noP hA),stateSafe F _ _ _ _ hA]
  · have eq : (L2.Form.ex0 F.pName (F.state (.var F.aName) (.var F.pName) k)).subst0 F.aName A =
        .ex0 F.pName (F.state A (.var F.pName) k) := by
      have hpa : F.pName≠F.aName := by simp [aName,pName]
      have hap : F.aName∉(Term.var F.pName).vars := by simp [Term.vars,Ne.symm hpa]
      simp only [L2.Form.ex0,L2.Form.subst0,ite_eq_right hpa,stateSubA F ready _ k A hap hk]
    change D T Γ ((L2.Form.ex0 F.pName (F.state (.var F.aName) (.var F.pName) k)).subst0 F.aName A)
    rwa [eq]

theorem withState {F : CRTData} (ready : F.Ready) {k : Term} (hk : F.Clean k)
    {goal : L2.Form} (d : D T Γ (F.stateEx k)) (avoid : List Nat)
    (branch : ∀ a p, a∉avoid → p∉avoid → F.Clean (.var a) → F.Clean (.var p) →
      StateProof T ((Γ++[.ex0 F.pName (F.state (.var a) (.var F.pName) k)])++[F.state (.var a) (.var p) k])
        F (.var a) (.var p) k →
      D T ((Γ++[.ex0 F.pName (F.state (.var a) (.var F.pName) k)])++[F.state (.var a) (.var p) k]) goal) :
    D T Γ goal := by
  have noShadow : F.aName∉boundNums (.ex0 F.pName (F.state (.var F.aName) (.var F.pName) k)) := by
    simp only [L2.Form.ex0,boundNums,List.mem_cons,not_or]
    exact ⟨by simp [aName,pName],stateNoA F _ _ _ ready⟩
  apply withExistsFresh d noShadow (F.names++avoid)
  intro a _ fa _ _
  have cleanA : F.Clean (.var a) := cleanVar F (fun h=>fa (List.mem_append_left _ h))
  have eqA : (L2.Form.ex0 F.pName (F.state (.var F.aName) (.var F.pName) k)).subst0 F.aName (.var a) =
      .ex0 F.pName (F.state (.var a) (.var F.pName) k) := by
    have hpa : F.pName≠F.aName := by simp [aName,pName]
    have hap : F.aName∉(Term.var F.pName).vars := by simp [Term.vars,Ne.symm hpa]
    simp only [L2.Form.ex0,L2.Form.subst0,ite_eq_right hpa,stateSubA F ready _ k (.var a) hap hk]
  rw [eqA]
  let E:=L2.Form.ex0 F.pName (F.state (.var a) (.var F.pName) k)
  have hE : D T (Γ++[E]) E:=hyp (by simp)
  apply withExistsFresh hE (stateNoP F _ _ _ ready) (F.names++avoid)
  intro p _ fp _ _
  have cleanP : F.Clean (.var p) := cleanVar F (fun h=>fp (List.mem_append_left _ h))
  rw [stateSubP F ready (.var a) k (.var p) cleanA hk]
  exact branch a p (fun h=>fa (List.mem_append_right _ h)) (fun h=>fp (List.mem_append_right _ h)) cleanA cleanP
    (.ofDerives (hyp (by simp)))

#print axioms stateIntro
#print axioms withState
end L2Logic.ACA0.Context.CRTData
