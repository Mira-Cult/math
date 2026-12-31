import L2Logic.BetaCRTStateOps

/-! Literal bounded-prefix elimination and fresh witnesses for the
three finite CRT state clauses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

/-- Index terms can be the invariant's bound index itself, but must
avoid all other binders. -/
def IndexClean (F : CRTData) (t : Term) : Prop := ∀ x∈F.names,x≠F.iName→x∉t.vars

theorem indexOfClean {F : CRTData} {t : Term} (h : F.Clean t) : F.IndexClean t :=
  fun x hx _=>h x hx

theorem indexSelf (F : CRTData) : F.IndexClean (.var F.iName) := by
  intro x hx ne
  simp [Term.vars,ne]

theorem index11 {F : CRTData} (ready : F.Ready) {t : Term} (h : F.IndexClean t) : 11∉t.vars :=
  h _ (by simp [names]) (by have h:=ready.1; unfold iName; omega)
theorem indexR {F : CRTData} {t : Term} (h : F.IndexClean t) : F.rName∉t.vars :=
  h _ (by simp [names]) (by unfold iName rName; omega)
theorem indexD {F : CRTData} {t : Term} (h : F.IndexClean t) : F.dName∉t.vars :=
  h _ (by simp [names]) (by unfold iName dName; omega)
theorem indexX {F : CRTData} {t : Term} (h : F.IndexClean t) : F.xName∉t.vars :=
  h _ (by simp [names]) (by unfold iName xName; omega)
theorem indexU {F : CRTData} {t : Term} (h : F.IndexClean t) : F.uName∉t.vars :=
  h _ (by simp [names]) (by unfold iName uName; omega)
theorem indexV {F : CRTData} {t : Term} (h : F.IndexClean t) : F.vName∉t.vars :=
  h _ (by simp [names]) (by unfold iName vName; omega)

theorem prefixSubI {F : CRTData} (ready : F.Ready) {A k i : Term} (ha : F.Clean A) (hk : F.Clean k) :
    (L2.Form.imp (.lt (.var F.iName) k) (F.row A (.var F.iName))).subst0 F.iName i =
      .imp (.lt i k) (F.row A i) := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have h11 : F.iName≠11:=by unfold iName; omega
  have hr : F.rName≠F.iName:=by unfold iName rName; omega
  simp [row,bodyRow,residueAt,residue,L2.Form.ex0,L2.Form.and,L2.Form.or,L2.Form.subst0,Term.subst,
    betaSubst _ _ _ _ _ _ h11,hr,term_subst_of_not_mem F.b _ _ (noI hb),term_subst_of_not_mem F.c _ _ (noI hc),
    term_subst_of_not_mem F.n _ _ (noI hn),term_subst_of_not_mem F.w _ _ (noI hw),
    term_subst_of_not_mem F.C _ _ (noI hC),term_subst_of_not_mem A _ _ (noI ha),
    term_subst_of_not_mem k _ _ (noI hk)]

theorem rowAt {F : CRTData} (ready : F.Ready) {A k i : Term} (ha : F.Clean A) (hk : F.Clean k)
    (hi : F.IndexClean i) (d : D T Γ (F.prefixState A k)) (h : D T Γ (.lt i k)) : D T Γ (F.row A i) := by
  have e := all0Elim (p:=.imp (.lt (.var F.iName) k) (F.row A (.var F.iName))) d i
    (by simp [row,bodyRow,residueAt,residue,L2.Form.ex0,L2.Form.and,L2.Form.or,SafeSubst0,
      indexR hi,betaSafe _ _ _ _ _ _ (index11 ready hi)])
  rw [prefixSubI ready ha hk] at e
  exact mp e h

theorem multipleSubI {F : CRTData} (ready : F.Ready) {P k i : Term} (hp : F.Clean P) (hk : F.Clean k) :
    (L2.Form.imp (.lt (.var F.iName) k) (F.multipleAt P (.var F.iName))).subst0 F.iName i =
      .imp (.lt i k) (F.multipleAt P i) := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have hd : F.dName≠F.iName:=by unfold dName iName; omega
  simp [multipleAt,modulusAt,divides,betaMod,betaProduct,L2.Form.ex0,L2.Form.subst0,Term.subst,Term.num,
    hd,term_subst_of_not_mem F.C _ _ (noI hC),term_subst_of_not_mem P _ _ (noI hp),
    term_subst_of_not_mem k _ _ (noI hk)]

theorem divisorAt {F : CRTData} (ready : F.Ready) {P k i : Term} (hp : F.Clean P) (hk : F.Clean k)
    (hi : F.IndexClean i) (d : D T Γ (F.multiples P k)) (h : D T Γ (.lt i k)) :
    D T Γ (F.multipleAt P i) := by
  have e := all0Elim (p:=.imp (.lt (.var F.iName) k) (F.multipleAt P (.var F.iName))) d i
    (by simp [multipleAt,divides,L2.Form.ex0,SafeSubst0,indexD hi])
  rw [multipleSubI ready hp hk] at e
  exact mp e h

theorem inverseSubI {F : CRTData} (ready : F.Ready) {P k i : Term} (hp : F.Clean P) (hk : F.Clean k) :
    (L2.Form.imp (.neg (.lt (.var F.iName) k))
      (.imp (.lt (.var F.iName) (.succ F.n)) (F.inverseAt P (.var F.iName)))).subst0 F.iName i =
      .imp (.neg (.lt i k)) (.imp (.lt i (.succ F.n)) (F.inverseAt P i)) := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have hx : F.xName≠F.iName:=by unfold xName iName; omega
  have hu : F.uName≠F.iName:=by unfold uName iName; omega
  have hv : F.vName≠F.iName:=by unfold vName iName; omega
  simp [inverseAt,modulusAt,inverseFormula,congFormula,betaMod,betaProduct,L2.Form.ex0,L2.Form.subst0,Term.subst,Term.num,
    hx,hu,hv,term_subst_of_not_mem F.C _ _ (noI hC),term_subst_of_not_mem P _ _ (noI hp),
    term_subst_of_not_mem F.n _ _ (noI hn),term_subst_of_not_mem k _ _ (noI hk)]

theorem futureAt {F : CRTData} (ready : F.Ready) {P k i : Term} (hp : F.Clean P) (hk : F.Clean k)
    (hi : F.IndexClean i) (d : D T Γ (F.inverses P k))
    (h : D T Γ (.neg (.lt i k))) (l : D T Γ (.lt i (.succ F.n))) : D T Γ (F.inverseAt P i) := by
  have e := all0Elim (p:=.imp (.neg (.lt (.var F.iName) k))
      (.imp (.lt (.var F.iName) (.succ F.n)) (F.inverseAt P (.var F.iName)))) d i
    (by simp [inverseAt,inverseFormula,congFormula,L2.Form.ex0,SafeSubst0,indexX hi,indexU hi,indexV hi])
  rw [inverseSubI ready hp hk] at e
  exact mp (mp e h) l

theorem rowSubR {F : CRTData} (ready : F.Ready) {A i r : Term} (ha : F.Clean A) (hi : F.IndexClean i) :
    (F.bodyRow A i (.var F.rName)).subst0 F.rName r=F.bodyRow A i r := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have h11 : F.rName≠11:=by unfold rName; omega
  simp [bodyRow,residueAt,residue,L2.Form.and,L2.Form.or,L2.Form.subst0,
    betaSubst _ _ _ _ _ _ h11,Term.subst,term_subst_of_not_mem F.b _ _ (noR hb),
    term_subst_of_not_mem F.c _ _ (noR hc),term_subst_of_not_mem F.n _ _ (noR hn),
    term_subst_of_not_mem F.w _ _ (noR hw),term_subst_of_not_mem F.C _ _ (noR hC),
    term_subst_of_not_mem A _ _ (noR ha),term_subst_of_not_mem i _ _ (indexR hi)]

theorem rowIntro {F : CRTData} (ready : F.Ready) {A i r : Term} (ha : F.Clean A) (hi : F.IndexClean i)
    (hr : 11∉r.vars) (d : D T Γ (F.bodyRow A i r)) : D T Γ (F.row A i) := by
  apply ex0Intro (s:=r)
  · simp [bodyRow,residueAt,residue,L2.Form.and,L2.Form.or,SafeSubst0,betaSafe _ _ _ _ _ _ hr]
  · rwa [rowSubR ready ha hi]

theorem withRow {F : CRTData} (ready : F.Ready) {A i : Term} (ha : F.Clean A) (hi : F.IndexClean i)
    {goal : L2.Form} (d : D T Γ (F.row A i)) (avoid : List Nat)
    (branch : ∀ r : Nat, r∉avoid → F.Clean (.var r) →
      D T (Γ++[F.bodyRow A i (.var r)]) goal) : D T Γ goal := by
  have noShadow : F.rName∉boundNums (F.bodyRow A i (.var F.rName)) := by
    have h:=ready.1
    simp [bodyRow,residueAt,residue,L2.Form.and,L2.Form.or,boundNums,rName]
    omega
  apply withExistsFresh d noShadow (F.names++avoid)
  intro r _ hr _ _
  rw [rowSubR ready ha hi]
  exact branch r (fun h=>hr (List.mem_append_right _ h)) (cleanVar F (fun h=>hr (List.mem_append_left _ h)))

theorem withMultiple {F : CRTData} (ready : F.Ready) {P i : Term} (hp : F.Clean P) (hi : F.IndexClean i)
    {goal : L2.Form} (d : D T Γ (F.multipleAt P i)) (avoid : List Nat)
    (branch : ∀ k : Nat, k∉avoid → F.Clean (.var k) →
      D T (Γ++[.eq P (.mul (F.modulusAt i) (.var k))]) goal) : D T Γ goal := by
  let p:=L2.Form.eq P (.mul (F.modulusAt i) (.var F.dName))
  apply withExistsFresh (p:=p) d (by simp [p,boundNums]) (F.names++avoid)
  intro k _ hk _ _
  have hC:=ready.2.2.2.2.2
  have he : p.subst0 F.dName (.var k)=.eq P (.mul (F.modulusAt i) (.var k)) := by
    simp [p,modulusAt,betaMod,betaProduct,L2.Form.subst0,Term.subst,Term.num,
      term_subst_of_not_mem F.C _ _ (noD hC),term_subst_of_not_mem i _ _ (indexD hi),term_subst_of_not_mem P _ _ (noD hp)]
  rw [he]
  exact branch k (fun h=>hk (List.mem_append_right _ h)) (cleanVar F (fun h=>hk (List.mem_append_left _ h)))

theorem multipleIntro {F : CRTData} (ready : F.Ready) {P i k : Term} (hp : F.Clean P) (hi : F.IndexClean i)
    (d : D T Γ (.eq P (.mul (F.modulusAt i) k))) : D T Γ (F.multipleAt P i) := by
  have hC:=ready.2.2.2.2.2
  apply dividesIntro (w:=k) (by simp [modulusAt,betaMod,betaProduct,Term.vars,Term.num,noD hC,indexD hi]) (noD hp)
  exact d

#print axioms rowAt
#print axioms divisorAt
#print axioms futureAt
#print axioms withRow
#print axioms withMultiple
end L2Logic.ACA0.Context.CRTData
