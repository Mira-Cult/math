import L2Logic.BetaCRTStateOps

/-! Scope invariants for source-level CRT contexts. A whole state has
no free reserved witness or index name; individual opened witnesses
are chosen outside this list. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding

def FormClean (F : CRTData) (p : L2.Form) : Prop :=
  ∀ x∈F.names,x∉p.freeNumVars

def ContextClean (F : CRTData) (Γ : List L2.Form) : Prop :=
  ∀ f∈Γ,F.FormClean f

theorem formCleanEq {F : CRTData} {a b : Term} (ha : F.Clean a) (hb : F.Clean b) :
    F.FormClean (.eq a b) := by intro x hx; simp [L2.Form.freeNumVars,ha x hx,hb x hx]
theorem formCleanLt {F : CRTData} {a b : Term} (ha : F.Clean a) (hb : F.Clean b) :
    F.FormClean (.lt a b) := by intro x hx; simp [L2.Form.freeNumVars,ha x hx,hb x hx]
theorem formCleanImp {F : CRTData} {p q : L2.Form} (ha : F.FormClean p) (hb : F.FormClean q) :
    F.FormClean (.imp p q) := by intro x hx; simp [L2.Form.freeNumVars,ha x hx,hb x hx]
theorem formCleanNeg {F : CRTData} {p : L2.Form} (h : F.FormClean p) : F.FormClean (.neg p) := h
theorem formCleanAnd {F : CRTData} {p q : L2.Form} (ha : F.FormClean p) (hb : F.FormClean q) :
    F.FormClean (.and p q) := formCleanImp ha hb
theorem formCleanOr {F : CRTData} {p q : L2.Form} (ha : F.FormClean p) (hb : F.FormClean q) :
    F.FormClean (.or p q) := formCleanImp ha hb

theorem contextAppend {F : CRTData} {Γ Δ : List L2.Form} (h : F.ContextClean Γ) (k : F.ContextClean Δ) :
    F.ContextClean (Γ++Δ) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (k f)
theorem contextOne {F : CRTData} {p : L2.Form} (h : F.FormClean p) : F.ContextClean [p] := by
  intro f hf; have e : f=p:=by simpa using hf
  subst f
  exact h
theorem contextNo11 {F : CRTData} {Γ : List L2.Form} (h : F.ContextClean Γ) : ∀ f∈Γ,11∉f.freeNumVars :=
  fun f hf=>h f hf 11 (by simp [names])
theorem contextNoI {F : CRTData} {Γ : List L2.Form} (h : F.ContextClean Γ) : ∀ f∈Γ,F.iName∉f.freeNumVars :=
  fun f hf=>h f hf _ (by simp [names])

theorem modulusClean {F : CRTData} (ready : F.Ready) {i : Term} (hi : F.Clean i) :
    F.Clean (F.modulusAt i) :=
  cleanAdd (cleanNum 1) (cleanMul (cleanAdd hi (cleanNum 1)) ready.2.2.2.2.2)

theorem formCleanBeta {F : CRTData} {b c i v : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hi : F.Clean i) (hv : F.Clean v) :
    F.FormClean (betaL2 b c i v) := by
  intro x hx h
  rw [betaL2,L2Logic.ofPA_freeNumVars] at h
  exact (PALogic.PAControls.freeVars_betaForm_subset h).elim (hb x hx)
    (fun h=>h.elim (hc x hx) (fun h=>h.elim (hi x hx) (hv x hx)))

theorem formCleanResidue {F : CRTData} (ready : F.Ready) {i r : Term} (hi : F.Clean i) (hr : F.Clean r) :
    F.FormClean (F.residueAt i r) := by
  obtain ⟨_,hb,hc,hn,hw,_⟩:=ready
  exact formCleanOr (formCleanAnd (formCleanLt hi hn) (formCleanBeta hb hc hi hr))
    (formCleanAnd (formCleanEq hi hn) (formCleanEq hr hw))

theorem formCleanRowBody {F : CRTData} (ready : F.Ready) {A i r : Term}
    (hA : F.Clean A) (hi : F.Clean i) (hr : F.Clean r) : F.FormClean (F.bodyRow A i r) :=
  formCleanAnd (formCleanResidue ready hi hr) (formCleanBeta hA ready.2.2.2.2.2 hi hr)

-- Expand the fixed formula only for this scope calculation. The
-- free occurrences of each reserved bound name disappear by its
-- literal filter, irrespective of the sizes of the input terms.
theorem stateExClean {F : CRTData} (ready : F.Ready) {k : Term} (hk : F.Clean k) :
    F.FormClean (F.stateEx k) := by
  intro x hx
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have a:=hb x hx; have b:=hc x hx; have c:=hn x hx; have d:=hw x hx; have e:=hC x hx; have f:=hk x hx
  simp [stateEx,state,prefixState,row,bodyRow,residueAt,residue,betaL2,betaForm,
    PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,L2Logic.L2.ofPA,
    multiples,multipleAt,divides,inverses,inverseAt,inverseFormula,congFormula,modulusAt,betaMod,betaProduct,
    L2.Form.and,L2.Form.or,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,Term.num,a,b,c,d,e,f]

theorem stateClean {F : CRTData} (ready : F.Ready) {A P k : Term} (hA : F.Clean A) (hP : F.Clean P) (hk : F.Clean k) :
    F.FormClean (F.state A P k) := by
  intro x hx
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have a:=hb x hx; have b:=hc x hx; have c:=hn x hx; have d:=hw x hx; have e:=hC x hx; have f:=hk x hx
  have g:=hA x hx; have l:=hP x hx
  simp [state,prefixState,row,bodyRow,residueAt,residue,betaL2,betaForm,
    PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,L2Logic.L2.ofPA,
    multiples,multipleAt,divides,inverses,inverseAt,inverseFormula,congFormula,modulusAt,betaMod,betaProduct,
    L2.Form.and,L2.Form.or,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,Term.num,a,b,c,d,e,f,g,l]

theorem innerStateClean {F : CRTData} (ready : F.Ready) {A k : Term} (hA : F.Clean A) (hk : F.Clean k) :
    F.FormClean (.ex0 F.pName (F.state A (.var F.pName) k)) := by
  intro x hx
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  have a:=hb x hx; have b:=hc x hx; have c:=hn x hx; have d:=hw x hx; have e:=hC x hx; have f:=hk x hx
  have g:=hA x hx
  simp [state,prefixState,row,bodyRow,residueAt,residue,betaL2,betaForm,
    PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,L2Logic.L2.ofPA,
    multiples,multipleAt,divides,inverses,inverseAt,inverseFormula,congFormula,modulusAt,betaMod,betaProduct,
    L2.Form.and,L2.Form.or,L2.Form.ex0,L2.Form.freeNumVars,Term.vars,Term.num,a,b,c,d,e,f,g]

theorem invariantClean {F : CRTData} (ready : F.Ready) {k : Term} (hk : F.Clean k) :
    F.FormClean (F.invariant k) :=
  formCleanImp (formCleanLt hk (cleanSucc (cleanSucc ready.2.2.2.1))) (stateExClean ready hk)

#print axioms stateClean
#print axioms invariantClean
end L2Logic.ACA0.Context.CRTData
