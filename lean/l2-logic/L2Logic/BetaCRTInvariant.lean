import L2Logic.BetaCRTResidues
import L2Logic.BetaPairwiseInverse

/-! Fixed arithmetic prefixState invariant for the finite beta-extension
argument. State parameters are the current common solution A and
the product P of processed moduli. All quantifiers are original L2
numeric quantifiers. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure CRTData where
  b : Term
  c : Term
  n : Term
  w : Term
  C : Term
  base : Nat
  jCommon : Nat
  kCommon : Nat

namespace CRTData
def aName (F : CRTData) := F.base
def pName (F : CRTData) := F.base+1
def iName (F : CRTData) := F.base+2
def rName (F : CRTData) := F.base+3
def dName (F : CRTData) := F.base+4
def xName (F : CRTData) := F.base+5
def uName (F : CRTData) := F.base+6
def vName (F : CRTData) := F.base+7
def names (F : CRTData) : List Nat :=
  [11,F.aName,F.pName,F.iName,F.rName,F.dName,F.xName,F.uName,F.vName,F.jCommon,F.kCommon]
def Clean (F : CRTData) (t : Term) : Prop := ∀ x∈F.names,x∉t.vars
def Ready (F : CRTData) : Prop :=
  11<F.base ∧ F.Clean F.b ∧ F.Clean F.c ∧ F.Clean F.n ∧ F.Clean F.w ∧ F.Clean F.C
def CommonReady (F : CRTData) := F.jCommon<F.base ∧ F.kCommon<F.base ∧ F.jCommon≠F.kCommon

theorem cleanVar (F : CRTData) {x : Nat} (h : x∉F.names) : F.Clean (.var x) := by
  intro y hy
  simp [Term.vars]
  intro e; subst y; exact h hy

theorem cleanSucc {F : CRTData} {a : Term} (h : F.Clean a) : F.Clean (.succ a) := h
theorem cleanZero {F : CRTData} : F.Clean .zero := by intro x hx; simp [Term.vars]
theorem cleanNum {F : CRTData} (n : Nat) : F.Clean (.num n) := by
  intro x hx
  induction n <;> simp_all [Term.num,Term.vars]

theorem cleanAdd {F : CRTData} {a b : Term} (ha : F.Clean a) (hb : F.Clean b) : F.Clean (.add a b) := by
  intro x hx
  simp [Term.vars,ha x hx,hb x hx]
theorem cleanMul {F : CRTData} {a b : Term} (ha : F.Clean a) (hb : F.Clean b) : F.Clean (.mul a b) := by
  intro x hx
  simp [Term.vars,ha x hx,hb x hx]

theorem no11 {F : CRTData} {t : Term} (h : F.Clean t) : 11∉t.vars := h 11 (by simp [names])
theorem noA {F : CRTData} {t : Term} (h : F.Clean t) : F.aName∉t.vars := h _ (by simp [names])
theorem noP {F : CRTData} {t : Term} (h : F.Clean t) : F.pName∉t.vars := h _ (by simp [names])
theorem noI {F : CRTData} {t : Term} (h : F.Clean t) : F.iName∉t.vars := h _ (by simp [names])
theorem noR {F : CRTData} {t : Term} (h : F.Clean t) : F.rName∉t.vars := h _ (by simp [names])
theorem noD {F : CRTData} {t : Term} (h : F.Clean t) : F.dName∉t.vars := h _ (by simp [names])
theorem noX {F : CRTData} {t : Term} (h : F.Clean t) : F.xName∉t.vars := h _ (by simp [names])
theorem noU {F : CRTData} {t : Term} (h : F.Clean t) : F.uName∉t.vars := h _ (by simp [names])
theorem noV {F : CRTData} {t : Term} (h : F.Clean t) : F.vName∉t.vars := h _ (by simp [names])

theorem noJCommon {F : CRTData} {t : Term} (h : F.Clean t) : F.jCommon∉t.vars := h _ (by simp [names])
theorem noKCommon {F : CRTData} {t : Term} (h : F.Clean t) : F.kCommon∉t.vars := h _ (by simp [names])

def residueAt (F : CRTData) (i r : Term) := residue F.b F.c F.n F.w i r
def bodyRow (F : CRTData) (A i r : Term) : L2.Form :=
  .and (F.residueAt i r) (betaL2 A F.C i r)
def row (F : CRTData) (A i : Term) : L2.Form :=
  .ex0 F.rName (F.bodyRow A i (.var F.rName))
def prefixState (F : CRTData) (A k : Term) : L2.Form :=
  .all0 F.iName (.imp (.lt (.var F.iName) k) (F.row A (.var F.iName)))
def modulusAt (F : CRTData) (i : Term) := betaMod F.C i
def multipleAt (F : CRTData) (P i : Term) := divides F.dName (F.modulusAt i) P
def multiples (F : CRTData) (P k : Term) : L2.Form :=
  .all0 F.iName (.imp (.lt (.var F.iName) k) (F.multipleAt P (.var F.iName)))
def inverseAt (F : CRTData) (P i : Term) :=
  inverseFormula F.xName F.uName F.vName (F.modulusAt i) P
def inverses (F : CRTData) (P k : Term) : L2.Form :=
  .all0 F.iName (.imp (.neg (.lt (.var F.iName) k))
    (.imp (.lt (.var F.iName) (.succ F.n)) (F.inverseAt P (.var F.iName))))
def state (F : CRTData) (A P k : Term) : L2.Form :=
  .and (F.prefixState A k) (.and (F.multiples P k) (F.inverses P k))
def stateEx (F : CRTData) (k : Term) : L2.Form :=
  .ex0 F.aName (.ex0 F.pName (F.state (.var F.aName) (.var F.pName) k))
def invariant (F : CRTData) (k : Term) : L2.Form :=
  .imp (.lt k (.succ (.succ F.n))) (F.stateEx k)

theorem stateArith (F : CRTData) (A P k : Term) : IsArith (F.state A P k) := by
  simp [state,prefixState,row,bodyRow,residueAt,residue,betaL2,betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,
    PALogic.Spec.PA.Form.ex,ofPA,multiples,multipleAt,divides,inverses,inverseAt,inverseFormula,congFormula,
    L2.Form.and,L2.Form.or,L2.Form.ex0,IsArith]

theorem invariantArith (F : CRTData) (k : Term) : IsArith (F.invariant k) := by
  simp [invariant,stateEx,L2.Form.ex0,IsArith,stateArith]

structure StateProof (T : L2.Form→Prop) (Γ : List L2.Form) (F : CRTData) (A P k : Term) : Prop where
  pref : D T Γ (F.prefixState A k)
  mult : D T Γ (F.multiples P k)
  inv : D T Γ (F.inverses P k)

theorem StateProof.ofDerives {F : CRTData} {A P k : Term} (d : D T Γ (F.state A P k)) :
    StateProof T Γ F A P k := by
  let H:=under T Γ
  have a := H.mp (H.and_left _ _) d
  have b := H.mp (H.and_right _ _) d
  exact ⟨a,H.mp (H.and_left _ _) b,H.mp (H.and_right _ _) b⟩
theorem StateProof.toDerives {F : CRTData} {A P k : Term} (d : StateProof T Γ F A P k) :
    D T Γ (F.state A P k) :=
  (under T Γ).and_intro d.pref ((under T Γ).and_intro d.mult d.inv)

theorem StateProof.weaken {F : CRTData} {A P k : Term} {Δ : List L2.Form}
    (d : StateProof T Γ F A P k) (h : ∀ f∈Γ,f∈Δ) : StateProof T Δ F A P k :=
  ⟨Context.weaken d.pref h,Context.weaken d.mult h,Context.weaken d.inv h⟩

end CRTData

/-! Exact substitution laws for the beta formula used in the state. -/
theorem betaSubst (b c i v : Term) (x : Nat) (w : Term) (h : x≠11) :
    (betaL2 b c i v).subst0 x w=betaL2 (b.subst x w) (c.subst x w) (i.subst x w) (v.subst x w) := by
  rw [betaL2,betaL2,← L2Logic.ofPA_subst0]
  simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
    PALogic.Spec.PA.Form.subst,Term.subst,Ne.symm h,Term.num]

theorem betaSafe (b c i v : Term) (x : Nat) (w : Term) (h : 11∉w.vars) :
    SafeSubst0 x w (betaL2 b c i v) := by
  rw [betaL2,L2Logic.ofPA_safeSubst0]
  simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
    PALogic.Spec.PA.SafeSubst,h]

@[simp] theorem betaBoundNums (b c i v : Term) : boundNums (betaL2 b c i v)=[11] := rfl

#print axioms CRTData.stateArith
#print axioms CRTData.StateProof.ofDerives
#print axioms betaSubst
end L2Logic.ACA0.Context
