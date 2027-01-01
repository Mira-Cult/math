import OrdinalAnalysisAdaptersGroundReader436.DescentSource
import L2Logic.PRTotalityComposition
set_option autoImplicit false

namespace Ground.RelativeFrontend
open L2Logic.RCA0
open L2Logic L2Logic.L2 LogicCommon.Hilbert
open PALogic.Spec.PA (Term)

def hilbert (wkl : Bool) : LogicCommon.Hilbert Form where
  derives := Derives wkl
  imp := Form.imp
  neg := Form.neg
  mp := Derives.mp
  k1 p q := .ax (.k1 p q) trivial trivial
  k2 p q r := .ax (.k2 p q r) trivial trivial
  k3 p q := .ax (.k3 p q) trivial trivial

abbrev D (wkl : Bool) := LogicCommon.Hilbert.Context.D (hilbert wkl)
abbrev under (wkl : Bool) := LogicCommon.Hilbert.Context.under (hilbert wkl)

def numQuant (wkl : Bool) : LogicCommon.Hilbert.Context.Quantifier Nat (hilbert wkl) where
  all := Form.all0
  fresh x p := x ∉ p.freeNumVars
  gen := Derives.gen0
  dist x p q := .ax (.all0Dist x p q) trivial trivial
  vacuous x p h := .ax (.all0Vacuous x p) h trivial

variable {wkl : Bool} {Γ Δ : List Form}
theorem hyp {p : Form} (h : p∈Γ) : D wkl Γ p :=
  LogicCommon.Hilbert.Context.hyp (hilbert wkl) h
theorem lift {p : Form} (h : Derives wkl p) : D wkl Γ p :=
  LogicCommon.Hilbert.Context.lift (hilbert wkl) Γ h
theorem mp {p q : Form} (d : D wkl Γ (.imp p q)) (h : D wkl Γ p) : D wkl Γ q :=
  LogicCommon.Hilbert.Context.mp (hilbert wkl) d h
theorem weaken {p : Form} (d : D wkl Γ p) (incl : ∀ q∈Γ,q∈Δ) : D wkl Δ p :=
  LogicCommon.Hilbert.Context.weaken (hilbert wkl) d incl
theorem introImp {p q : Form} (d : D wkl (Γ++[p]) q) : D wkl Γ (.imp p q) :=
  LogicCommon.Hilbert.Context.introImp (hilbert wkl) d

theorem gen0 {x : Nat} {p : Form} (d : D wkl Γ p) (fresh : ∀ f∈Γ,x∉f.freeNumVars) :
    D wkl Γ (.all0 x p) :=
  LogicCommon.Hilbert.Context.gen (hilbert wkl) (numQuant wkl) d fresh

theorem all0Elim {x : Nat} {p : Form} (d : D wkl Γ (.all0 x p)) (s : Term) (safe : SafeSubst0 x s p) :
    D wkl Γ (p.subst0 x s) :=
  mp (lift (.ax (.all0Elim x s p) safe trivial)) d

theorem all0Self {x : Nat} {p : Form} (d : D wkl Γ (.all0 x p)) : D wkl Γ p := by
  simpa only [ACA0.Context.substNumSelf] using all0Elim d (.var x) (ACA0.Context.safeNumSelf x p)

theorem ex0Intro {x : Nat} {p : Form} {s : Term} (safe : SafeSubst0 x s p)
    (d : D wkl Γ (p.subst0 x s)) : D wkl Γ (.ex0 x p) := by
  let H := under wkl Γ
  have a : D wkl Γ (.imp (.all0 x (.neg p)) (.neg (p.subst0 x s))) :=
    lift (.ax (.all0Elim x s (.neg p)) safe trivial)
  exact H.mp (H.contrapos a) (H.mp (H.dni _) d)


theorem ex0Self {p : Form} (x : Nat) (d : D wkl Γ p) : D wkl Γ (.ex0 x p) :=
  ex0Intro (ACA0.Context.safeNumSelf x p) (by rwa [ACA0.Context.substNumSelf])

theorem all1Self {X : Nat} {p : Form} (d : D wkl Γ (.all1 X p)) : D wkl Γ p := by
  have a := lift (wkl:=wkl) (Γ:=Γ) (.ax (.all1Elim X X p) (ACA0.Context.safeSetSelf X p) trivial)
  simpa only [ACA0.AxCertificate.conclusion,ACA0.Context.substSetSelf] using (mp a d)

theorem pair {p q : Form} (h : D wkl Γ p) (k : D wkl Γ q) : D wkl Γ (.and p q) :=
  (under wkl Γ).and_intro h k

theorem eqZero : D wkl Γ (.eq .zero .zero) := lift (.ax (.eqRefl _) trivial trivial)

theorem byContra {p : Form} (h : D wkl (Γ++[.neg p]) (.neg (.eq .zero .zero))) :
    D wkl Γ p := by
  let H := under wkl Γ
  exact H.mp (H.dne _) (H.mp (H.contrapos (introImp h)) (H.mp (H.dni _) eqZero))

end Ground.RelativeFrontend
