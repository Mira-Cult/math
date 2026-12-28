import LogicCommon.Hilbert
import L2Logic.Spec
set_option autoImplicit false
namespace LogicCommon.Tests.L2
open L2Logic.L2 L2Logic.Pi11CABI
/- Regression: actual L2 syntax and constructors, including the actual
   classical K3 axiom, not embedding PA to obtain these results. -/
def hilbert : LogicCommon.Hilbert Form where
  derives := Derives
  imp := Form.imp
  neg := Form.neg
  mp := @Derives.mp
  k1 := Derives.k1
  k2 := Derives.k2
  k3 := Derives.k3

theorem imp_id (p : Form) : Derives (.imp p p) :=
  hilbert.imp_id p

theorem imp_syl {p q r : Form} (hpq : Derives (.imp p q)) (hqr : Derives (.imp q r)) :
    Derives (.imp p r) :=
  hilbert.imp_syl hpq hqr

theorem imp_mp_ctx {g p q : Form} (hpq : Derives (.imp g (.imp p q))) (hp : Derives (.imp g p)) :
    Derives (.imp g q) :=
  hilbert.imp_mp_ctx hpq hp

theorem imp_swap {p q r : Form} (h : Derives (.imp p (.imp q r))) :
    Derives (.imp q (.imp p r)) :=
  hilbert.imp_swap h

theorem ex_falso (p q : Form) : Derives (.imp (.neg p) (.imp p q)) :=
  hilbert.ex_falso p q

theorem dne (p : Form) : Derives (.imp (.neg (.neg p)) p) :=
  hilbert.dne p

theorem dni (p : Form) : Derives (.imp p (.neg (.neg p))) :=
  hilbert.dni p

theorem contrapos {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (.neg q) (.neg p)) :=
  hilbert.contrapos h

theorem clavius (r : Form) : Derives (.imp (.imp (.neg r) r) r) :=
  hilbert.clavius r

theorem and_intro {p q : Form} (hp : Derives p) (hq : Derives q) :
    Derives (.and p q) :=
  hilbert.and_intro hp hq

theorem and_left (p q : Form) : Derives (.imp (.and p q) p) :=
  hilbert.and_left p q

theorem and_right (p q : Form) : Derives (.imp (.and p q) q) :=
  hilbert.and_right p q

theorem iff_mp {p q : Form} (h : Derives (.iff p q)) : Derives (.imp p q) :=
  hilbert.iff_mp h

theorem iff_mpr {p q : Form} (h : Derives (.iff p q)) : Derives (.imp q p) :=
  hilbert.iff_mpr h

theorem or_inl_imp (p q : Form) : Derives (.imp p (.or p q)) :=
  hilbert.or_inl_imp p q

theorem or_inr_imp (p q : Form) : Derives (.imp q (.or p q)) :=
  hilbert.or_inr_imp p q

theorem or_inl {p q : Form} (hp : Derives p) : Derives (.or p q) :=
  hilbert.or_inl hp

theorem or_inr {p q : Form} (hq : Derives q) : Derives (.or p q) :=
  hilbert.or_inr hq

theorem or_elim {p q r : Form} (hp : Derives (.imp p r)) (hq : Derives (.imp q r)) :
    Derives (.imp (.or p q) r) :=
  hilbert.or_elim hp hq

#print axioms imp_id
#print axioms or_elim
end LogicCommon.Tests.L2
