import StockSponsorPRAOriginalIndAssemblePrefix

/-! Original NumberFrom compiler stencil. The test name is issued by
the old negative child roof; the old antecedent test reuses exactly this
new name, not a tester from an adjacent covariance activation. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static.IndNumberFrom
open StockSponsor.Static
open RichGentzen (Br E Line)
variable {X : Type} {u : X → Nat} {C : X → Br} {a b : X → E} {d : X → Line}

def tester (c : Rep u C) := (Rep.K 1).E_p c.RichGentzen_bound

def methods (q : Rep u a) := q.E_invariant.E_conj q.E_induct

def collar (c : Rep u C) (b₁ : Rep u b) :=
  let q := tester c
  let G := methods q
  let m := q.E_ap b₁
  q.E_invariant.Signed_pos.cons (q.E_induct.Signed_pos.cons
    (G.StockPALeavesSymbolicThree_rightF m ((G.E_arr m).Signed_neg.cons c)))

def offered (c : Rep u C) (a₁ : Rep u a) (b₁ : Rep u b) :=
  let q := tester c
  ((methods q).E_arr (q.E_ap a₁)).Signed_pos.cons (collar c b₁)

def identityFloor (c : Rep u C) (a₁ : Rep u a) (b₁ : Rep u b) :=
  (methods (tester c)).StockPALeavesSymbolicThree_leftT ((tester c).E_ap a₁) (offered c a₁ b₁)

def moveFloor (c : Rep u C) (a₁ : Rep u a) (b₁ : Rep u b) :=
  (methods (tester c)).StockPALeavesSymbolicSix_rightT ((tester c).E_ap a₁) (offered c a₁ b₁)

def oldIdentity (c : Rep u C) (a₁ : Rep u a) (b₁ : Rep u b) :=
  (methods (tester c)).StockCanonicalSpec_identity (identityFloor c a₁ b₁)

def oldMove (c : Rep u C) (a₁ : Rep u a) (b₁ : Rep u b) (line : Rep u d) :=
  (tester c).StockPALeavesSymbolicThree_moveClose a₁ b₁ line

theorem originalNumberFromWord (c : Rep u C) (a₁ : Rep u a) (b₁ : Rep u b) (line : Rep u d) :
    (c.StockPALeavesSymbolicThree_numberFrom a₁ b₁ line).out.pr =
      let q := tester c
      let k := Rep.K 1
      let G := methods q
      let call := G.StockPALeavesSymbolicThree_impT (q.E_ap a₁) (oldIdentity c a₁ b₁) (oldMove c a₁ b₁ line)
      let past := k.Tree_allT a₁.StockPALeavesSymbolicThree_testBody q call
      let exposed := q.E_invariant.Tree_andT q.E_induct past
      let core := G.StockPALeavesSymbolicThree_impF (q.E_ap b₁) exposed
      (k.Tree_fresh b₁.StockPALeavesSymbolicThree_testBody c.RichGentzen_bound core).out.pr := rfl

#print axioms originalNumberFromWord
end StockSponsor.Static.IndNumberFrom
