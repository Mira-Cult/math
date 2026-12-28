import L2Logic
#print axioms L2Logic.pa_embeds_in_pi11_cabi
#print axioms L2Logic.Pi11Controls.holds_subst0
#print axioms L2Logic.Pi11Controls.holds_subst1
#print axioms L2Logic.pi11_cabi_sound
#print axioms L2Logic.pi11_cabi_consistent
#print axioms L2Logic.pi11_cabi_derives_finite_marked_beep
#print axioms L2Logic.pi11_cabi_not_derives_neg_infiniteMarkedBeeping
example (p : L2Logic.L2.Form) :
    L2Logic.Pi11CABI.Derives (.imp p p) :=
  L2Logic.Pi11CABI.hilbert.imp_id p
