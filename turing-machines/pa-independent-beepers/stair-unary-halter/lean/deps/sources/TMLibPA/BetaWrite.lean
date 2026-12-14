import TMLibPA.Euclidean

namespace TMLibPA.BetaWrite
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.Euclidean
set_option autoImplicit false

theorem add_mul_first (a b m : Term) :
    Derives (.eq (.mul (.add a b) m) (.add (.mul a m) (.mul b m))) := by
  let x := freshVar (a.vars++m.vars)
  have hx : x ∉ a.vars++m.vars := freshVar_not_mem _
  have ha : x ∉ a.vars := fun h => hx (List.mem_append_left _ h)
  have hm : x ∉ m.vars := fun h => hx (List.mem_append_right _ h)
  let f (t : Term) := Form.eq (.mul (.add a t) m) (.add (.mul a m) (.mul t m))
  refine by_substitution_induction x f ?_ ?_ ?_ ?_ b
  · intro t
    simp [f,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hm]
  · intro t; trivial
  · exact eq_trans (congr_mul_left _ (.pa3 _))
      (eq_symm (eq_trans (congr_add_right _ (zero_mul _)) (.pa3 _)))
  · let v := Term.var x
    have L : Derives (.eq (.mul (.add a (.succ v)) m) (.add (.mul (.add a v) m) m)) :=
      eq_trans (congr_mul_left _ (.pa4 _ _)) (succ_mul_left _ _)
    have R : Derives (.eq (.add (.mul a m) (.mul (.succ v) m))
        (.add (.add (.mul a m) (.mul v m)) m)) :=
      eq_trans (congr_add_right _ (succ_mul_left _ _)) (eq_symm (add_assoc_explicit _ _ _))
    exact imp_syl (add_cong_left_imp _ _ m)
      (imp_syl (eq_tr_left _ (eq_symm L)) (eq_tr_right _ (eq_symm R)))

/-- Explicit arithmetic correction to a held raw numerator, by an actual
multiple of its own modulus. Returns the same residue and a newly
authenticated (also bounded) quotient. -/
theorem preserve_slot_shift (iq : Nat) (b m r inc : Term)
    (b0 : iq ∉ b.vars) (m0 : iq ∉ m.vars) (r0 : iq ∉ r.vars) (s0 : iq ∉ inc.vars) :
    Derives (.imp (boundedSlot iq b (.succ m) r)
      (boundedSlot iq (.add b (.mul inc (.succ m))) (.succ m) r)) := by
  let M := Term.succ m
  let Q := Term.var iq
  let B := Term.add b (.mul inc M)
  let W := boundedSlot iq B M r
  let old := Form.and (.lt Q (.succ b)) (.eq b (.add (.mul Q M) r))
  let C := Form.and (.lt r M) old
  have nB : iq ∉ B.vars := by simp [B,M,Term.vars,b0,s0,m0]
  have code : Derives (.imp C (.eq b (.add (.mul Q M) r))) :=
    imp_syl (and_right _ _) (and_right _ _)
  have code' : Derives (.imp C (.eq B (.add (.add (.mul Q M) r) (.mul inc M)))) :=
    imp_syl code (add_cong_left_imp _ _ _)
  have normalize : Derives (.eq (.add (.add (.mul Q M) r) (.mul inc M))
      (.add (.mul M (.add Q inc)) r)) :=
    eq_trans (swap_add_ends _ _ _)
      (congr_add_left _ (eq_trans (eq_symm (add_mul_first _ _ _)) (mul_comm_explicit _ _)))
  have row : Derives (.imp C (body B M (.add Q inc) r)) :=
    and_context (and_left _ _) (imp_syl code' (eq_tr_right _ normalize))
  have cap := imp_syl row (beta_from_body iq B m (.add Q inc) r nB m0 r0)
  have hC : Derives (.imp old (.imp (.lt r M) W)) := imp_swap (discharge_and cap)
  have w0 : iq ∉ W.freeVars := by simp [W,boundedSlot,Form.and,Form.freeVars,M,Term.vars,r0,m0,
    Form.bEx,Form.ex]
  have w1 : iq ∉ (Form.imp (.lt r M) W).freeVars := by
    simp [Form.freeVars,Term.vars,M,r0,m0,w0]
  exact imp_mp_ctx (imp_syl (and_right _ _) (from_exists iq w1 hC)) (and_left _ _)

theorem slot_eq_numerator (iq : Nat) (m r a b : Term)
    (qa : iq ∉ a.vars) (qb : iq ∉ b.vars) :
    Derives (.imp (.eq a b) (.imp (boundedSlot iq a m r) (boundedSlot iq b m r))) := by
  let j := freshVar (iq::m.vars++r.vars)
  have hh : j ∉ iq::m.vars++r.vars := freshVar_not_mem _
  have ⟨nj,nm,nr⟩ : j≠iq ∧ j∉m.vars ∧ j∉r.vars := by
    simpa [List.mem_append,not_or] using hh
  let f := boundedSlot iq (.var j) m r
  have sa : SafeSubst j a f := ⟨trivial,Or.inr ⟨qa,trivial,trivial⟩⟩
  have sb : SafeSubst j b f := ⟨trivial,Or.inr ⟨qb,trivial,trivial⟩⟩
  have hs (t : Term) : f.subst j t = boundedSlot iq t m r := by
    simp [f,boundedSlot,Form.bEx,Form.ex,Form.and,Form.subst,Term.subst,Ne.symm nj,
      term_subst_fixed _ _ _ nm,term_subst_fixed _ _ _ nr]
  have h := Derives.eqSubst j a b f sa sb
  rwa [hs,hs] at h

theorem preserve_slot_if_multiple (iq : Nat) (b m r delta k : Term)
    (b0 : iq ∉ b.vars) (m0 : iq ∉ m.vars) (r0 : iq ∉ r.vars)
    (d0 : iq ∉ delta.vars) (k0 : iq ∉ k.vars) :
    Derives (.imp (.eq delta (.mul k (.succ m)))
      (.imp (boundedSlot iq b (.succ m) r)
        (boundedSlot iq (.add b delta) (.succ m) r))) := by
  let M := Term.succ m
  have eq : Derives (.imp (.eq delta (.mul k M)) (.eq (.add b (.mul k M)) (.add b delta))) :=
    imp_syl (eq_symm_imp _ _) (add_cong_right_imp _ _ _)
  have qr : iq ∉ (Term.add b (.mul k M)).vars := by simp [M,Term.vars,b0,k0,m0]
  have qd : iq ∉ (Term.add b delta).vars := by simp [Term.vars,b0,d0]
  exact imp_syl (imp_syl eq (slot_eq_numerator _ _ _ _ _ qr qd))
    (preComp _ (preserve_slot_shift _ _ _ _ _ b0 m0 r0 k0))

def Divides (q : Nat) (m d : Term) : Form := .ex q (.eq d (.mul (.var q) m))

theorem preserve_slot_if_divides (iq ic : Nat) (b m r delta : Term)
    (b0 : iq ∉ b.vars) (m0 : iq ∉ m.vars) (r0 : iq ∉ r.vars)
    (d0 : iq ∉ delta.vars) (different : iq ≠ ic)
    (freshB : ic ∉ b.vars) (freshM : ic ∉ m.vars)
    (freshR : ic ∉ r.vars) (freshD : ic ∉ delta.vars) :
    Derives (.imp (Divides ic (.succ m) delta)
      (.imp (boundedSlot iq b (.succ m) r)
         (boundedSlot iq (.add b delta) (.succ m) r))) := by
  have H := preserve_slot_if_multiple iq b m r delta (.var ic) b0 m0 r0 d0
    (by simp [Term.vars,different])
  apply from_exists ic _ H
  simp [boundedSlot,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,
    freshB,freshM,freshR,freshD,Ne.symm different]

/-- Same authentic caller index and coefficient. Only an explicitly
divisible numerator update may transport the old mark. -/
theorem authored_beta_shared_shift :
    Derives (.imp (Divides 15 (.succ (.mul (.succ (.var 11)) (.var 3))) (.var 13))
      (.imp (boundedSlot 21 (.var 2) (.succ (.mul (.succ (.var 11)) (.var 3))) (.var 9))
         (boundedSlot 21 (.add (.var 2) (.var 13))
          (.succ (.mul (.succ (.var 11)) (.var 3))) (.var 9)))) :=
  preserve_slot_if_divides 21 15 (.var 2) (.mul (.succ (.var 11)) (.var 3)) (.var 9) (.var 13)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

def indexMod : Term := .succ (.mul (.succ (.var 11)) (.var 3))
def literalPrefix : Form :=
  .bAll 11 (.succ (.var 4)) (Divides 15 indexMod (.var 13))
def prefixRead : Form :=
  .bAll 11 (.succ (.var 4)) (.all 9
    (.imp (boundedSlot 21 (.var 2) indexMod (.var 9))
      (boundedSlot 21 (.add (.var 2) (.var 13)) indexMod (.var 9))))

/-- Whole authenticated prefix transfer in the original object theory.
The same coefficient and slot index are literal, and the payload is
universally quantified, not preloaded from any trace. The premise does
not assert that a useful common multiple has already been found. -/
theorem held_prefix_shift : Derives (.imp literalPrefix prefixRead) := by
  let L := Form.lt (.var 11) (.succ (.var 4))
  let D := Divides 15 indexMod (.var 13)
  let P := Form.imp (boundedSlot 21 (.var 2) indexMod (.var 9))
    (boundedSlot 21 (.add (.var 2) (.var 13)) indexMod (.var 9))
  have atI : Derives (.imp literalPrefix (.imp L D)) := by
    have H := Derives.allElim 11 (.var 11) (Form.imp L D) (safeSubst_var_self _ _)
    simpa [literalPrefix,L,D,Form.bAll,form_subst_var_self] using H
  have open9 : Derives (.imp (Form.and literalPrefix L) P) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) atI)
      (postComp _ authored_beta_shared_shift)) (and_right _ _)
  have all9 := to_context_all 9 (show 9 ∉ (Form.and literalPrefix L).freeVars from by decide) open9
  exact to_context_all 11 (by decide) (discharge_and all9)

#print axioms held_prefix_shift
#print axioms authored_beta_shared_shift
#print axioms preserve_slot_shift
end TMLibPA.BetaWrite
