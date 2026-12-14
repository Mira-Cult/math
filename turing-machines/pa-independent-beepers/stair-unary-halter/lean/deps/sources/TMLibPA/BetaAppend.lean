import TMLibPA.BetaWrite

namespace TMLibPA.BetaAppend
open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.PATrace TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.LeastOrigin TMLibPA.Euclidean TMLibPA.BetaWrite
set_option autoImplicit false

theorem mul_add_second (m a b : Term) :
    Derives (.eq (.mul m (.add a b)) (.add (.mul m a) (.mul m b))) :=
  eq_trans (mul_comm_explicit _ _) (eq_trans (add_mul_first _ _ _)
    (congr_add (mul_comm_explicit _ _) (mul_comm_explicit _ _)))

theorem mul_assoc_explicit (a b c : Term) :
    Derives (.eq (.mul (.mul a b) c) (.mul a (.mul b c))) := by
  let i := freshVar (a.vars++b.vars)
  have hf : i ∉ a.vars++b.vars := freshVar_not_mem _
  have ha : i ∉ a.vars := fun h => hf (List.mem_append_left _ h)
  have hb : i ∉ b.vars := fun h => hf (List.mem_append_right _ h)
  let F (t : Term) := Form.eq (.mul (.mul a b) t) (.mul a (.mul b t))
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ c
  · intro t
    simp [F,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hb]
  · intro t; trivial
  · exact eq_trans (.pa5 _) (eq_symm (eq_trans (congr_mul_right _ (.pa5 _)) (.pa5 _)))
  · let t := Term.var i
    have L := eq_symm (.pa6 (.mul a b) t)
    have R : Derives (.eq (.add (.mul a (.mul b t)) (.mul a b))
         (.mul a (.mul b (.succ t)))) :=
      eq_trans (eq_symm (mul_add_second _ _ _)) (congr_mul_right a (eq_symm (.pa6 _ _)))
    exact imp_syl (add_cong_left_imp _ _ (.mul a b)) (imp_syl (eq_tr_left _ L) (eq_tr_right _ R))

theorem mul_cong_right_imp (a b c : Term) :
    Derives (.imp (.eq b c) (.eq (.mul a b) (.mul a c))) := by
  let j := freshVar (a.vars++b.vars)
  have hj : j ∉ a.vars++b.vars := freshVar_not_mem _
  have ha : j ∉ a.vars := fun h => hj (List.mem_append_left _ h)
  have hb : j ∉ b.vars := fun h => hj (List.mem_append_right _ h)
  let f := Form.eq (.mul a b) (.mul a (.var j))
  have H := Derives.eqSubst j b c f trivial trivial
  simp [f,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hb] at H
  exact imp_mp_ctx H (weaken _ (.eqRefl _))

theorem mul_cong_left_imp (a b c : Term) :
    Derives (.imp (.eq a b) (.eq (.mul a c) (.mul b c))) := by
  let j := freshVar (a.vars++c.vars)
  have hj : j ∉ a.vars++c.vars := freshVar_not_mem _
  have ha : j ∉ a.vars := fun h => hj (List.mem_append_left _ h)
  have hc : j ∉ c.vars := fun h => hj (List.mem_append_right _ h)
  let f := Form.eq (.mul a c) (.mul (.var j) c)
  have H := Derives.eqSubst j a b f trivial trivial
  simp [f,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hc] at H
  exact imp_mp_ctx H (weaken _ (.eqRefl _))

theorem eq_trans_imp (a b c : Term) :
    Derives (.imp (.eq a b) (.imp (.eq b c) (.eq a c))) :=
  imp_swap (eq_tr_right_assumption a b c)

theorem add_swap_middle (a b c d : Term) :
    Derives (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d))) :=
  eq_trans (eq_symm (add_assoc_explicit (.add a b) c d))
    (eq_trans (congr_add_left d (swap_add_ends a b c)) (add_assoc_explicit (.add a c) b d))

def shift (unit inv factor : Term) : Term := .mul factor (.mul unit inv)
def Inverse (unit inv high mod : Term) : Form := .eq (.mul unit inv) (.succ (.mul high mod))
def Offset (before after mod factor : Term) : Form := .eq (.add before factor) (.add after mod)

/-- A real single new remainder is authored, not guessed:
r₀+d = r+M and unit*inv = high*M+1 are the two independent
hypotheses. This does not claim such an inverse always exists. -/
theorem appendLocal (b mod oldQ oldR newR unit inv high d : Term) :
    Derives (.imp (.and (Inverse unit inv high mod) (Offset oldR newR mod d))
      (.imp (body b mod oldQ oldR)
        (.imp (.lt newR mod)
          (body (.add b (shift unit inv d)) mod (.succ (.add oldQ (.mul d high))) newR)))) := by
  let I := Inverse unit inv high mod
  let O := Offset oldR newR mod d
  let K := Form.and I O
  let old := body b mod oldQ oldR
  let T := Form.lt newR mod
  let C := Form.and (Form.and K old) T
  let D := shift unit inv d
  let b' := Term.add b D
  let h := Term.mul d high
  let x := Term.mul mod oldQ
  let y := Term.mul mod h
  let q0 := Term.add oldQ h
  have eI : Derives (.imp C I) := imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _)
  have eO : Derives (.imp C O) := imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _)
  have eB : Derives (.imp C (.eq b (.add x oldR))) :=
    imp_syl (imp_syl (and_left _ _) (and_right _ _)) (and_right _ _)
  have eD : Derives (.imp C (.eq D (.add y d))) := by
    have E1 : Derives (.eq (.mul d (.succ (.mul high mod))) (.add y d)) :=
      eq_trans (.pa6 _ _) (congr_add_left _ (eq_trans (eq_symm (mul_assoc_explicit _ _ _))
        (mul_comm_explicit _ _)))
    exact imp_syl (imp_syl eI (mul_cong_right_imp _ _ _)) (eq_tr_right _ E1)
  have e1 : Derives (.imp C (.eq b' (.add (.add x oldR) (.add y d)))) :=
    imp_mp_ctx (imp_syl (imp_syl eB (add_cong_left_imp _ _ _)) (eq_trans_imp _ _ _))
      (imp_syl eD (add_cong_right_imp _ _ _))
  have e2 : Derives (.imp C (.eq b' (.add (.mul mod q0) (.add oldR d)))) :=
    imp_syl e1 (eq_tr_right _ (eq_trans (add_swap_middle _ _ _ _)
      (congr_add_left _ (eq_symm (mul_add_second _ _ _)))))
  have e3 : Derives (.imp C (.eq b' (.add (.mul mod q0) (.add newR mod)))) :=
    imp_mp_ctx (imp_syl e2 (eq_trans_imp _ _ _)) (imp_syl eO (add_cong_right_imp _ _ _))
  have e4 : Derives (.imp C (.eq b' (.add (.mul mod (.succ q0)) newR))) :=
    imp_syl e3 (eq_tr_right _ (
      eq_trans (congr_add_right _ (add_comm_derived _ _))
      (eq_trans (eq_symm (add_assoc_explicit _ _ _))
        (congr_add_left _ (eq_symm (.pa6 _ _))))))
  exact discharge_and (discharge_and (and_context (and_right _ _) e4))

def Gap (iy : Nat) (a b : Term) : Form :=
  .ex iy (.eq (.add a (.var iy)) b)

theorem enter_gap (iy : Nat) (a b w : Term) (ha : iy ∉ a.vars) (hb : iy ∉ b.vars) :
    Derives (.imp (.eq (.add a w) b) (Gap iy a b)) := by
  let p := Form.eq (.add a (.var iy)) b
  have sub : p.subst iy w = .eq (.add a w) b := by
    simp [p,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hb]
  have H := ex_enter iy w p (show SafeSubst iy w p from trivial)
  rwa [sub] at H

theorem gap_of_eq (iy : Nat) (a b : Term) (ha : iy ∉ a.vars) (hb : iy ∉ b.vars) :
    Derives (.imp (.eq a b) (Gap iy a b)) :=
  imp_syl (eq_tr_left _ (eq_symm (.pa3 _))) (enter_gap iy a b .zero ha hb)

theorem gap_succ (iy : Nat) (a b : Term) (ha : iy ∉ a.vars) (hb : iy ∉ b.vars) :
    Derives (.imp (Gap iy a b) (Gap iy a (.succ b))) := by
  have f : iy ∉ (Gap iy a (.succ b)).freeVars := by simp [Gap,Form.ex,Form.freeVars]
  exact from_exists iy f (imp_syl (imp_syl (succ_eq_imp _ _)
    (eq_tr_left _ (eq_symm (.pa4 a (.var iy)))))
    (enter_gap iy a (.succ b) (.succ (.var iy)) ha hb))

theorem add_difference (iy : Nat) (a b : Term) (ha : iy ∉ a.vars) (hb : iy ∉ b.vars) :
    Derives (.imp (lex a b) (Gap iy a b)) := by
  let x := freshVar (iy::a.vars)
  let v := Term.var x
  have fresh : x ∉ iy::a.vars := freshVar_not_mem _
  have ⟨hxy,hxa⟩ : x≠iy ∧ x∉a.vars := by simpa [not_or] using fresh
  let F (t : Term) := Form.imp (lex a t) (Gap iy a t)
  have sub (t : Term) : (F v).subst x t = F t := by
    simp [F,v,Gap,lex,Form.ex,Form.subst,Term.subst,Ne.symm hxy,term_subst_fixed _ _ _ hxa]
  have hZero : Derives (F .zero) := by
    have G : Derives (.imp (.eq a .zero) (Gap iy a .zero)) := gap_of_eq _ _ _ ha (by simp [Term.vars])
    exact imp_syl (iff_mp (.ltSucc a .zero))
      (or_elim (.mp (ex_falso _ _) (.ltZero _)) G)
  have hSucc : Derives (.imp (F v) (F (.succ v))) := by
    have hyv : iy ∉ v.vars := by simp [v,Term.vars,Ne.symm hxy]
    have H1 : Derives (.imp (F v) (.imp (lex a v) (Gap iy a (.succ v)))) :=
      postComp _ (gap_succ _ _ _ ha hyv)
    have H2 := gap_of_eq iy a (.succ v) ha hyv
    let P := Form.or (lex a v) (.eq a (.succ v))
    let C := Form.and (F v) P
    have G : Derives (.imp C (Gap iy a (.succ v))) :=
      or_ctx (and_right _ _) (imp_syl (and_left _ _) H1) (weaken _ H2)
    exact imp_syl (discharge_and G) (preComp _ (iff_mp (.ltSucc _ _)))
  have h0 : Derives ((F v).subst x .zero) := by rw [sub]; exact hZero
  have hs : Derives (.imp (F v) ((F v).subst x (.succ v))) := by rw [sub]; exact hSucc
  have full := Derives.mp (Derives.mp (Derives.ind x (F v) (safeSubst_of_vars_nil x rfl _)
    (safe_successor_self x (F v))) h0) (.gen x hs)
  have safe : SafeSubst x b (F v) := ⟨trivial,Or.inr ⟨hb,trivial⟩⟩
  have H := Derives.mp (.allElim x b _ safe) full
  rwa [sub] at H

theorem offset_exists (iy : Nat) (oldR newR M : Term)
    (ho : iy ∉ oldR.vars) (hn : iy ∉ newR.vars) (hm : iy ∉ M.vars) :
    Derives (.imp (.lt oldR M) (.ex iy (Offset oldR newR M (.var iy)))) := by
  have h1 : Derives (.imp (.lt oldR M) (lex oldR M)) := lt_extend _ _
  have h2 : Derives (.imp (lex oldR M) (lex oldR (.add newR M))) :=
    .mp (imp_swap (leTrans _ _ _)) (right_le_add _ _)
  exact imp_syl (imp_syl h1 h2) (add_difference iy _ _ ho (by simp [Term.vars,hn,hm]))

theorem factor_shift (ic : Nat) (u inv d m : Term)
    (iu : ic ∉ u.vars) (ii : ic ∉ inv.vars) (id : ic ∉ d.vars) (im : ic ∉ m.vars) :
    Derives (.imp (Divides ic m u) (Divides ic m (shift u inv d))) := by
  let k := Term.var ic
  let w := Term.mul (.mul d k) inv
  let p := Form.eq (shift u inv d) (.mul k m)
  have enter := ex_enter ic w p (show SafeSubst ic w p from trivial)
  have sub : p.subst ic w = .eq (shift u inv d) (.mul w m) := by
    simp [p,shift,k,Form.subst,Term.subst,term_subst_fixed _ _ _ iu,
      term_subst_fixed _ _ _ ii,term_subst_fixed _ _ _ id,term_subst_fixed _ _ _ im]
  rw [sub] at enter
  have norm : Derives (.eq (.mul d (.mul (.mul k m) inv)) (.mul w m)) :=
    eq_trans (eq_trans (congr_mul_right _ (mul_assoc_explicit _ _ _))
      (congr_mul_right _ (congr_mul_right _ (mul_comm_explicit _ _))))
      (eq_trans (congr_mul_right _ (eq_symm (mul_assoc_explicit _ _ _)))
        (eq_trans (eq_symm (mul_assoc_explicit d (.mul k inv) m))
          (congr_mul_left m (eq_symm (mul_assoc_explicit d k inv)))))
  have transform := imp_syl (imp_syl (mul_cong_left_imp u (.mul k m) inv)
    (mul_cong_right_imp d _ _)) (eq_tr_right _ norm)
  exact from_exists ic (by simp [Divides,Form.ex,Form.freeVars]) (imp_syl transform enter)

/-- Shared row positions fixed by the original beta protocol: index 11,
numerator 2, coefficient 3, first new index 4. The author owns U at 14,
inverse ticket at 16/17, target payload at 18, and fresh offset at 19. -/
def nextMod : Term := .succ (.mul (.succ (.var 4)) (.var 3))
def delta : Term := shift (.var 14) (.var 16) (.var 19)
def census : Form := .bAll 11 (.var 4) (Divides 15 indexMod (.var 14))
def inverse : Form := Inverse (.var 14) (.var 16) (.var 17) nextMod
def targetRange : Form := .lt (.var 18) nextMod
def afterRows : Form := .bAll 11 (.var 4) (.all 9
    (.imp (boundedSlot 21 (.var 2) indexMod (.var 9))
      (boundedSlot 21 (.add (.var 2) delta) indexMod (.var 9))))
def afterTarget : Form :=
  boundedSlot 21 (.add (.var 2) delta) nextMod (.var 18)

theorem assert_afterRows : Derives (.imp census afterRows) := by
  let L := Form.lt (.var 11) (.var 4)
  let A := Divides 15 indexMod (.var 14)
  let D := Divides 15 indexMod delta
  let P := Form.imp (boundedSlot 21 (.var 2) indexMod (.var 9))
    (boundedSlot 21 (.add (.var 2) delta) indexMod (.var 9))
  have atI : Derives (.imp census (.imp L A)) := by
    have H := Derives.allElim 11 (.var 11) (Form.imp L A) (safeSubst_var_self _ _)
    simpa [census,L,A,Form.bAll,form_subst_var_self] using H
  have changeD : Derives (.imp A D) :=
    factor_shift 15 (.var 14) (.var 16) (.var 19) indexMod
      (by decide) (by decide) (by decide) (by decide)
  have shiftP : Derives (.imp D P) :=
    preserve_slot_if_divides 21 15 (.var 2) (.mul (.succ (.var 11)) (.var 3)) (.var 9) delta
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have G : Derives (.imp (Form.and census L) P) :=
    imp_syl (imp_mp_ctx (imp_syl (and_left _ _) atI) (and_right _ _)) (imp_syl changeD shiftP)
  have Q := to_context_all 9 (show 9 ∉ (Form.and census L).freeVars from by decide) G
  exact to_context_all 11 (by decide) (discharge_and Q)

def checkpoint : Form := .and (.and census inverse) targetRange
def emitted : Form := .ex 19 (Form.and afterRows afterTarget)
def oldPos : Form := body (.var 2) nextMod (.var 23) (.var 22)
def offsetReq : Form := Offset (.var 22) (.var 18) nextMod (.var 19)

theorem afterTarget_from_exact_offset :
    Derives (.imp (.and (.and checkpoint oldPos) offsetReq) afterTarget) := by
  let C := Form.and (Form.and checkpoint oldPos) offsetReq
  have T : Derives (.imp C checkpoint) := imp_syl (and_left _ _) (and_left _ _)
  have I : Derives (.imp C inverse) := imp_syl T (imp_syl (and_left _ _) (and_right _ _))
  have R : Derives (.imp C targetRange) := imp_syl T (and_right _ _)
  have O : Derives (.imp C offsetReq) := and_right _ _
  have P : Derives (.imp C oldPos) := imp_syl (and_left _ _) (and_right _ _)
  have step := appendLocal (.var 2) nextMod (.var 23) (.var 22) (.var 18)
    (.var 14) (.var 16) (.var 17) (.var 19)
  have G := imp_mp_ctx (imp_mp_ctx (imp_syl (and_context I O) step) P) R
  have B := beta_from_body 21 (.add (.var 2) delta) (.mul (.succ (.var 4)) (.var 3))
    (.succ (.add (.var 23) (.mul (.var 19) (.var 17)))) (.var 18)
    (by decide) (by decide) (by decide)
  exact imp_syl G B

/-- Appends one genuine later residue without moving the old coefficient,
proof in original object PA. The sole permission is a real common
multiple and its actual inverse at the new modulus, not an unproved
claim that such a pair can be found for arbitrary old rails. -/
theorem authorized_append : Derives (.imp checkpoint emitted) := by
  let C := Form.and (Form.and checkpoint oldPos) offsetReq
  let A := Form.and checkpoint oldPos
  have cc : Derives (.imp C census) := imp_syl (and_left _ _)
    (imp_syl (and_left _ _) (imp_syl (and_left _ _) (and_left _ _)))
  have post : Derives (.imp C (Form.and afterRows afterTarget)) :=
    and_context (imp_syl cc assert_afterRows) afterTarget_from_exact_offset
  have introD := ex_enter 19 (.var 19) (Form.and afterRows afterTarget) (safeSubst_var_self _ _)
  rw [form_subst_var_self] at introD
  have inside := imp_syl post introD
  have inner2 := from_exists 19
    (show 19 ∉ (Form.imp A emitted).freeVars from by decide)
    (imp_swap (discharge_and inside))
  have oldR : Derives (.imp A (.lt (.var 22) nextMod)) := imp_syl (and_right _ _) (and_left _ _)
  have hasD := imp_syl oldR (offset_exists 19 (.var 22) (.var 18) nextMod
    (by decide) (by decide) (by decide))
  have hasEm := imp_mp_ctx (imp_syl hasD inner2) (imp_id A)
  have fromR := from_exists 22 (show 22 ∉ (Form.imp checkpoint emitted).freeVars from by decide)
    (imp_swap (discharge_and hasEm))
  have fromQ := from_exists 23 (show 23 ∉ (Form.imp checkpoint emitted).freeVars from by decide) fromR
  have hasQR := euclidean_exists 23 22 (.var 2) nextMod
    (by decide) (by decide) (by decide) (by decide) (by decide) (zero_lt_succ _)
  exact .mp fromQ hasQR

theorem numeric_slot (iq B M R Q : Nat)
    (hr : R<M) (hq : Q≤B) (he : B=Q*M+R) :
    Derives (boundedSlot iq (.num B) (.num M) (.num R)) := by
  let P := Form.eq (.num B) (.add (.mul (.var iq) (.num M)) (.num R))
  refine BeeperPA.PAControls.and_intro (BeeperPA.PAControls.num_lt hr) (derives_bEx_witness (x:=iq) (p:=P)
    (w:=.num Q) (bnd:=.succ (.num B)) (vars_num Q) ?_ (BeeperPA.PAControls.num_lt (show Q < B+1 from by omega)) ?_)
  · simp [Term.vars,vars_num]
  · have H : P.subst iq (.num Q) = .eq (.num B) (.add (.mul (.num Q) (.num M)) (.num R)) := by
      simp [P,Form.subst,Term.subst,term_subst_of_not_mem,vars_num]
    rw [H]
    refine derives_closed_eq (vars_num B) (by simp [Term.vars,vars_num]) ?_
    simpa [Term.eval,BeeperPA.PATrace.eval_num] using he

/-- Three exact role checks at n=2,c=2. Original 11 has residues 2,1
mod 3,5. A licensed unit 15/inverse 1 and actual offset 9 give numerator
146, retaining those old values and adding the desired residue 6 mod 7. -/
theorem actual_append_controls :
    Derives (boundedSlot 21 (.num 11) (.num 3) (.num 2)) ∧
    Derives (boundedSlot 21 (.num 11) (.num 5) (.num 1)) ∧
    Derives (boundedSlot 21 (.num 146) (.num 3) (.num 2)) ∧
    Derives (boundedSlot 21 (.num 146) (.num 5) (.num 1)) ∧
    Derives (boundedSlot 21 (.num 146) (.num 7) (.num 6)) :=
  ⟨numeric_slot 21 11 3 2 3 (by decide) (by decide) (by decide),
   numeric_slot 21 11 5 1 2 (by decide) (by decide) (by decide),
   numeric_slot 21 146 3 2 48 (by decide) (by decide) (by decide),
   numeric_slot 21 146 5 1 29 (by decide) (by decide) (by decide),
   numeric_slot 21 146 7 6 20 (by decide) (by decide) (by decide)⟩

/-- A valid old common multiple alone is insufficient: 30 instead of 15
retains the two earlier payloads, but the proposed inverse 1 is wrong
and the new slot actually has residue 1, not 6. -/
example : 281%3=2 ∧ 281%5=1 ∧ 281%7=1 ∧ 281%7≠6 := by decide

#print axioms actual_append_controls
#print axioms authorized_append
#print axioms offset_exists
#print axioms appendLocal
end TMLibPA.BetaAppend
