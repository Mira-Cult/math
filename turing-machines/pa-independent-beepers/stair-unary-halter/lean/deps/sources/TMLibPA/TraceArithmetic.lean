import TMLibPA.TraceOrder

namespace TMLibPA.TraceArithmetic
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.TraceWitness TMLibPA.TraceInduction TMLibPA.TraceOrder
set_option autoImplicit false

private theorem rel_transport (less : Bool) (fixed : Term) (left : Bool)
    (a b : Term) (aEqB : Derives (.eq a b)) :
    let f := fun x => (if less then Form.lt else Form.eq)
      (if left then x else fixed) (if left then fixed else x)
    Derives (.imp (f a) (f b)) := by
  let i := freshVar fixed.vars
  have hi : i ∉ fixed.vars := freshVar_not_mem _
  cases less <;> cases left
  · let p := Form.eq fixed (.var i)
    simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
      (Derives.mp (Derives.eqSubst i a b p trivial trivial) aEqB)
  · let p := Form.eq (.var i) fixed
    simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
      (Derives.mp (Derives.eqSubst i a b p trivial trivial) aEqB)
  · let p := Form.lt fixed (.var i)
    simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
      (Derives.mp (Derives.eqSubst i a b p trivial trivial) aEqB)
  · let p := Form.lt (.var i) fixed
    simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
      (Derives.mp (Derives.eqSubst i a b p trivial trivial) aEqB)

theorem el {a a' : Term} (b : Term) (h : Derives (.eq a a')) :
    Derives (.imp (.eq a b) (.eq a' b)) := rel_transport false b true a a' h
theorem er (a : Term) {b b' : Term} (h : Derives (.eq b b')) :
    Derives (.imp (.eq a b) (.eq a b')) := rel_transport false a false b b' h
theorem ll {a a' : Term} (b : Term) (h : Derives (.eq a a')) :
    Derives (.imp (.lt a b) (.lt a' b)) := rel_transport true b true a a' h
theorem lr (a : Term) {b b' : Term} (h : Derives (.eq b b')) :
    Derives (.imp (.lt a b) (.lt a b')) := rel_transport true a false b b' h

private theorem bySlot (i : Nat) (F : Term → Form)
    (subst : ∀ t, (F (.var i)).subst i t = F t)
    (safe : ∀ t, SafeSubst i t (F (.var i)))
    (base : Derives (F .zero))
    (step : Derives (.imp (F (.var i)) (F (.succ (.var i)))))
    (u : Term) : Derives (F u) := by
  let p := F (.var i)
  have h0 : Derives (p.subst i .zero) := by rwa [subst]
  have hs : Derives (.imp p (p.subst i (.succ (.var i)))) := by rwa [subst]
  have h := Derives.mp (Derives.mp (Derives.ind i p (safe .zero) (safe _)) h0)
    (Derives.gen i hs)
  have r := Derives.mp (Derives.allElim i u p (safe u)) h
  rwa [subst] at r

theorem add_cancel_eq (a b c : Term) :
    Derives (.imp (.eq (.add a c) (.add b c)) (.eq a b)) := by
  let x := freshVar (a.vars ++ b.vars)
  have fresh := freshVar_not_mem (a.vars ++ b.vars)
  have ha : x ∉ a.vars := fun h => fresh (List.mem_append_left _ h)
  have hb : x ∉ b.vars := fun h => fresh (List.mem_append_right _ h)
  let F := fun t => Form.imp (.eq (.add a t) (.add b t)) (.eq a b)
  refine bySlot x F ?_ ?_ ?_ ?_ c
  · intro t; simp [F,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha,
      term_subst_of_not_mem _ _ _ hb]
  · intro t; exact ⟨trivial,trivial⟩
  · exact imp_syl (el _ (Derives.pa3 a)) (er _ (Derives.pa3 b))
  · let v := Term.var x
    exact TraceInduction.preComp _ (imp_syl (el _ (Derives.pa4 a v))
      (imp_syl (er _ (Derives.pa4 b v)) (Derives.pa2 _ _)))

theorem add_cancel_lt (a b c : Term) :
    Derives (.iff (.lt (.add a c) (.add b c)) (.lt a b)) := by
  let x := freshVar (a.vars ++ b.vars)
  have fresh := freshVar_not_mem (a.vars ++ b.vars)
  have ha : x ∉ a.vars := fun h => fresh (List.mem_append_left _ h)
  have hb : x ∉ b.vars := fun h => fresh (List.mem_append_right _ h)
  let F := fun t => Form.iff (.lt (.add a t) (.add b t)) (.lt a b)
  refine bySlot x F ?_ ?_ ?_ ?_ c
  · intro t
    simp [F,Form.iff,Form.and,Form.subst,Term.subst,
      term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hb]
  · intro t; exact ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  · exact and_intro (imp_syl (ll _ (Derives.pa3 a)) (lr _ (Derives.pa3 b)))
      (imp_syl (ll _ (eq_symm (Derives.pa3 a))) (lr _ (eq_symm (Derives.pa3 b))))
  · let v := Term.var x
    have d := imp_syl (ll _ (Derives.pa4 a v))
      (imp_syl (lr _ (Derives.pa4 b v)) (iff_mp (succ_lt_succ _ _)))
    have e := imp_syl (iff_mpr (succ_lt_succ _ _))
      (imp_syl (ll _ (eq_symm (Derives.pa4 a v))) (lr _ (eq_symm (Derives.pa4 b v))))
    exact and_ctx (imp_syl (and_left _ _) (TraceInduction.preComp _ d))
      (imp_syl (and_right _ _) (TraceInduction.postComp _ e))

private theorem succ_eq_imp (a b : Term) : Derives (.imp (.eq a b) (.eq (.succ a) (.succ b))) := by
  let z := freshVar a.vars
  have hz : z ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq (.succ a) (.succ (.var z))
  have h := Derives.eqSubst z a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hz] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

private theorem add_assoc (a b c : Term) :
    Derives (.eq (.add (.add a b) c) (.add a (.add b c))) := by
  let x := freshVar (a.vars ++ b.vars)
  have fresh := freshVar_not_mem (a.vars ++ b.vars)
  have ha : x ∉ a.vars := fun h => fresh (List.mem_append_left _ h)
  have hb : x ∉ b.vars := fun h => fresh (List.mem_append_right _ h)
  let f := fun t => Form.eq (.add (.add a b) t) (.add a (.add b t))
  refine bySlot x f ?_ ?_ ?_ ?_ c
  · intro t
    simp [f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hb]
  · intro t; trivial
  · exact eq_trans (Derives.pa3 _) (eq_symm (congr_add_right a (Derives.pa3 b)))
  · let v := Term.var x
    have l := eq_symm (Derives.pa4 (.add a b) v)
    have r := eq_symm (eq_trans (congr_add_right a (Derives.pa4 b v))
      (Derives.pa4 a (.add b v)))
    exact imp_syl (succ_eq_imp _ _) (imp_syl (el _ l) (er _ r))

private theorem succ_add_left (a b : Term) : Derives (.eq (.add (.succ a) b) (.succ (.add a b))) := by
  let x := freshVar a.vars
  have ha : x ∉ a.vars := freshVar_not_mem a.vars
  let f := fun t => Form.eq (.add (.succ a) t) (.succ (.add a t))
  refine bySlot x f ?_ ?_ ?_ ?_ b
  · intro t; simp [f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha]
  · intro t; trivial
  · exact eq_trans (Derives.pa3 _) (eq_symm (congr_succ (Derives.pa3 a)))
  · let v := Term.var x
    exact imp_syl (succ_eq_imp _ _) (imp_syl (el _ (eq_symm (Derives.pa4 (.succ a) v)))
      (er _ (eq_symm (congr_succ (Derives.pa4 a v)))))

theorem add_comm (a b : Term) : Derives (.eq (.add a b) (.add b a)) := by
  let x := freshVar a.vars
  have ha : x ∉ a.vars := freshVar_not_mem a.vars
  let f := fun t => Form.eq (.add a t) (.add t a)
  refine bySlot x f ?_ ?_ ?_ ?_ b
  · intro t; simp [f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha]
  · intro t; trivial
  · exact eq_trans (Derives.pa3 _) (eq_symm (zero_add a))
  · let v := Term.var x
    exact imp_syl (succ_eq_imp _ _)
      (imp_syl (el _ (eq_symm (Derives.pa4 a v))) (er _ (eq_symm (succ_add_left v a))))

private theorem zero_mul (a : Term) : Derives (.eq (.mul .zero a) .zero) := by
  let i := 0
  let f := fun t => Form.eq (.mul .zero t) .zero
  refine bySlot i f ?_ ?_ (Derives.pa5 .zero) ?_ a
  · intro t; simp [f,i,Form.subst,Term.subst]
  · intro t; trivial
  · let v := Term.var i
    exact el .zero (eq_symm (eq_trans (Derives.pa6 .zero v) (Derives.pa3 _)))

private theorem swapTail (a b c : Term) : Derives (.eq (.add (.add a b) c) (.add (.add a c) b)) :=
  eq_trans (add_assoc a b c) (eq_trans (congr_add_right a (add_comm b c)) (eq_symm (add_assoc a c b)))

private theorem add_right_imp (a b c : Term) :
    Derives (.imp (.eq a b) (.eq (.add a c) (.add b c))) := by
  let x := freshVar (a.vars ++ c.vars)
  have hf : x ∉ a.vars ++ c.vars := freshVar_not_mem _
  have ha : x ∉ a.vars := fun h => hf (List.mem_append_left _ h)
  have hc : x ∉ c.vars := fun h => hf (List.mem_append_right _ h)
  let p := Form.eq (.add a c) (.add (.var x) c)
  have h := Derives.eqSubst x a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

private theorem succ_mul_left (a b : Term) :
    Derives (.eq (.mul (.succ a) b) (.add (.mul a b) b)) := by
  let x := freshVar a.vars
  have ha : x ∉ a.vars := freshVar_not_mem a.vars
  let f := fun t => Form.eq (.mul (.succ a) t) (.add (.mul a t) t)
  refine bySlot x f ?_ ?_ ?_ ?_ b
  · intro t; simp [f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha]
  · intro t; trivial
  · exact eq_trans (Derives.pa5 _) (eq_symm (eq_trans (Derives.pa3 _) (Derives.pa5 a)))
  · let v := Term.var x
    have agree : Derives (.eq (.add (.add (.mul a v) v) (.succ a))
        (.add (.mul a (.succ v)) (.succ v))) :=
      eq_trans (Derives.pa4 _ _) (eq_trans (congr_succ (swapTail _ _ _))
        (eq_trans (eq_symm (Derives.pa4 _ _)) (congr_add_left _ (eq_symm (Derives.pa6 a v)))))
    exact imp_syl (add_right_imp _ _ (.succ a))
      (imp_syl (el _ (eq_symm (Derives.pa6 (.succ a) v))) (er _ agree))

theorem quotient_left_succ (r m q : Term) :
    Derives (.eq (.add r (.mul (.succ q) m)) (.add (.add r (.mul q m)) m)) :=
  eq_trans (congr_add_right r (succ_mul_left q m)) (eq_symm (add_assoc r (.mul q m) m))

theorem quotient_left_zero (r m : Term) : Derives (.eq (.add r (.mul .zero m)) r) :=
  eq_trans (congr_add_right r (zero_mul m)) (Derives.pa3 r)

end TMLibPA.TraceArithmetic
