import TMLibPA.TraceRadixArithmetic
import TMLibPA.TraceInductionSquare

/-! Exact quotient custody as well as remainder custody in PA. -/
namespace TMLibPA.TraceQuotient
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.TraceWitness TMLibPA.TraceOrder TMLibPA.TraceInduction TMLibPA.TraceFinite
open TMLibPA.TraceArithmetic TMLibPA.TraceRadixArithmetic TMLibPA.TraceRemainder
set_option autoImplicit false

private theorem succ_eq (a b : Term) : Derives (.imp (.eq a b) (.eq (.succ a) (.succ b))) := by
  let z := freshVar a.vars
  have hz : z ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq (.succ a) (.succ (.var z))
  have h := Derives.eqSubst z a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hz] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

private theorem add_nonzero (a b : Term) :
    Derives (.imp (.lt .zero b) (.neg (.eq (.add a b) .zero))) := by
  let j := freshVar a.vars
  have fresh : j ∉ a.vars := freshVar_not_mem _
  let f := fun b => Form.imp (.lt .zero b) (.neg (.eq (.add a b) .zero))
  let p := f (.var j)
  have sub (t : Term) : p.subst j t = f t := by
    simp [p,f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ fresh]
  have safe (t : Term) : SafeSubst j t p := ⟨trivial,trivial⟩
  have base : Derives (p.subst j .zero) := by
    rw [sub]
    exact Derives.mp (ex_falso _ _) (Derives.ltZero _)
  have step : Derives (.imp p (p.subst j (.succ (.var j)))) := by
    rw [sub]
    have no := Derives.mp (contrapos (el _ (Derives.pa4 a (.var j))))
      (Derives.pa1 (.add a (.var j)))
    exact weaken _ (weaken _ no)
  have all := Derives.mp (Derives.mp (Derives.ind j p (safe _) (safe _)) base) (Derives.gen j step)
  have s := Derives.mp (Derives.allElim j b p (safe _)) all
  rwa [sub] at s

theorem mul_right_cancels (m x y : Term) (positive : Derives (.lt .zero m)) :
    Derives (.imp (.eq (.mul m x) (.mul m y)) (.eq x y)) := by
  let used := m.vars ++ x.vars ++ y.vars
  let i := freshVar used
  let j := freshVar (i::used)
  have iFresh : i ∉ used := freshVar_not_mem _
  have jFresh : j ∉ i::used := freshVar_not_mem _
  have ji : j ≠ i := fun h => jFresh (by simp [h])
  have im : i ∉ m.vars := fun h => iFresh (by simp [used,h])
  have jm : j ∉ m.vars := fun h => jFresh (by simp [used,h])
  have jx : j ∉ x.vars := fun h => jFresh (by simp [used,h])
  let f := fun q u => Form.imp (.eq (.mul m q) (.mul m u)) (.eq q u)
  have pass (a : Term) : Derives (.imp (.eq (.mul m (.succ a)) (.mul m .zero)) Form.bot) := by
    have via := imp_syl (el _ (Derives.pa6 m a)) (er _ (Derives.pa5 m))
    have nn := Derives.mp (add_nonzero (.mul m a) m) positive
    exact imp_syl via (Derives.mp (ex_falso _ _) nn)
  refine TMLibPA.TraceInductionSquare.twoNat i j f x y (Ne.symm ji) jx ?_ ?_ ?_ ?_
    (weaken _ (Derives.eqRefl _)) ?_ ?_ ?_
  · intro a b; exact ⟨trivial,trivial⟩
  · intro a b; exact ⟨trivial,trivial⟩
  · intro a b; simp [f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ im]
  · intro a b; simp [f,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ jm]
  · exact false_to (imp_syl (eq_symm_imp _ _) (pass (.var j))) _
  · exact false_to (pass (.var i)) _
  · have ce := imp_syl (el _ (Derives.pa6 m (.var i)))
      (imp_syl (er _ (Derives.pa6 m (.var j))) (add_cancel_eq _ _ _))
    exact imp_syl (TMLibPA.TraceInduction.preComp _ ce)
      (TMLibPA.TraceInduction.postComp _ (succ_eq (.var i) (.var j)))

/-- Equal decompositions of the same physical radix word have both
equal bounded digits and equal continuation operands. -/
theorem aligned (r m d q dd qq : Term)
    (positive : Derives (.lt .zero m)) :
    Derives (.imp (.and (rawSplitEq r m d q) (rawSplitEq r m dd qq))
      (.imp (range d dd m) (.and (.eq d dd) (.eq q qq)))) := by
  let raw := Form.and (rawSplitEq r m d q) (rawSplitEq r m dd qq)
  let context := Form.and raw (range d dd m)
  have e : Derives (.imp context (.eq (.add d (.mul m q)) (.add dd (.mul m qq)))) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (equal_through _ _ _))
      (imp_syl (and_left _ _) (and_right _ _))
  have e' : Derives (.imp context (equality d dd m q qq)) :=
    imp_syl e (imp_syl (el _ (congr_add_right d (TMLibPA.TraceRadixArithmetic.mul_comm _ _)))
      (er _ (congr_add_right dd (TMLibPA.TraceRadixArithmetic.mul_comm _ _))))
  have digit : Derives (.imp context (.eq d dd)) :=
    imp_mp_ctx (imp_syl (and_right _ _) (remainder_unique _ _ _ _ _)) e'
  have compare : Derives (.imp context (.eq (.add (.mul m q) d) (.add (.mul m qq) dd))) :=
    imp_syl e (imp_syl (el _ (TMLibPA.TraceArithmetic.add_comm _ _))
      (er _ (TMLibPA.TraceArithmetic.add_comm _ _)))
  let v := freshVar ((.mul m q : Term).vars ++ (.add (.mul m qq) dd : Term).vars)
  have all : v ∉ (.mul m q : Term).vars ++ (.add (.mul m qq) dd : Term).vars := freshVar_not_mem _
  have a : v ∉ (.mul m q : Term).vars := fun h => all (List.mem_append_left _ h)
  have b : v ∉ (.add (.mul m qq) dd : Term).vars := fun h => all (List.mem_append_right _ h)
  have ⟨nm,nq⟩ : v ∉ m.vars ∧ v ∉ q.vars := by
    simpa [Term.vars,List.mem_append,not_or] using a
  have ⟨_,nqq,nd⟩ : v ∉ m.vars ∧ v ∉ qq.vars ∧ v ∉ dd.vars := by
    simpa [Term.vars,List.mem_append,not_or] using b
  let T := Form.eq (.add (.mul m q) (.var v)) (.add (.mul m qq) dd)
  have tr := Derives.eqSubst v d dd T trivial trivial
  have tr' : Derives (.imp (.eq d dd)
      (.imp (.eq (.add (.mul m q) d) (.add (.mul m qq) dd))
        (.eq (.add (.mul m q) dd) (.add (.mul m qq) dd)))) := by
    simpa [T,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ nm,term_subst_of_not_mem _ _ _ nq,
      term_subst_of_not_mem _ _ _ nqq,term_subst_of_not_mem _ _ _ nd] using tr
  have both := imp_mp_ctx (imp_syl digit tr') compare
  have quot := imp_syl both (imp_syl (add_cancel_eq _ _ _) (mul_right_cancels m q qq positive))
  exact discharge_and (and_ctx digit quot)

end TMLibPA.TraceQuotient
