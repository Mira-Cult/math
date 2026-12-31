import L2Logic.ArithmeticMultiple

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem ltTrans {a b c : Term} (h : D T Γ (.lt a b)) (k : D T Γ (.lt b c)) : D T Γ (.lt a c) := by
  apply withDifference k
  intro d
  let Δ:=Γ++[.eq c (.add b (.succ (.var d)))]
  have e : D T Δ (.eq c (.add b (.succ (.var d)))):=hyp (by simp [Δ])
  have h' := weaken (Δ:=Δ) h (fun f hf=>List.mem_append_left _ hf)
  exact mp (ltRwRight a (eqSymm e)) (ltAddRight h' (.succ (.var d)))

theorem ltAddElimLeft {a b c : Term} (h : D T Γ (.lt (.add a b) c)) : D T Γ (.lt a c) := by
  apply withDifference h
  intro d
  let Δ:=Γ++[.eq c (.add (.add a b) (.succ (.var d)))]
  have e : D T Δ (.eq c (.add (.add a b) (.succ (.var d)))):=hyp (by simp [Δ])
  have e2 : D T Δ (.eq c (.add a (.add b (.succ (.var d))))) :=
    eqTrans e (lift (addAssoc a b (.succ (.var d))))
  have e3 : D T Δ (.eq (.add a (.add b (.succ (.var d)))) (.succ (.add a (.add b (.var d))))) :=
    eqTrans (congrAddRight a (lift (.ax (.pa4 b (.var d))))) (lift (.ax (.pa4 a (.add b (.var d)))))
  exact mp (ltRwRight a (eqSymm (eqTrans e2 e3))) (lift (ltAddSucc a (.add b (.var d))))

theorem ltAddElimRight {a b c : Term} (h : D T Γ (.lt (.add a b) c)) : D T Γ (.lt b c) :=
  ltAddElimLeft (mp (ltRwLeft c (lift (addComm a b))) h)

theorem ltSuccRight {a b : Term} (h : D T Γ (.lt a b)) : D T Γ (.lt a (.succ b)) :=
  let H:=under T Γ
  H.mp (H.iff_mpr (lift (.ax (.ltSucc a b)))) (H.or_inl h)

theorem ltSuccFromEq {a b : Term} (h : D T Γ (.eq a b)) : D T Γ (.lt a (.succ b)) :=
  let H:=under T Γ
  H.mp (H.iff_mpr (lift (.ax (.ltSucc a b)))) (H.or_inr h)

theorem ltSuccCongr {a b : Term} (h : D T Γ (.lt a b)) : D T Γ (.lt (.succ a) (.succ b)) :=
  mp ((under T Γ).iff_mpr (lift (succLtSucc a b))) h

#print axioms ltTrans
#print axioms ltAddElimLeft
end L2Logic.ACA0.Context
