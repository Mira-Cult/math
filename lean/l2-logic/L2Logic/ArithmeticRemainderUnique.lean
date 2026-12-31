import L2Logic.ArithmeticDifference
import L2Logic.ArithmeticDistributive

/-! Uniqueness of the actual object quotient and remainder by
ordered-semiring reasoning with literal existential elimination. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem withDifference {t u : Term} {goal : L2.Form} (h : D T Γ (.lt t u))
    (branch : ∀ d : Nat, D T (Γ++[.eq u (.add t (.succ (.var d)))]) goal) : D T Γ goal := by
  let avoid:=Γ.flatMap L2.Form.freeNumVars ++ goal.freeNumVars
  obtain ⟨d,_,_,hd,p⟩:=ltWitnessAvoid (T:=T) t u avoid
  have hExists : D T Γ (difference d t u) := mp (lift p) h
  apply ex0Elim hExists (branch d)
  · intro f hf hmem
    exact hd (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,hf,hmem⟩))
  · intro hmem; exact hd (by simp [avoid,hmem])

theorem impossibleRemainder {r m z : Term} {goal : L2.Form}
    (eq : D T Γ (.eq r (.add m z))) (lt : D T Γ (.lt r m)) : D T Γ goal := by
  apply withDifference lt
  intro d
  let Δ:=Γ++[.eq m (.add r (.succ (.var d)))]
  let H:=under T Δ
  have e : D T Δ (.eq m (.add r (.succ (.var d)))) := hyp (by simp [Δ])
  have eq' : D T Δ (.eq r (.add m z)) := weaken eq (fun f hf=>List.mem_append_left _ hf)
  have e1 := eqTrans e (congrAddLeft (.succ (.var d)) eq')
  have e2 : D T Δ (.eq m (.add m (.add z (.succ (.var d))))) :=
    eqTrans e1 (lift (addAssoc m z (.succ (.var d))))
  have cancel : D T Δ (.eq .zero (.add z (.succ (.var d)))) :=
    addCancelLeft (eqTrans (lift (.ax (.pa3 m))) e2)
  have bad : D T Δ (.eq (.succ (.add z (.var d))) .zero) :=
    eqSymm (eqTrans cancel (lift (.ax (.pa4 z (.var d)))))
  exact H.mp (H.mp (H.ex_falso _ _) (lift (.ax (.pa1 (.add z (.var d)))))) bad

theorem divisionLessImpossible {a s q₁ q₂ r₁ r₂ : Term} {goal : L2.Form}
    (h₁ : D T Γ (divBody a (.succ s) q₁ r₁))
    (h₂ : D T Γ (divBody a (.succ s) q₂ r₂))
    (h : D T Γ (.lt q₁ q₂)) : D T Γ goal := by
  apply withDifference h
  intro d
  let Δ:=Γ++[.eq q₂ (.add q₁ (.succ (.var d)))]
  let H:=under T Δ
  let m:=Term.succ s
  let k:=Term.mul q₁ m
  let l:=Term.mul (.var d) m
  have e : D T Δ (.eq q₂ (.add q₁ (.succ (.var d)))) := hyp (by simp [Δ])
  have b₁ : D T Δ (divBody a m q₁ r₁) := weaken h₁ (fun f hf=>List.mem_append_left _ hf)
  have b₂ : D T Δ (divBody a m q₂ r₂) := weaken h₂ (fun f hf=>List.mem_append_left _ hf)
  have e₁ : D T Δ (.eq a (.add k r₁)) := H.mp (H.and_left _ _) b₁
  have e₂ : D T Δ (.eq a (.add (.mul q₂ m) r₂)) := H.mp (H.and_left _ _) b₂
  have a1 : D T Δ (.eq (.mul q₂ m) (.mul (.add q₁ (.succ (.var d))) m)) := congrMulLeft m e
  have a2 : D T Δ (.eq (.mul (.add q₁ (.succ (.var d))) m) (.add k (.mul (.succ (.var d)) m))) :=
    lift (addMul q₁ (.succ (.var d)) m)
  have a3 : D T Δ (.eq (.add k (.mul (.succ (.var d)) m)) (.add k (.add l m))) :=
    congrAddRight k (lift (succMul (.var d) m))
  have sum : D T Δ (.eq (.add k r₁) (.add (.add k (.add l m)) r₂)) :=
    eqTrans (eqTrans (eqSymm e₁) e₂) (congrAddLeft r₂ (eqTrans (eqTrans a1 a2) a3))
  have sr : D T Δ (.eq r₁ (.add (.add l m) r₂)) :=
    addCancelLeft (eqTrans sum (lift (addAssoc k (.add l m) r₂)))
  have sr' : D T Δ (.eq r₁ (.add m (.add l r₂))) :=
    eqTrans (eqTrans sr (congrAddLeft r₂ (lift (addComm l m)))) (lift (addAssoc m l r₂))
  exact impossibleRemainder sr' (H.mp (H.and_right _ _) b₁)

theorem divisionUnique {a s q₁ q₂ r₁ r₂ : Term}
    (h₁ : D T Γ (divBody a (.succ s) q₁ r₁))
    (h₂ : D T Γ (divBody a (.succ s) q₂ r₂)) :
    D T Γ (.and (.eq q₁ q₂) (.eq r₁ r₂)) := by
  let H:=under T Γ
  let goal:=L2.Form.and (.eq q₁ q₂) (.eq r₁ r₂)
  let L:=L2.Form.lt q₁ q₂
  let R:=L2.Form.lt q₂ q₁
  let E:=L2.Form.eq q₁ q₂
  let m:=Term.succ s
  have equal : D T Γ (.imp E goal) := by
    apply introImp
    let Δ:=Γ++[E]
    let H':=under T Δ
    have e : D T Δ E:=hyp (by simp [Δ])
    have b₁ : D T Δ (divBody a m q₁ r₁) := weaken h₁ (fun f hf=>List.mem_append_left _ hf)
    have b₂ : D T Δ (divBody a m q₂ r₂) := weaken h₂ (fun f hf=>List.mem_append_left _ hf)
    have e₁ : D T Δ (.eq a (.add (.mul q₁ m) r₁)) := H'.mp (H'.and_left _ _) b₁
    have e₂ : D T Δ (.eq a (.add (.mul q₂ m) r₂)) := H'.mp (H'.and_left _ _) b₂
    have eq : D T Δ (.eq (.add (.mul q₁ m) r₁) (.add (.mul q₁ m) r₂)) :=
      eqTrans (eqTrans (eqSymm e₁) e₂) (congrAddLeft r₂ (congrMulLeft m (eqSymm e)))
    exact H'.and_intro e (addCancelLeft eq)
  have left : D T Γ (.imp L goal) := by
    apply introImp
    exact divisionLessImpossible (weaken h₁ (fun f hf=>List.mem_append_left _ hf))
      (weaken h₂ (fun f hf=>List.mem_append_left _ hf)) (hyp (by simp [L]))
  have right : D T Γ (.imp R goal) := by
    apply introImp
    exact divisionLessImpossible (weaken h₂ (fun f hf=>List.mem_append_left _ hf))
      (weaken h₁ (fun f hf=>List.mem_append_left _ hf)) (hyp (by simp [R]))
  exact H.mp (H.or_elim equal (H.or_elim left right)) (lift (compareTotal q₁ q₂))

#print axioms withDifference
#print axioms divisionLessImpossible
#print axioms divisionUnique
end L2Logic.ACA0.Context
