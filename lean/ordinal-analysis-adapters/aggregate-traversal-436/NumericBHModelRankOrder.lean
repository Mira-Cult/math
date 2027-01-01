import NumericBHModelRanks

/-! Monotone finite occurrence ranks with literal model-encoded words.
The proof only uses quantifier-free induction on the actual numerical
counter, with external hypotheses specifying the local order relation. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open Aperture.PRA Aperture.Bridge Aperture.Code
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

theorem rankCountMono (p q : PR 3) (n w x y c d : M)
    (h : ∀ i,i<ₚ n→eval3M p (Packed.Rows.slot i w) x c=O→eval3M q (Packed.Rows.slot i w) y d=O) :
    rankCountM p n w x c≤ₚ rankCountM q n w y d := by
  refine Model.induction (fun i=>i≤ₚ n→rankCountM p i w x c≤ₚ rankCountM q i w y d)
    (by unfold rankCountM LEq;pra_matrix <;> exact eval4Term (M:=M) _ _ _ _) ?_ ?_ n (leR _)
  · intro _;rw [rankCountZeroM,rankCountZeroM];exact leR _
  · intro j ih hj
    rw [rankCountSuccM,rankCountSuccM]
    have he:=ih (leTrans (leStep _) hj)
    by_cases hp : eval3M p (Packed.Rows.slot j w) x c=O
    · rw [ite_eq_left hp,ite_eq_left (h j hj hp)]
      exact leAddRight he _
    · rw [ite_eq_right hp,addZ]
      exact leTrans he (leParts _ _)

theorem rankCountStrict (p q : PR 3) (n w x y c d j : M)
    (hj : j<ₚ n)
    (h : ∀ i,i<ₚ n→eval3M p (Packed.Rows.slot i w) x c=O→eval3M q (Packed.Rows.slot i w) y d=O)
    (hp : eval3M p (Packed.Rows.slot j w) x c≠O)
    (hq : eval3M q (Packed.Rows.slot j w) y d=O) :
    rankCountM p n w x c<ₚ rankCountM q n w y d := by
  refine Model.induction (fun i=>i≤ₚ n→j<ₚ i→rankCountM p i w x c<ₚ rankCountM q i w y d)
    (by unfold rankCountM LEq LTh;pra_matrix <;> exact eval4Term (M:=M) _ _ _ _) ?_ ?_ n (leR _) hj
  · intro _ hz;exact False.elim (noSuccZ _ hz)
  · intro i ih hi ji
    rw [rankCountSuccM,rankCountSuccM]
    by_cases e:i=j
    · subst i
      rw [ite_eq_right hp,ite_eq_left hq,addZ]
      have he:=rankCountMono p q j w x y c d (fun k hk=>h k (leTrans hk (leTrans (leStep _) hj)))
      unfold LTh
      rw [show O=S Z from rfl,addS,addZ]
      exact leSucc he
    · have lt : j<ₚ i := by
        rcases Packed.leOrLt (S j) i with h|h
        · exact h
        · have hj' : i≤ₚ j := lePred h
          rcases Packed.ltOrEq hj' with lti|eq
          · exact False.elim (Packed.notLT i (leTrans lti (lePred ji)))
          · exact False.elim (e eq)
      have he:=ih (leTrans (leStep _) hi) lt
      by_cases hp' : eval3M p (Packed.Rows.slot i w) x c=O
      · rw [ite_eq_left hp',ite_eq_left (h i hi hp')]
        unfold LTh at *
        rw [←addSucc]
        exact leAddRight he _
      · rw [ite_eq_right hp',addZ]
        exact leTrans he (leParts _ _)

theorem crossRanksSlotReflect (p : PR 3) (n w z c k : M)
    (hk : k<ₚ n) (hn : n≤ₚ Packed.Rows.width w) :
    Packed.Rows.slot (n⊖ₚ S k) (crossRanksM p n w z c) =
      (Packed.Rows.width w⊖ₚ S k)⊕ₚ rankCountM p (Packed.Rows.width z) z
        (Packed.Rows.slot (Packed.Rows.width w⊖ₚ S k) w) c := by
  let v := (Packed.Rows.width w⊖ₚ S k)⊕ₚ rankCountM p (Packed.Rows.width z) z
        (Packed.Rows.slot (Packed.Rows.width w⊖ₚ S k) w) c
  refine Model.induction (fun i=>k<ₚ i→i≤ₚ Packed.Rows.width w→
    Packed.Rows.slot (i⊖ₚ S k) (crossRanksM p i w z c)=v)
    (by unfold crossRanksM LEq LTh Packed.Rows.width Packed.Rows.slot;pra_matrix <;> exact eval4Term (M:=M) _ _ _ _) ?_ ?_ n hk hn
  · intro h _;exact False.elim (noSuccZ _ h)
  · intro j ih hj hw
    rw [crossRanksStepM]
    rcases Packed.ltOrEq (lePred hj) with lt|eq
    · change Packed.Rows.slot _ (Packed.consN _ _) = _
      rw [subSS,Packed.ltDiff lt,Packed.Rows.slotS,ih lt (leTrans (leStep _) hw)]
    · subst j
      change Packed.Rows.slot _ (Packed.consN _ _) = _
      rw [subSelf,Packed.Rows.slotZ]

theorem crossRanksSlot (p : PR 3) (w z c i : M) (hi : i<ₚ Packed.Rows.width w) :
    Packed.Rows.slot i (crossRanksM p (Packed.Rows.width w) w z c) =
      i⊕ₚ rankCountM p (Packed.Rows.width z) z (Packed.Rows.slot i w) c := by
  have h := crossRanksSlotReflect p (Packed.Rows.width w) w z c
    (Packed.Rows.width w⊖ₚ S i) (Packed.Rows.reflectLt hi) (leR _)
  rw [Packed.Rows.reflectTwice hi] at h
  exact h

theorem rankCountExactCut (p : PR 3) (n m w x c : M) (hm : m≤ₚ n)
    (h : ∀ j,j<ₚ n→(eval3M p (Packed.Rows.slot j w) x c=O ↔ j<ₚ m)) :
    rankCountM p n w x c=m := by
  refine (Model.induction (fun i=>i≤ₚ n→
    (i≤ₚ m→rankCountM p i w x c=i) ∧ (m≤ₚ i→rankCountM p i w x c=m))
    (by unfold rankCountM LEq;pra_matrix <;> exact eval4Term (M:=M) _ _ _ _) ?_ ?_ n (leR _)).2 hm
  · intro _
    rw [rankCountZeroM]
    refine ⟨fun _=>rfl,fun h=>?_⟩
    rcases Packed.ltOrEq h with lt|eq
    · exact False.elim (noSuccZ _ lt)
    · exact eq.symm
  · intro j ih hj
    obtain ⟨l,r⟩:=ih (leTrans (leStep _) hj)
    constructor
    · intro jm
      rw [rankCountSuccM,l (leTrans (leStep _) jm),ite_eq_left ((h j hj).mpr jm)]
      rw [show O=S Z from rfl,addS,addZ]
    · intro mj
      rw [rankCountSuccM]
      rcases Packed.leOrLt m j with le|lt
      · rw [r le,ite_eq_right (fun e=>Packed.notLT _ (leTrans ((h j hj).mp e) le)),addZ]
      · rw [l (leTrans (leStep _) lt),ite_eq_left ((h j hj).mpr lt),show O=S Z from rfl,addS,addZ]
        rcases Packed.ltOrEq mj with bad|eq
        · exact False.elim (Packed.notLT _ (leTrans bad lt))
        · exact eq.symm

#print axioms rankCountExactCut
#print axioms crossRanksSlot
#print axioms rankCountMono
#print axioms rankCountStrict
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

