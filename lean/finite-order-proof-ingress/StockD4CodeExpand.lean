import StockD4CanonicalCheck
import StockD4CodeBasicGeneral

/-! Sound expansion for every accepted canonical instruction.
Arithmetic uses the anchored d4 schedule contract, not the legacy
first-match line enumeration. No adequacy of the source emitter follows. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CodeExpand
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (frame plan instr)
open StockD4CanonicalCheck (codeOk step)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRRawPlug (plugPR)
variable {M : Type} [Ops M] [Model M]

def Expanded (term : PR 2) (c F : M) : Prop :=
    let ins := instr c
    let tag := fieldM ins 0
    let p := plan c
    (tag = lit 0 ∧
      let is := fieldM ins 1; let D := fieldM ins 2; let c' := fieldM ins 3
      (∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR F) ∧
      selectRowsM is F = D ∧ at2 (codeOk term) c' D = O ∧ p = thinM is (plan c')) ∨
    (tag = lit 1 ∧
      let a := fieldM ins 1; let cL := fieldM ins 2; let cR := fieldM ins 3
      at2 (codeOk term) cL (consN (sNegM a) F) = O ∧ at2 (codeOk term) cR (consN (sPosM a) F) = O ∧
      p = cutM (plan cL) (plan cR)) ∨
    (tag = lit 2 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3; let c' := fieldM ins 4
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eConjM a b) ∧
      at2 (codeOk term) c' (consN (sPosM a) (consN (sPosM b) F)) = O ∧
      p = splitAtM i (plan c')) ∨
    (tag = lit 3 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3
      let cL := fieldM ins 4; let cR := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eConjM a b) ∧
      at2 (codeOk term) cL (consN (sNegM a) F) = O ∧ at2 (codeOk term) cR (consN (sNegM b) F) = O ∧
      p = offerM i (plan cL) (plan cR)) ∨
    (tag = lit 4 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let n := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eAllM s a) ∧
      at2 StockD4Fresh.freshOk (pairN s n) (pairN a F) = O ∧
      at2 (codeOk term) c' (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O ∧
      p = familyM i (plan c')) ∨
    (tag = lit 5 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eNegM a) ∧
      at2 (codeOk term) c' (consN (sNegM a) F) = O ∧
      p = extendM i denyOutM (plan c')) ∨
    (tag = lit 6 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eNegM a) ∧
      at2 (codeOk term) c' (consN (sPosM a) F) = O ∧
      p = extendM i affirmOutM (plan c')) ∨
    (tag = lit 7 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eAllM s a) ∧
      at2 term s t = O ∧
      at2 (codeOk term) c' (consN (sPosM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = extendM i selectBodyM (plan c')) ∨
    (tag = lit 8 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eApM (eAbsM s a) t) ∧
      at2 (codeOk term) c' (consN (sPosM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = aliasAtM i (plan c')) ∨
    (tag = lit 9 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eApM (eAbsM s a) t) ∧
      at2 (codeOk term) c' (consN (sNegM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = aliasAtM i (plan c')) ∨
    (tag = lit 10 ∧
      let i := fieldM ins 1
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM eBotM ∧ p = haltAtM i) ∨
    (tag = lit 11 ∧
      let i := fieldM ins 1; let j := fieldM ins 2; let a := fieldM ins 3
      i <ₚ at1 lenPR F ∧ j <ₚ at1 lenPR F ∧
      valAtM i F = sPosM a ∧ valAtM j F = sNegM a ∧ p = linkM i j) ∨
    (tag = lit 12 ∧
      let i := fieldM ins 1; let d := fieldM ins 2
      i <ₚ at1 lenPR F ∧ at2 Anchored.checkPR d F = O ∧
      valAtM i F = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) ∧
      p = chargeLineM (Anchored.slotsM d F) (argOneM useLineM (argSlotM i))) ∨
    (tag = lit 13 ∧
      let x := fieldM ins 1; let d := fieldM ins 2
      at2 Anchored.checkPR d F = O ∧ lineEndsM d = pairN (eSuccM x) eZeroM ∧
      p = chargeLineM (Anchored.slotsM d F) (argOneM planStopM argUnitM)) ∨
    (tag = lit 14 ∧
      let c' := fieldM ins 1
      at2 (codeOk term) c' F = O ∧ p = planReserveM (plan c'))

theorem accepted (term : PR 2) (w F : M) (h : at2 (codeOk term) w F = O) :
    Expanded term w F := by
  obtain ⟨r,n,op,mem,tag,_,q⟩ := StockD4CanonicalCheck.accepted term w F h
  have hd : n ≤ 14 := by
    simp only [StockD4CodeMux.branches,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    omega
  have ids : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  let d := StockD4CanonicalCheck.step term
  rw [← r]
  unfold Expanded
  dsimp only
  rcases ids with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [StockD4CodeMux.branches] at mem
    rw [mem] at q
  · have x := (StockD4CodeThin.thin_eval d w).mp q
    exact Or.inl ⟨tag,x.1,x.2.1,x.2.2.1.2,x.2.2.2⟩
  · have x := (StockD4CodeBasicGeneral.cut_eval d w).mp q
    exact Or.inr (Or.inl ⟨tag,x.1.2,x.2.1.2,x.2.2⟩)
  · have x := (StockD4CodeSigned.split_eval d w).mp q
    exact Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩))
  · have x := (StockD4CodeSigned.offer_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2.1.2,x.2.2.2⟩)))
  · have x := (StockD4CodeQuant.fam_eval d StockD4Fresh.freshOk w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1,x.2.2.1.2,x.2.2.2⟩))))
  · have x := (StockD4CodeSigned.negate_eval d w 17 18 StockD4CodeSigned.negateP).mp q
    rw [StockD4CodeSigned.methodP] at x
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩)))))
  · have x := (StockD4CodeSigned.negate_eval d w 18 17 StockD4CodeSigned.negateN).mp q
    rw [StockD4CodeSigned.methodN] at x
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩))))))
  · have x := (StockD4CodeQuant.allT_eval d term w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1,x.2.2.1.2,x.2.2.2⟩)))))))
  · have x := (StockD4CodeQuant.alias_eval d w 17).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩))))))))
  · have x := (StockD4CodeQuant.alias_eval d w 18).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩)))))))))
  · have x := (StockD4CodeBasicGeneral.bot_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2⟩))))))))))
  · have x := (StockD4CodeBasicGeneral.link_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.2.1.1,x.1.2,x.2.1.2,x.2.2⟩)))))))))))
  · have x := (StockD4CodeArithmetic.clash_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.2.1.1,x.1,x.2.1.2,x.2.2⟩))))))))))))
  · have x := (StockD4CodeArithmetic.impossible_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1,x.2.1,x.2.2⟩)))))))))))))
  · have x := (StockD4CodeBasicGeneral.reserve_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨tag,x.1.2,x.2⟩))))))))))))))

#print axioms accepted
end Aperture.PRA.StockD4CodeExpand
