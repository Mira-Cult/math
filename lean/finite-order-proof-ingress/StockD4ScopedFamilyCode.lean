import StockD4FrameSort
import StockD4ScopedFresh
import StockD4CodeExpand

/-! Strengthened Code201 boundary. Every actual earlier child checks its own
canonical frame as well: there is no wrapper only around the outer root.
The opcode table/Plan representation and anchored arithmetic unchanged. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4ScopedFamilyCode
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (frame plan instr ok_eval and_eval)
open StockD4CanonicalCheck (shape shape_eval select_pair)
open StockD4ScopedFresh (freshScoped)
open StockD4CodeMux (mux chosen select)
open StockD4CodeSigned (vals fields childGood)
open StockD4CodeBasic (header f)
open StockD4FrameSort (frameOk)
open StockD4TermSort (verifySort)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRRawPlug (plugPR)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def branches : List (Nat × PR 2) :=
  (StockD4CodeMux.branches verifySort StockD4CodeArithmetic.clash StockD4CodeArithmetic.impossible).map
    (fun z => if z.1 = 4 then (4,StockD4CodeQuant.family freshScoped) else z)

def clauses : List (Nat × PR 2) :=
  branches.map (fun z => (z.1,pAnd (shape z.1) z.2))

def step : PR 2 := pAnd header (pAnd (one frameOk f) (mux clauses))
def codeOk : PR 2 := StockD4CodeHeader.okPR step

theorem local_pass (w F : M) :
    at2 codeOk w F = O ↔ frame w = F ∧ eval header (vals step w) = O ∧
      at1 frameOk F = O ∧ eval (mux clauses) (vals step w) = O := by
  rw [codeOk,ok_eval,StockActualTable.result_at]
  change _ ∧ eval step (vals step w) = O ↔ _
  have h : eval (one frameOk f) (vals step w) = at1 frameOk (frame w) := by
    rw [oneE,(fields step w).2.1]
  have q : eval step (vals step w) =
      eval (pAnd header (pAnd (one frameOk f) (mux clauses))) (vals step w) := rfl
  rw [q,and_eval,and_eval,h]
  constructor
  · rintro ⟨e,p,q,b⟩
    exact ⟨e,p,e ▸ q,b⟩
  · rintro ⟨e,p,q,b⟩
    exact ⟨e,p,e.symm ▸ q,b⟩

theorem frame_checked (w F : M) (h : at2 codeOk w F = O) : at1 frameOk F = O :=
  ((local_pass w F).mp h).2.2.1

theorem dispatched (w F : M) (h : at2 codeOk w F = O) :
    frame w = F ∧ ∃ n op,
      (n,op) ∈ branches ∧
      fieldM (instr w) 0 = lit n ∧ instr w = StockD4CanonicalCheck.spelling n (instr w) ∧ eval op (vals step w) = O := by
  obtain ⟨e,_,_,b⟩ := (local_pass w F).mp h
  rw [chosen] at b
  cases r : select (fieldM (instr w) 0) clauses with
  | none =>
    rw [r] at b
    exact False.elim (zeroNeOne b)
  | some s =>
    rw [r] at b
    obtain ⟨n,op,mem,tag,opword⟩ := select_pair _ _ _ r
    rw [opword,and_eval,shape_eval] at b
    exact ⟨e,n,op,mem,tag,b.1,b.2⟩

def Expanded (c F : M) : Prop :=
    let ins := instr c
    let tag := fieldM ins 0
    let p := plan c
    (tag = lit 0 ∧
      let is := fieldM ins 1; let D := fieldM ins 2; let c' := fieldM ins 3
      (∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR F) ∧
      selectRowsM is F = D ∧ at2 codeOk c' D = O ∧ p = thinM is (plan c')) ∨
    (tag = lit 1 ∧
      let a := fieldM ins 1; let cL := fieldM ins 2; let cR := fieldM ins 3
      at2 codeOk cL (consN (sNegM a) F) = O ∧ at2 codeOk cR (consN (sPosM a) F) = O ∧
      p = cutM (plan cL) (plan cR)) ∨
    (tag = lit 2 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3; let c' := fieldM ins 4
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eConjM a b) ∧
      at2 codeOk c' (consN (sPosM a) (consN (sPosM b) F)) = O ∧
      p = splitAtM i (plan c')) ∨
    (tag = lit 3 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3
      let cL := fieldM ins 4; let cR := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eConjM a b) ∧
      at2 codeOk cL (consN (sNegM a) F) = O ∧ at2 codeOk cR (consN (sNegM b) F) = O ∧
      p = offerM i (plan cL) (plan cR)) ∨
    (tag = lit 4 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let n := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eAllM s a) ∧
      at2 freshScoped (pairN s n) (pairN a F) = O ∧
      at2 codeOk c' (consN (sNegM (at2 plugPR (pairN a Z) (ePM s n))) F) = O ∧
      p = familyM i (plan c')) ∨
    (tag = lit 5 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eNegM a) ∧
      at2 codeOk c' (consN (sNegM a) F) = O ∧
      p = extendM i denyOutM (plan c')) ∨
    (tag = lit 6 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eNegM a) ∧
      at2 codeOk c' (consN (sPosM a) F) = O ∧
      p = extendM i affirmOutM (plan c')) ∨
    (tag = lit 7 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eAllM s a) ∧
      at2 verifySort s t = O ∧
      at2 codeOk c' (consN (sPosM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = extendM i selectBodyM (plan c')) ∨
    (tag = lit 8 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eApM (eAbsM s a) t) ∧
      at2 codeOk c' (consN (sPosM (at2 plugPR (pairN a Z) t)) F) = O ∧
      p = aliasAtM i (plan c')) ∨
    (tag = lit 9 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eApM (eAbsM s a) t) ∧
      at2 codeOk c' (consN (sNegM (at2 plugPR (pairN a Z) t)) F) = O ∧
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
      at2 codeOk c' F = O ∧ p = planReserveM (plan c'))

theorem accepted (w F : M) (h : at2 codeOk w F = O) :
    Expanded w F := by
  obtain ⟨r,n,op,mem,tag,_,q⟩ := dispatched w F h
  have hd : n ≤ 14 := by
    simp [branches,StockD4CodeMux.branches] at mem
    omega
  have ids : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  let d := step
  rw [← r]
  unfold Expanded
  dsimp only
  rcases ids with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [branches,StockD4CodeMux.branches] at mem
    rw [mem] at q
  · have x := (StockD4CodeThin.thin_eval d w).mp q
    exact Or.inl ⟨tag,x.1,x.2.1,x.2.2.1.2,x.2.2.2⟩
  · have x := (StockD4CodeBasicGeneral.cut_eval d w).mp q
    exact Or.inr (Or.inl ⟨tag,x.1.2,x.2.1.2,x.2.2⟩)
  · have x := (StockD4CodeSigned.split_eval d w).mp q
    exact Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩))
  · have x := (StockD4CodeSigned.offer_eval d w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2.1.2,x.2.2.2⟩)))
  · have x := (StockD4CodeQuant.fam_eval d freshScoped w).mp q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1,x.2.2.1.2,x.2.2.2⟩))))
  · have x := (StockD4CodeSigned.negate_eval d w 17 18 StockD4CodeSigned.negateP).mp q
    rw [StockD4CodeSigned.methodP] at x
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩)))))
  · have x := (StockD4CodeSigned.negate_eval d w 18 17 StockD4CodeSigned.negateN).mp q
    rw [StockD4CodeSigned.methodN] at x
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨tag,x.1.1,x.1.2,x.2.1.2,x.2.2⟩))))))
  · have x := (StockD4CodeQuant.allT_eval d verifySort w).mp q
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

#print axioms frame_checked
#print axioms accepted
end Aperture.PRA.StockD4ScopedFamilyCode
