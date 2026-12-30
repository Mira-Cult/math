import StockSponsorPRADelayedExchange

/-!
**Search terms** · source dispatch | exact 0 to 8 assembly | conditional PRA implication | remaining heads
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockModelSourceGrammar (Parsed cannot_zero)
open StockIndexedUnifiedPRPaintThin (constant)
open StockLegacyInitGate (equalEval)
open Aperture.Code (ltIf eqIf)
open Aperture.PRA.Object (Derives plain)

def Row (j : Nat) (build : PR 3) : Prop :=
  ∀ p c b l r : M, Parsed .proof p → Aperture.PRA.head p = lit j →
    at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z →
    previous baseOk (pairN p (pairN c b)) Z l → previous baseOk (pairN p (pairN c b)) O r →
    let w := pairN p (pairN c b)
    wanted baseOk w (at3 build w l r)

def branchAt (i : Nat) (yes no : PR 3) : PR 3 :=
  ltIf (one Static.Rules.opcode (.proj 0)) (constant i) yes no

theorem branch_value (i j : Nat) (yes no : PR 3) (p c b l r : M)
    (tag : Aperture.PRA.head p = lit j) :
    let w := pairN p (pairN c b)
    at3 (branchAt i yes no) w l r = if j < i then at3 yes w l r else at3 no w l r := by
  intro w
  let v := push w (push l (push r Fin.elim0))
  have op : eval (one Static.Rules.opcode (.proj 0)) v = lit j := by
    rw [oneE,Equations.proj]
    exact (StockModelCompilerZero.opcode p c b).trans tag
  exact StockD4InferStrict.compare _ j i yes no v op

theorem combine (i j : Nat) (yes no : PR 3)
    (low : j < i → Row (M:=M) j yes) (high : i ≤ j → Row (M:=M) j no) :
    Row (M:=M) j (branchAt i yes no) := by
  intro p c b l r parse tag live hl hr w
  rw [branch_value i j _ _ p c b l r tag]
  split
  · rename_i h; exact low h p c b l r parse tag live hl hr
  · rename_i h; exact high (Nat.le_of_not_lt h) p c b l r parse tag live hl hr

def firstNine := branchAt 1 (one StockD4IdRoof.asm (.proj 0))
  (branchAt 2 (one StockD4BotRoof.asm (.proj 0)) (branchAt 8 thinBuild StockD4CutAssemble.buildPR))

theorem covered (j : Nat) (h : j < 9) : Row (M:=M) j firstNine := by
  apply combine
  · intro lo p c b l r parse tag live _ _ w
    have z : j = 0 := by omega
    subst j
    unfold at3
    rw [oneE,Equations.proj]
    exact identityRow p c b ((StockD4SourceHeight.tag_head p
      (fun e => cannot_zero (e ▸ parse))).trans tag) live
  intro ge
  apply combine
  · intro lo p c b l r parse tag _ _ _ w
    have z : j = 1 := by omega
    subst j
    unfold at3
    rw [oneE,Equations.proj]
    exact bottomRow p c b ((StockD4SourceHeight.tag_head p
      (fun e => cannot_zero (e ▸ parse))).trans tag)
  intro ge2
  apply combine
  · intro lo p c b l r parse tag live hl _ w
    have cases' : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
    · exact structuralRow 0 false (by decide) p c b l r parse tag live hl
    · exact structuralRow 0 true (by decide) p c b l r parse tag live hl
    · exact structuralRow 1 false (by decide) p c b l r parse tag live hl
    · exact structuralRow 1 true (by decide) p c b l r parse tag live hl
    · exact exchangeRow false p c b l r parse tag live hl
    · exact exchangeRow true p c b l r parse tag live hl
  · intro hi p c b l r parse tag live hl hr w
    have z : j = 8 := by omega
    subst j
    exact cutRow p c b l r parse tag live hl hr

theorem assemble (build : PR 3) (rows : ∀ j : Nat, j < 29 → Row (M:=M) j build) :
    Assembly (M:=M) build := by
  intro w l r parse valid hl hr
  let p := Aperture.PRA.F w
  let c := Aperture.PRA.F (G w)
  let b := G (G w)
  have word : pairN p (pairN c b) = w := by
    unfold p c b; rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  obtain ⟨j,v,tag,picked,_⟩ := StockModelCompilerMenu.tag_parsed p parse
  obtain ⟨i,mem,eq⟩ := StockModelSourceGrammar.pick_list _ _ _ picked
  have bound : j < 29 := by
    rw [StockStackGo.lit_eq.mp (tag.symm.trans eq)]
    exact (of_decide_eq_true ((List.all_eq_true).mp StockD4SourceHeight.catalogue (i,v) mem)).1
  rw [← word] at valid hl hr ⊢
  exact rows j bound p c b l r parse tag ((StockD4SourceLegal.actual ..).mp valid).2.1 hl hr

theorem afterStructural (rest : PR 3)
    (remaining : ∀ (N : Type) [Ops N] [Model N], ∀ j : Nat, 9 ≤ j → j < 29 → Row (M:=N) j rest) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply both (branchAt 9 firstNine rest)
  intro N _ _
  apply assemble
  intro j hj
  exact combine 9 j _ _ (covered j) (fun ge => remaining N j ge hj)

#print axioms covered
#print axioms afterStructural
end StockSponsor.PRA.Delayed
