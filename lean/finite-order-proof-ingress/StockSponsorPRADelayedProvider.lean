import StockD4NominalSourceLegal
import StockSponsorPRADelayedPropositional

/-!
**Search terms** · provider terminal | actual source plan | reserve fromTree | six theory rules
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

open Static.Provider (treePR leafPR make0 make1 make2 make3 make4 make5)
open StockModelOriginalCutSelect (cutTable)
open Static.Rules (caseProvider)
open Aperture.Code (left right)
open StockModelSourceGrammar (Parsed)
open StockD4CodeHeader (mkPR)
open StockD4SourceLegal (scopeOk)
open StockD4NominalSourceLegal (nominalScope)

def requestAt (p c b : M) :=
  pairN (reqM b c (at1 target.out.pr (pairN p (pairN c b)))) p

theorem provider_price (j : Nat) (lo : 23 ≤ j) (hi : j < 29) (p c b : M)
    (tag : Aperture.PRA.head p = lit j) :
    let w := pairN p (pairN c b)
    at1 Static.planPR w = at1 leafPR w := by
  intro w
  obtain ⟨d,sel,got⟩ := StockModelCompilerZero.exact w j (.inr (.inr ⟨lo,by omega⟩))
    ((StockModelCompilerZero.opcode p c b).trans tag)
  have e : cutTable[j]? = some caseProvider.box := by
    have cases' : j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [Option.some.inj (sel.symm.trans e)] at got
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [got,sndPair]; rfl

def providerBuild : PR 3 :=
  let w : PR 3 := PR.proj 0
  let D := one target.out.pr w
  let req := pair (one Aperture.Code.second (one Aperture.Code.second w)) (pair (one Aperture.Code.first (one Aperture.Code.second w)) D)
  mkPR D (one leafPR w) (pNode1 15 (one treePR (pair req (one Aperture.Code.first w))))

theorem provider_evalAt (p c b l r : M) :
    let w := pairN p (pairN c b)
    at3 providerBuild w l r = mk (at1 target.out.pr w) (at1 leafPR w)
      (node1M 15 (at1 treePR (requestAt p c b))) := by
  intro w
  let v := push w (push l (push r Fin.elim0))
  have ve : v 0 = pairN p (pairN c b) := rfl
  change eval providerBuild v = _
  unfold providerBuild mkPR
  simp only [pNode3E,pNode1E,oneE,pairE,fE,gE,Equations.proj,ve,fstPair,sndPair]
  rfl

def Source (j : Nat) (p c b : M) : Prop :=
  Parsed .proof p ∧ Aperture.PRA.head p = lit j ∧
  at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z ∧ at1 scopeOk b = O ∧ at1 nominalScope b = O

def ScopedRow (j : Nat) (build : PR 3) : Prop :=
  ∀ p c b l r : M, Source j p c b →
    let w := pairN p (pairN c b)
    previous baseOk w Z l → previous baseOk w O r → wanted baseOk w (at3 build w l r)

def TreeSound (j : Nat) (code : PR 1) : Prop :=
  ∀ p c b : M, Source j p c b →
    treeCheckM (at1 code (requestAt p c b)) (at1 target.out.pr (pairN p (pairN c b))) = O

theorem provider_row {i : Nat} {code : PR 1}
    (pick : [make0.out.pr,make1.out.pr,make2.out.pr,make3.out.pr,make4.out.pr,make5.out.pr][i]? =
      some code) (hi : i < 6) (sound : TreeSound (M:=M) (23+i) code) :
    ScopedRow (M:=M) (23+i) providerBuild := by
  intro p c b l r h w _ _
  have price := provider_price (23+i) (by omega) (by omega) p c b h.2.1
  rw [provider_evalAt]
  refine ⟨?_,(plan_mk ..).trans price.symm⟩
  have val : at1 leafPR w = planReserveM
      (fromTreeM (at1 treePR (requestAt p c b)) (at1 target.out.pr w)) := by
    rw [leafPR_M]
    unfold w
    rw [fstPair,sndPair,fstPair,sndPair]; rfl
  rw [val]
  apply tree_intro
  unfold requestAt
  rw [treePR_hit_M (rule:=p) (i:=i) (by
    refine Eq.trans ?_ h.2.1
    conv => lhs; rw [← cons_eta p (fun e => StockModelSourceGrammar.cannot_zero (e ▸ h.1))]
    rw [fieldM_cons_zero]) pick]
  exact sound p c b h

#print axioms provider_row
end StockSponsor.PRA.Delayed
