import StockSponsorPRADelayedProvider

/-!
**Search terms** · nominal source invariant | arbitrary model scope | ten remaining source obligations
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

open StockD4CompanionInvariant (Local wanted previous)
open StockD4NominalSourceLegal (valid)
open Static.Provider (make0 make1 make2 make3 make4 make5)
open StockD4SharedBoot (body body_eq)
open StockModelSourceGrammar (Parsed)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorOriginalImageBase (rootAddress)
open StockModelRootCutBoundary (cfg)
open StockD4RootRoof (named rootM initRoot)
open Aperture.PRA.Object (Derives plain)

namespace Nominal

def Assembly (build : PR 3) : Prop :=
  ∀ w l r : M, Parsed .proof (Aperture.PRA.F w) → at1 valid w = O →
    previous baseOk w Z l → previous baseOk w O r → wanted baseOk w (at3 build w l r)

theorem root (build : PR 3) (h : Assembly (M := M) build)
    (u : M) (hu : at1 provesPR u = O) :
    wanted baseOk (at1 rootAddress (cfg u)) (at1 (body build) u) := by
  have rows : Local (M := M) valid baseOk build :=
    ⟨StockD4NominalSourceLegal.local_down, h⟩
  rw [body_eq]
  apply StockD4CompanionInvariant.root valid baseOk build rows _ _ (StockD4NominalSourceLegal.original u hu)
  rw [StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id,fstPair]
  exact ((provesPR_iff u).mp hu).1

theorem laws (build : PR 3) (h : Assembly (M := M) build) :
    Anchored.Run.Laws M (machine build) where
  plan_nz _ _ ok := nonzero ok
  spec_plan _ _ _ _ _ _ fr tm ok := (specialize_ok fr tm ok).1
  spec_ok _ _ _ _ _ _ fr tm ok := (specialize_ok fr tm ok).2
  init_bad u _ := StockD4RootRoof.init_bad (load build) u
  init_canon u m _ := StockD4RootRoof.init_canon (load build) u m
  init_ok u hu := by
    have hw := (root build h u hu).1
    rw [StockD4OldRootSigned.roof u hu] at hw
    have hr := wrap_ok hw closedRenM_Z
    have fixed : paintBrM Z (rootM : M) = rootM := by
      rw [rootM,paintBrM_cons,paintBrM_Z,paintSignedM_neg,named_id]
    rw [fixed] at hr
    simp only [machine,StockD4RootRoof.init_eval,fstPair,sndPair,load_eval]
    exact hr
  init_price u hu := by
    have hw := (root build h u hu).2
    simp only [machine,StockD4RootRoof.init_eval,fstPair,sndPair,load_eval,wrap_price]
    have z := StockD4RootRoof.seed_price (body build) u hu (by
      rw [StockD4CodeHeader.plan_eval, hw, StockModelCutRootParent.initial_plan,
        StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id])
      (StockD4SameSeats.same_seats u hu).symm
    rw [StockD4RootRoof.init_eval,fstPair,sndPair,StockD4CodeHeader.plan_eval] at z
    exact z
  expand_sound _ _ ok := ready ok

theorem assemble (build : PR 3) (rows : ∀ j : Nat, j < 29 → ScopedRow (M:=M) j build) :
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
  obtain ⟨old,scope⟩ := (StockD4NominalSourceLegal.actual ..).mp valid
  obtain ⟨_,live,sorted⟩ := (StockD4SourceLegal.actual ..).mp old
  exact rows j bound p c b l r ⟨parse,tag,live,sorted,scope⟩ hl hr


structure Theory (M : Type) [Ops M] [Model M] : Prop where
  comp : TreeSound (M:=M) 23 make0.out.pr
  ext : TreeSound (M:=M) 24 make1.out.pr
  ind : TreeSound (M:=M) 25 make2.out.pr
  refl : TreeSound (M:=M) 26 make3.out.pr
  subst : TreeSound (M:=M) 27 make4.out.pr
  pa : TreeSound (M:=M) 28 make5.out.pr

theorem theoryRows (h : Theory M) (j : Nat) (lo : 23 ≤ j) (hi : j < 29) :
    ScopedRow (M:=M) j providerBuild := by
  have cases' : j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact provider_row (i:=0) rfl (by decide) h.comp
  · exact provider_row (i:=1) rfl (by decide) h.ext
  · exact provider_row (i:=2) rfl (by decide) h.ind
  · exact provider_row (i:=3) rfl (by decide) h.refl
  · exact provider_row (i:=4) rfl (by decide) h.subst
  · exact provider_row (i:=5) rfl (by decide) h.pa

def build (quant : PR 3) := branchAt 19 firstNineteen (branchAt 23 quant providerBuild)

theorem allRows (quant : PR 3) (q : ∀ j : Nat, 19 ≤ j → j < 23 → ScopedRow (M:=M) j quant)
    (h : Theory M) : Assembly (M:=M) (build quant) := by
  apply assemble
  intro j bound p c b l r src w hl hr
  unfold build
  rw [branch_value _ j _ _ _ _ _ _ _ src.2.1]
  split
  · rename_i low
    exact propositionalRows j low p c b l r src.1 src.2.1 src.2.2.1 hl hr
  · rename_i high
    rw [branch_value _ j _ _ _ _ _ _ _ src.2.1]
    split
    · rename_i low
      exact q j (by omega) low p c b l r src hl hr
    · rename_i top
      exact theoryRows h j (by omega) bound p c b l r src hl hr

theorem descent (quant : PR 3)
    (q : ∀ (N : Type) [Ops N] [Model N], ∀ j : Nat, 19 ≤ j → j < 23 → ScopedRow (M:=N) j quant)
    (h : ∀ (N : Type) [Ops N] [Model N], Theory N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  ⟨Anchored.Run.runtime_derives (machine (build quant))
    (fun N _ _ => laws _ (allRows quant (q N) (h N))),
   Anchored.Run.runtime_order_derives (machine (build quant))
    (fun N _ _ => laws _ (allRows quant (q N) (h N)))⟩

#print axioms allRows
#print axioms descent
end Nominal
end StockSponsor.PRA.Delayed
