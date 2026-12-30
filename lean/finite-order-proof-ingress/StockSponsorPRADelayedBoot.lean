import StockSponsorPRADelayedRules

/-!
**Search terms** · source assembly | object-PRA descent | delayed specialization | original root plan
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
open StockD4SourceLegal (valid)
open StockD4SharedBoot (body body_eq)
open StockModelSourceGrammar (Parsed)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorOriginalImageBase (rootAddress)
open StockModelRootCutBoundary (cfg)
open StockD4RootRoof (named rootM initRoot)
open Aperture.PRA.Object (Derives plain)

def Assembly (build : PR 3) : Prop :=
  ∀ w l r : M, Parsed .proof (Aperture.PRA.F w) → at1 valid w = O →
    previous baseOk w Z l → previous baseOk w O r → wanted baseOk w (at3 build w l r)

theorem root (build : PR 3) (h : Assembly (M := M) build)
    (u : M) (hu : at1 provesPR u = O) :
    wanted baseOk (at1 rootAddress (cfg u)) (at1 (body build) u) := by
  have rows : Local (M := M) valid baseOk build :=
    ⟨StockD4SourceDownEigen.local_down, h⟩
  rw [body_eq]
  apply StockD4CompanionInvariant.root valid baseOk build rows _ _ (StockD4SourceLegal.original_root u hu)
  rw [StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id,fstPair]
  exact ((provesPR_iff u).mp hu).1

theorem named_id (a : RichGentzen.E) : paintEM Z (named a : M) = named a := by
  induction a <;> simp_all only [named,paintEM_p,renLookupM_Z,paintEM_zero,paintEM_succ,
    paintEM_add,paintEM_mul,paintEM_abs,paintEM_bot,paintEM_eq,paintEM_ap,paintEM_neg,
    paintEM_conj,paintEM_all]
  rw [paintEM_rec,fieldM_node1_0]
  simp [lit_eq_iff]

def load (build : PR 3) : PR 1 := pNode2 3 (body build) .zero

theorem load_eval (build : PR 3) (u : M) :
    at1 (load build) u = wrap (at1 (body build) u) Z := by
  unfold at1 load
  rw [pNode2E,Equations.zero]
  rfl

def machine (build : PR 3) : CodeBackend where
  codePlan := price
  codeOk := check
  codeExpand := openPR
  freshOk := freshOkPR
  termOk := termOkPR
  codeSpec := specialize
  initRoot := StockD4RootRoof.initRoot (load build)

theorem ready {x D : M} (ok : at2 check x D = O) :
    Ready (at2 openPR x D) D (at1 price x) := by
  rcases (check_eq ..).mp ok with ⟨w,ρ,rfl,hw,hr,rfl⟩ | ht
  · rw [wrap_price]
    exact ready_wrap hw hr
  · exact tree_ready ht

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

theorem both (build : PR 3)
    (assembly : ∀ (N : Type) [Ops N] [Model N], Assembly (M := N) build) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  ⟨Anchored.Run.runtime_derives (machine build) (fun N _ _ => laws build (assembly N)),
   Anchored.Run.runtime_order_derives (machine build) (fun N _ _ => laws build (assembly N))⟩

end StockSponsor.PRA.Delayed
#print axioms StockSponsor.PRA.Delayed.root
#print axioms StockSponsor.PRA.Delayed.laws
#print axioms StockSponsor.PRA.Delayed.both
