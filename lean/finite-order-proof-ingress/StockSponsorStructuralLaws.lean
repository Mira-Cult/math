import StockSponsorTerminalCodes
/-!
**Search terms** · duplicate exact physical slot | original contraction |
ordered occurrence map | unfocus permutation | unary view

The option and equality eliminators generalize the argument of
StockLazyUnifiedRigidStructural.optionOwner and transportOwner from
a proof field to an arbitrary property of the chosen view.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockLazyShellLocal (View sideG sideL sideR seekKid splitFrame)
open StockLazyTerminal (prepare exactRead)
open StockLazyUnifiedPreparation (guardWidth)
open StockLazyUnifiedFront (thinView)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index)
open StockIndexedCutTree.Full.Graft.LazyView (dropSlot)
open StockIndexedCutTree.Full.Graft.LazyStructural
open StockIndexedCutTree.Full.Graft.LazyExchange
open StockLazyStructuralRun (unfocusView focusInput)
open StockIndexedSponsorForkQuotient (listOf routeLength)
open Paths
open Rules

namespace Rules

theorem optionLaw {α β : Type} {Q : β → Prop}
    (o : Option α) (no : o = none → β) (yes : ∀ q, o = some q → β)
    (empty : ∀ he, Q (no he)) (kept : ∀ q he, Q (yes q he)) :
    Q (Option.rec (motive:=fun t => o = t → β) no yes o rfl) := by
  cases o with
  | none => exact empty rfl
  | some q => exact kept q rfl

theorem transportLaw {α β : Type} {Q : β → Prop}
    {base before after : α} (e : before = after)
    (v : base = before → β) (owner : ∀ h, Q (v h)) (w : base = after) :
    Q ((Eq.ndrec (motive:=fun t => base = t → β) v e) w) := by
  cases e
  exact owner w

theorem ctrL_law {p : Pf} (tag : h.source.cursor.proof = .ctrL p) :
    ShiftLaw h .contract (sideG h.source.cursor)
      (contractL h p tag) := by
  have src := h.source.checked
  rw [tag] at src
  cases e : infer h.source.cursor.ctx p with
  | none => simp [infer,e] at src
  | some q =>
    unfold contractL
    apply optionLaw
    · intro wrong
      rw [e] at wrong
      contradiction
    · intro n eq
      have same : n = q := Option.some.inj (eq.symm.trans e)
      subst n
      apply transportLaw
      intro hg
      rcases q with ⟨ant,suc⟩
      cases ant with
      | nil => simp [infer,e] at src
      | cons a tail =>
        cases tail with
        | nil => simp [infer,e] at src
        | cons b rest =>
          by_cases same : a = b
          · subst b
            dsimp only
            erw [dite_eq_left (rfl : a = a)]
            apply shiftFrom_correct
          · simp [infer,e,same] at src

theorem ctrR_law {p : Pf} (tag : h.source.cursor.proof = .ctrR p) :
    ShiftLaw h .contract (sideG h.source.cursor ++ sideL h.source.cursor h.source.header.ant)
      (contractR h p tag) := by
  have src := h.source.checked
  rw [tag] at src
  cases e : infer h.source.cursor.ctx p with
  | none => simp [infer,e] at src
  | some q =>
    unfold contractR
    apply optionLaw
    · intro wrong
      rw [e] at wrong
      contradiction
    · intro n eq
      have same : n = q := Option.some.inj (eq.symm.trans e)
      subst n
      apply transportLaw
      intro hg
      rcases q with ⟨ant,suc⟩
      cases suc with
      | nil => simp [infer,e] at src
      | cons a tail =>
        cases tail with
        | nil => simp [infer,e] at src
        | cons b rest =>
          by_cases same : a = b
          · subst b
            dsimp only
            erw [dite_eq_left (rfl : a = a)]
            have shape : (⟨ant,a::rest⟩ : Seq) = h.source.header := by
              simpa [infer,e] using src
            rw [show h.source.header.ant = ant by rw [← shape]]
            apply shiftFrom_correct
          · simp [infer,e,same] at src


def redirected (δ : Nat → Nat) (c : Ctx) (t : Return) : Plan :=
  thin ((List.range (right0 c t.1 + t.1.suc.length)).map δ) t.2

theorem mapped_slots (m : ThinMap F D) (δ : Nat → Nat)
    (law : ∀ i, i < D.length → parentIndex m i = some (δ i)) :
    routeIndices m = (List.range D.length).map δ := by
  apply List.ext_getElem
  · simp only [routeLength,List.length_map,List.length_range]
  · intro i hl hr
    have g := law i (by rwa [routeLength] at hl)
    rw [listOf,List.getElem?_eq_getElem hl] at g
    rw [List.getElem_map,List.getElem_range]
    exact Option.some.inj g

theorem shifted (m : Shift) (B : Br) (v : View R k F)
    (law : ShiftLaw h m B v) :
    routeIndices v.pull = (List.range v.canonical.length).map (shiftSlot m B.length) := by
  exact mapped_slots _ _ fun i hi => (law.positions i).trans (ite_eq_left hi)

theorem exchanged (b j : Nat) (v : View R k F) (law : Law h v b j) :
    routeIndices v.pull = (List.range v.canonical.length).map (focusAfter b j) := by
  apply mapped_slots
  intro i hi
  let t := v.canonical[i]
  let pick : Read v.canonical t.role t.sign := ⟨i,by rw [List.getElem?_eq_getElem hi]⟩
  exact (readParent_index v.pull pick).trans (congrArg some (law.exactSlot pick))

theorem pull_eq (hk : 1 < k) {p : Pf} (v : View R k F) (δ : Nat → Nat)
    (arr : move h.source.cursor 0 = some (childCursor0 h.source.cursor p))
    (path : v.h.source.path = h.source.path ++ [0])
    (ids : routeIndices v.pull = (List.range v.canonical.length).map δ)
    (pick : originalHead hk h = .rule (thinView v)) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (redirected δ h.source.cursor.ctx) := by
  have own := v.h.source.original
  rw [path,seekKid h.source.original arr] at own
  have seen := (Option.some.inj own).symm
  refine ⟨locate hk v.h,?_,?_⟩
  · simp only [address,locate,seen]
    rfl
  · change write hk (.authored h) =
      redirected δ h.source.cursor.ctx (v.h.source.header,write hk (.authored v.h))
    rw [write_eq,revealHead,pick]
    change thin (routeIndices v.pull) (write hk (.authored v.h)) = _
    rw [ids,origin_width v.h,seen]
    rfl

#print axioms ctrL_law
#print axioms ctrR_law
#print axioms pull_eq
end Rules
end StockSponsor.Static
