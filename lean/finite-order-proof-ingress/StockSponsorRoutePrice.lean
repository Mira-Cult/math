import StockSponsorItinera
/-!
**Search terms** · selected recipe exact source descendants | reservation per fork |
authored branch pricing | guard sibling | movement under original binders

Recover the exact suspended views from success of the *selected* recipe.
This also recovers the fresh-name extension from the actual source path.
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

namespace Paths
open StockCanonicalArc (Op Hop Wanted)
open StockLazyLogicalPlan (Walk PaidHop SealedHead Route Children makeRows recipeChoices)
open StockLazyUnifiedFront (Sleeve sleeve principalSlot merge joinFork fromPlan generatedHead selectPlan)
open StockLazyUnifiedFront.ScopeCredit (sleeveOp sleeve_principal_slot actual_sleeve_op)
open StockLazyUnifiedFront renaming unary → generate
variable {site : Site} {n : Nat} {ls rs : List Hop}


open StockLazyUnifiedFront (requiresRecipe authoredCompiled routeNoTerminal routeNoLeaf Guard)

theorem chosen (hk : 1 < k) (u : Handle R k F)
    (rule : requiresRecipe u.source.cursor.proof = true) :
    ∃ (b : SealedHead R k F u) (t : Code R k F), fromPlan b = some t ∧
      write hk (.authored u) = write hk t := by
  have ok := authoredCompiled hk u
  have eq : originalHead hk u = (selectPlan u).getD (.uncompiled u (.named F)) := by
    have noT := routeNoTerminal u rule
    have noL := routeNoLeaf u rule
    unfold originalHead
    split <;> simp_all [requiresRecipe]
    cases selectPlan u <;> rfl
  rw [eq] at ok
  cases e : selectPlan u with
  | none => rw [e] at ok; exact False.elim ok
  | some hd =>
    rw [e] at eq
    unfold selectPlan at e
    obtain ⟨b,_,res⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨t,w,h⟩ := Option.bind_eq_some_iff.mp res
    refine ⟨b,t,w,?_⟩
    have J : revealHead hk t = hd := by
      cases t <;> first | contradiction | (cases h; rfl)
    rw [write_eq,write_eq hk t,J]
    exact congrArg (head hk (write hk)) eq

theorem moved {s : Site} {a : Nat} {l v : Cursor}
    (first : seek R s = some l) (last : seek R (s ++ [a]) = some v) : move l a = some v := by
  unfold seek at first last
  cases e : infer R.context R.original with
  | none => simp [e] at first
  | some q =>
    rw [e] at first last
    let start : Cursor := ⟨R.context,[],[],R.original,[]⟩
    change List.foldlM move start s = some l at first
    change List.foldlM move start (s ++ [a]) = some v at last
    rw [List.foldlM_append,first] at last
    simpa [List.foldlM] using last

theorem arrived {W : Wanted} (d : Route R k F h W) :
    moveWith (fun _ => some h.source.header) h.source.cursor W.arc.formArc.arm =
      some d.view.h.source.cursor := by
  have last := d.view.h.source.original
  rw [d.arrived] at last
  simpa only [move,h.source.checked] using moved h.source.original last

theorem one_route (hk : 1 < k) {W : Wanted} (route : requiresRecipe h.source.cursor.proof = true)
    (found : recipeChoices h.source.cursor h.source.path = some ([W],none)) :
    ∃ d : Route R k F h W, write hk (.authored h) =
      nest W.reads (thin (routeIndices d.view.pull) (write hk (.authored d.view.h))) := by
  obtain ⟨b,t,m,cost⟩ := chosen hk h route
  have e := Option.some.inj (b.actual.symm.trans found)
  obtain ⟨d,walk⟩ := StockLazyUnifiedFront.ScopeCredit.fromPlan_eigen_exact_route b W
    (congrArg Prod.fst e) (congrArg Prod.snd e) _ m
  exact ⟨d,cost.trans (unary_eq hk d.trace _ walk)⟩

theorem pair_route (hk : 1 < k) {W V : Wanted} (route : requiresRecipe h.source.cursor.proof = true)
    (found : recipeChoices h.source.cursor h.source.path = some ([W,V],none)) :
    ∃ (l : Route R k F h W) (r : Route R k F h V), write hk (.authored h) =
      share W.reads V.reads
        (thin (routeIndices l.view.pull) (write hk (.authored l.view.h)))
        (thin (routeIndices r.view.pull) (write hk (.authored r.view.h))) := by
  obtain ⟨⟨arcs,g,actual,roster⟩,t,m,cost⟩ := chosen hk h route
  have shape : arcs = [W,V] := congrArg Prod.fst (Option.some.inj (actual.symm.trans found))
  subst arcs
  cases roster with | cons l rest =>
  cases rest with | cons r rest =>
  cases rest
  simp only [fromPlan,Children.choose,List.length_cons,List.length_nil,Option.bind_eq_bind,
    Option.bind_some] at m
  exact ⟨l,r,cost.trans (merge_eq hk l.trace r.trace (.view l.view) (.view r.view) m)⟩

open StockLazyLogicalPlan (GuardAperture guardSteps)

theorem steps {b : SealedHead R k F h} {g : GuardAperture R k F h b} {W : Wanted}
    (a : b.arcs = [W]) (hg : b.guardAperture = some g) :
    guardSteps W.reads = some g.steps := by
  unfold SealedHead.guardAperture at hg
  split at hg
  · contradiction
  rw [a] at hg
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hg
  obtain ⟨_,e,⟨_,_⟩,_,eq⟩ := hg
  split at eq
  · cases eq; exact e
  · contradiction

theorem witness_route (hk : 1 < k) {W : Wanted} {z : StockLogicalInput23.GuardRequest}
    (route : requiresRecipe h.source.cursor.proof = true)
    (found : recipeChoices h.source.cursor h.source.path = some ([W],some z)) :
    ∃ (d : Route R k F h W) (hs : List Hop), guardSteps W.reads = some hs ∧
      write hk (.authored h) =
        share hs W.reads (.reserve (Port.request z))
          (thin (routeIndices d.view.pull) (write hk (.authored d.view.h))) := by
  obtain ⟨b,t,m,cost⟩ := chosen hk h route
  have e := Option.some.inj (b.actual.symm.trans found)
  have arcs : b.arcs = [W] := congrArg Prod.fst e
  have guard : b.guard = some z := congrArg Prod.snd e
  obtain ⟨d,g,owner,walk⟩ := StockLazyUnifiedFront.ScopeCredit.fromPlan_witness_exact_route b W arcs z guard _ m
  let p : Guard R k g.D := ⟨_,h,b,g,rfl⟩
  refine ⟨d,g.steps,steps arcs owner,?_⟩
  rw [cost,merge_eq hk g.actual d.trace (.guard p) (.view d.view) walk]
  have line : write hk (.guard p) = .reserve (Port.request z) := by
    change Plan.reserve (literal (guardBody hk p).body) = _
    rw [Port.selected]
    exact congrArg (fun a => Plan.reserve (Port.request a))
      (Option.some.inj (g.original.symm.trans guard))
  rw [line]
  rfl

#print axioms witness_route
#print axioms pair_route
end Paths
end StockSponsor.Static
