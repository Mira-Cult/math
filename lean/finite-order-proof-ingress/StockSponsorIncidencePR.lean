import StockSponsorIncidence
/-!
**Search terms** · numerical ordered incidence | arbitrary scoped guards |
allR and exL positional guard insertion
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

open StockLogicalBase (Side physical older keepL keepR)
open StockLogicalInput23 (GuardKey GuardOrigin GuardRoute guardKeys keyIndex oldGuards openedGuards ScopeArc)
open StockCanonicalArc (Wanted incidence guardIndex formIndex)

open Paths

def Rep.GuardKey_sort {q : X → GuardKey} (p : Rep u q) : Rep u (fun x => (q x).sort) :=
  (show Rep u (fun x => ((q x).sort,(q x).index)) from ⟨p.out⟩).first

def Rep.GuardKey_index {q : X → GuardKey} (p : Rep u q) : Rep u (fun x => (q x).index) :=
  (show Rep u (fun x => ((q x).sort,(q x).index)) from ⟨p.out⟩).second

def Rep.HAppend_hAppend [Pack A] {l m : X → List A} (p : Rep u l) (q : Rep u m) :
    Rep u (fun x => l x ++ m x) := p.append q

def Rep.Paths_left0 {c : X → Ctx} (z : Rep u c) : Rep u (fun x => left0 (c x)) :=
  ((Rep.Scope_header Rep.nil z).length).change
    (fun _ => StockLazyUnifiedPreparation.guardWidth _ _)

def Rep.Paths_right0 {a : X → Ctx} {b : X → Seq}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Paths.right0 (a x) (b x)) := by
  exact ha.Paths_left0.sum hb.Seq_ant.length

def Rep.Paths_openIndex {a : X → Ctx} {b : X → Nat} {c : X → SortTy} {d : X → Nat} {e : X → GuardKey}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Paths.openIndex (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Paths.openIndex]
  apply Rep.ifSort
  all_goals first | apply Rep.ifNat | skip
  all_goals assemble_words

def Rep.Paths_guardsAt {c : X → Ctx} (z : Rep u c) (n : Rep u v) :
    Rep u (fun x => guardsAt (c x) (v x)) :=
  Rep.tabulate _ z.StockLogicalInput23_guardKeys ((n.param GuardKey).sum
    ((Rep.item u).Port_coord (z.StockLogicalInput23_guardKeys.param GuardKey)))

def Rep.Paths_freshAt {c : X → Ctx} {s : X → SortTy} (z : Rep u c) (n : Rep u v)
    (t : Rep u s) (i : Rep u w) : Rep u (fun x => freshAt (c x) (v x) (s x) (w x)) :=
  Rep.tabulate _ (z.Ctx_push t).StockLogicalInput23_guardKeys
    ((z.param GuardKey).Paths_openIndex (n.param _) (t.param _) (i.param _) (Rep.item u))

def Rep.Paths_stretch {t : X → Nat} (n : Rep u v) (i : Rep u w) (l : Rep u t) :
    Rep u (fun x => stretch (v x) (w x) (t x)) :=
  Rep.tabulate _ l.List_range ((n.param Nat).sum ((i.param Nat).sum (Rep.item u)))

def Rep.Paths_onLeft {a : X → Ctx} {b : X → Nat} {c : X → Nat} {d : X → Nat}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Paths.onLeft (a x) (b x) (c x) (d x)) := by
  simp only [Paths.onLeft]
  assemble_words

def Rep.Paths_onRight {a : X → Ctx} {b : X → Seq} {c : X → Nat} {d : X → Nat} {e : X → Nat}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Paths.onRight (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Paths.onRight]
  assemble_words

#print axioms Rep.Paths_freshAt
end StockSponsor.Static
