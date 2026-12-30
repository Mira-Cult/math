import StockSponsorLogical
/-!
**Search terms** · PR price equations | seven unary logical rules |
original inference at ordered child indices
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

open Rules

def Rep.Rules_same {a : X → Setting} {b : X → Pf}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.same (a x) (b x)) := by
  simp only [Rules.same]
  assemble_words

def Rep.Rules_negL {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.negL (a x) (b x)) := by
  simp only [Rules.negL]
  assemble_words

def Rep.Rules_negR {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.negR (a x) (b x)) := by
  simp only [Rules.negR]
  assemble_words

def Rep.Rules_andL1 {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.andL1 (a x) (b x)) := by
  simp only [Rules.andL1]
  assemble_words

def Rep.Rules_andL2 {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.andL2 (a x) (b x)) := by
  simp only [Rules.andL2]
  assemble_words

def Rep.Rules_impR {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.impR (a x) (b x)) := by
  simp only [Rules.impR]
  assemble_words

def Rep.Rules_orR1 {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.orR1 (a x) (b x)) := by
  simp only [Rules.orR1]
  assemble_words

def Rep.Rules_orR2 {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.orR2 (a x) (b x)) := by
  simp only [Rules.orR2]
  assemble_words

#print axioms Rep.Rules_impR
end StockSponsor.Static
