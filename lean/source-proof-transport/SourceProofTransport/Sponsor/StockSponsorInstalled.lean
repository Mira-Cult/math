import SourceProofTransport.Sponsor.StockSponsorLiteralPR
import SourceProofTransport.Source.StockRetainedAudit
/-!
**Search terms** · exact projection of every installed material |
successful retained tree | ordered bracket | plan before audit |
cast invariance | StockPreparedReady.prepareStart

The output equality uses the audited historical tree, including the
exact ordinary selector and the proof machine's cast across the
selected finite-order context. The source supplies existence for all
six kinds without an input tree or an additional audit premise.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

theorem cast_literal {k j : Nat} (e : j = k) (p : ITree j F) :
    literal (Eq.mp (congrArg (fun n => StockReadyAll.SourceTree n F) e) p) = literal p := by
  cases e
  rfl

theorem installed_eq {site : List Nat} {s : Sealed R site} {K : Kit} {p : Tree}
    (roof : rows F = s.request.target)
    (sel : construct s K = some ⟨s.request,embed p⟩)
    (i : Installed s K F) (eq : prepareStart s K F roof = some i) :
    literal i.machine.typed = fromTree p (rows F) := by
  unfold prepareStart at eq
  split at eq
  · contradiction
  · rename_i y taken
    have same := Option.some.inj (taken.symm.trans sel)
    subst y
    split at eq
    · cases Option.some.inj eq
      exact literal_eq ..
    · contradiction

theorem material_literal (hk : 1 < k) (l : Leaf h) (p : Tree)
    (sel : constructRetained l.seal = some ⟨l.seal.request,embed p⟩) :
    literal (material hk l) = fromTree p (rows F) := by
  rw [constructExact] at sel
  unfold material
  erw [cast_literal l.exactHeight]
  exact installed_eq l.exactRoof sel _ (Option.some_get (install_total hk l)).symm

theorem actual_material (hk : 1 < k) (l : Leaf h) :
    ∃ p : Tree, constructRetained l.seal = some ⟨l.seal.request,embed p⟩ ∧
      p.audit k (rows F) = true ∧ literal (material hk l) = fromTree p (rows F) := by
  obtain ⟨p,hp,ok⟩ := StockRetainedTheory.auditRetained l.seal
    (show 1 < l.request.context.length by rw [l.exactHeight]; exact hk)
  exact ⟨p,hp,by rw [← l.exactHeight,l.exactRoof]; exact ok,material_literal hk l p hp⟩

#print axioms actual_material
end StockSponsor.Static
