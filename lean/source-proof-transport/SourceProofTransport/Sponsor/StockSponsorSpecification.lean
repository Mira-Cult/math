import SourceProofTransport.Sponsor.StockSponsorIdentity

/-!
**Search terms** · Comp canonical specification | numerical certificate generator |
finite-order comprehension | witness beta pair | genuine old material

This is the exact cert method of StockCompCanonicalDirect.prepareRequest.
No well-formedness or success premise is needed to produce these words.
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

def Rep.StockCanonicalSpec_impContext {a : X → E} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCanonicalSpec.impContext (a x) (b x) (c x)) := by
  simp only [StockCanonicalSpec.impContext]
  assemble_words

def Rep.StockCanonicalSpec_impF {a : X → E} {b : X → E} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCanonicalSpec.impF (a x) (b x) (c x)) := by
  simp only [StockCanonicalSpec.impF]
  assemble_words

def Rep.StockCanonicalSpec_witness {a : X → Nat} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCanonicalSpec.witness (a x) (b x) (c x)) := by
  simp only [StockCanonicalSpec.witness]
  assemble_words

def Rep.StockCanonicalSpec_specBody {a : X → E} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCanonicalSpec.specBody (a x) (b x) (c x)) := by
  simp only [StockCanonicalSpec.specBody]
  assemble_words

def Rep.StockCanonicalSpec_canonicalSpec {a : X → Nat} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockCanonicalSpec.canonicalSpec (a x) (b x) (c x)) := by
  simp only [StockCanonicalSpec.canonicalSpec]
  assemble_words

def Rep.StockCanonicalSpec_outCore {a : X → Nat} {b : X → E} {c : X → E} {d : X → E} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => StockCanonicalSpec.outCore (a x) (b x) (c x) (d x) (e x)) := by
  simp only [StockCanonicalSpec.outCore]
  assemble_words

def Rep.StockCanonicalSpec_inCore {a : X → Nat} {b : X → E} {c : X → E} {d : X → E} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => StockCanonicalSpec.inCore (a x) (b x) (c x) (d x) (e x)) := by
  simp only [StockCanonicalSpec.inCore]
  assemble_words

def Rep.StockCanonicalSpec_specAt {a : X → E} {b : X → E} {c : X → E} {d : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCanonicalSpec.specAt (a x) (b x) (c x) (d x)) := by
  simp only [StockCanonicalSpec.specAt]
  assemble_words

def Rep.StockCanonicalSpec_specCore {a : X → Nat} {b : X → E} {c : X → E} {d : X → E} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => StockCanonicalSpec.specCore (a x) (b x) (c x) (d x) (e x)) := by
  simp only [StockCanonicalSpec.specCore]
  assemble_words

def Rep.StockCanonicalSpec_buildCanonicalSpec {a : X → Nat} {b : X → E} {c : X → E} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockCanonicalSpec.buildCanonicalSpec (a x) (b x) (c x) (d x)) := by
  simp only [StockCanonicalSpec.buildCanonicalSpec]
  assemble_words


def certData (x : Nat × E × E × Br) :=
  StockCanonicalSpec.buildCanonicalSpec x.1 x.2.1 x.2.2.1 x.2.2.2

def certTerm : Rep code certData := by
  have h := Rep.ofInput (id : Nat × E × E × Br → Nat × E × E × Br)
  exact h.first.StockCanonicalSpec_buildCanonicalSpec h.second.first h.second.second.first
    h.second.second.second

def certPR : PR 1 := certTerm.out.pr

theorem cert_exact (s : Nat) (g a : E) (C : Br) :
    unary certPR (code (s,g,a,C)) = treeCode (StockCanonicalSpec.buildCanonicalSpec s g a C) :=
  certTerm.out.run (s,g,a,C)

#print axioms certPR
#print axioms cert_exact

end StockSponsor.Static
