import SourceProofTransport.Sponsor.StockSponsorRoster
/-!
**Search terms** · primitive recursive open Plan constructors |
source plan template | exact Number.plan representation |
reserve invocation | ordered aliases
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

instance : Pack Arg := ⟨Number.arg⟩
instance : Pack Plan := ⟨Number.plan⟩
def Rep.Arg_slot {a : X → Nat}
    (ha : Rep u a) : Rep u (fun x => Arg.slot (a x)) :=
  ⟨args1 0 ha.out⟩

def Rep.Arg_unit : Rep u (fun _ => Arg.unit) :=
  ⟨args0 1⟩

def Rep.Arg_pair {a : X → Arg} {b : X → Arg}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Arg.pair (a x) (b x)) :=
  ⟨args2 2 ha.out hb.out⟩

def Rep.Arg_fn {a : X → Plan}
    (ha : Rep u a) : Rep u (fun x => Arg.fn (a x)) :=
  ⟨args1 3 ha.out⟩

def Rep.Arg_one {a : X → Plan} {b : X → Arg}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Arg.one (a x) (b x)) :=
  ⟨args2 4 ha.out hb.out⟩

def Rep.Arg_two {a : X → Plan} {b : X → Arg} {c : X → Arg}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Arg.two (a x) (b x) (c x)) :=
  ⟨args3 5 ha.out hb.out hc.out⟩

def Rep.Plan_stop : Rep u (fun _ => Plan.stop) :=
  ⟨args0 6⟩

def Rep.Plan_reserve {a : X → Plan}
    (ha : Rep u a) : Rep u (fun x => Plan.reserve (a x)) :=
  ⟨args1 7 ha.out⟩

def Rep.Plan_both {a : X → Bool} {b : X → Plan} {c : X → Plan}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Plan.both (a x) (b x) (c x)) :=
  ⟨args3 8 ha.out hb.out hc.out⟩

def Rep.Plan_use {a : X → Arg} {b : X → Arg}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Plan.use (a x) (b x)) :=
  ⟨args2 9 ha.out hb.out⟩

def Rep.Plan_push {a : X → Arg} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Plan.push (a x) (b x)) :=
  ⟨args2 10 ha.out hb.out⟩

def Rep.Plan_route {a : X → List Nat} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Plan.route (a x) (b x)) :=
  ⟨args2 11 (ha.out.change fun _ => ns_eq _) hb.out⟩

def Rep.Plan_split {a : X → Plan}
    (ha : Rep u a) : Rep u (fun x => Plan.split (a x)) :=
  ⟨args1 12 ha.out⟩

def Rep.StockSponsor_send
     :
    Rep u (fun _ => StockSponsor.send) := by
  simp only [StockSponsor.send]
  assemble_words

def Rep.StockSponsor_take
     :
    Rep u (fun _ => StockSponsor.take) := by
  simp only [StockSponsor.take]
  assemble_words

def Rep.StockSponsor_give {a : X → Arg}
    (ha : Rep u a) :
    Rep u (fun x => StockSponsor.give (a x)) := by
  simp only [StockSponsor.give]
  assemble_words

def Rep.StockSponsor_denyOut
     :
    Rep u (fun _ => StockSponsor.denyOut) := by
  simp only [StockSponsor.denyOut]
  assemble_words

def Rep.StockSponsor_affirmOut
     :
    Rep u (fun _ => StockSponsor.affirmOut) := by
  simp only [StockSponsor.affirmOut]
  assemble_words

def Rep.StockSponsor_selectBody
     :
    Rep u (fun _ => StockSponsor.selectBody) := by
  simp only [StockSponsor.selectBody]
  assemble_words

def Rep.StockSponsor_passLine
     :
    Rep u (fun _ => StockSponsor.passLine) := by
  simp only [StockSponsor.passLine]
  assemble_words

def Rep.StockSponsor_useLine
     :
    Rep u (fun _ => StockSponsor.useLine) := by
  simp only [StockSponsor.useLine]
  assemble_words

def Rep.StockSponsor_thin {a : X → List Nat} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockSponsor.thin (a x) (b x)) := by
  simp only [StockSponsor.thin]
  assemble_words

def Rep.StockSponsor_cut {a : X → Plan} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockSponsor.cut (a x) (b x)) := by
  simp only [StockSponsor.cut]
  assemble_words

def Rep.StockSponsor_splitAt {a : X → Nat} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockSponsor.splitAt (a x) (b x)) := by
  simp only [StockSponsor.splitAt]
  assemble_words

def Rep.StockSponsor_offer {a : X → Nat} {b : X → Plan} {c : X → Plan}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockSponsor.offer (a x) (b x) (c x)) := by
  simp only [StockSponsor.offer]
  assemble_words

def Rep.StockSponsor_family {a : X → Nat} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockSponsor.family (a x) (b x)) := by
  simp only [StockSponsor.family]
  assemble_words

def Rep.StockSponsor_extend {a : X → Nat} {b : X → Plan} {c : X → Plan}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockSponsor.extend (a x) (b x) (c x)) := by
  simp only [StockSponsor.extend]
  assemble_words

def Rep.StockSponsor_aliasAt {a : X → Nat} {b : X → Plan}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockSponsor.aliasAt (a x) (b x)) := by
  simp only [StockSponsor.aliasAt]
  assemble_words

def Rep.StockSponsor_haltAt {a : X → Nat}
    (ha : Rep u a) :
    Rep u (fun x => StockSponsor.haltAt (a x)) := by
  simp only [StockSponsor.haltAt]
  assemble_words

def Rep.StockSponsor_link {a : X → Nat} {b : X → Nat}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockSponsor.link (a x) (b x)) := by
  simp only [StockSponsor.link]
  assemble_words

#print axioms Rep.StockSponsor_offer
#print axioms Rep.StockSponsor_thin
end StockSponsor.Static
