import SourceProofTransport.Sponsor.StockSponsorPacking
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug
import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceArena
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPaintRows
/-!
**Search terms** · sealed syntax | exact proof tree constructors |
retained payload | termWord | Line certificate | original guarded source

Use the existing term and sign codes. A Tree has the tags of its public
constructors and the unabridged ordered arguments. In particular an
arithmetic line retains both terms of each hypothesis.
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

def args0 (t : Nat) : Calc u (fun _ => nodeCode t []) :=
  ((K t).zip (K 0)).succ

def args1 (t : Nat) {a : X → Nat}
    (ha : Calc u a) : Calc u (fun x => nodeCode t [a x]) :=
  ((K t).zip (ha.zip (K 0)).succ).succ

def args2 (t : Nat) {a b : X → Nat}
    (ha : Calc u a) (hb : Calc u b) : Calc u (fun x => nodeCode t [a x,b x]) :=
  ((K t).zip (ha.zip (hb.zip (K 0)).succ).succ).succ

def args3 (t : Nat) {a b c : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) : Calc u (fun x => nodeCode t [a x,b x,c x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (K 0)).succ).succ).succ).succ

def args4 (t : Nat) {a b c d : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) : Calc u (fun x => nodeCode t [a x,b x,c x,d x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (hd.zip (K 0)).succ).succ).succ).succ).succ

def args5 (t : Nat) {a b c d e : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) (he : Calc u e) : Calc u (fun x => nodeCode t [a x,b x,c x,d x,e x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (hd.zip (he.zip (K 0)).succ).succ).succ).succ).succ).succ

def args6 (t : Nat) {a b c d e f : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) (he : Calc u e) (hf : Calc u f) : Calc u (fun x => nodeCode t [a x,b x,c x,d x,e x,f x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (hd.zip (he.zip (hf.zip (K 0)).succ).succ).succ).succ).succ).succ).succ

def args7 (t : Nat) {a b c d e f g : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) (he : Calc u e) (hf : Calc u f) (hg : Calc u g) : Calc u (fun x => nodeCode t [a x,b x,c x,d x,e x,f x,g x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (hd.zip (he.zip (hf.zip (hg.zip (K 0)).succ).succ).succ).succ).succ).succ).succ).succ

def args8 (t : Nat) {a b c d e f g h : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) (he : Calc u e) (hf : Calc u f) (hg : Calc u g) (hh : Calc u h) : Calc u (fun x => nodeCode t [a x,b x,c x,d x,e x,f x,g x,h x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (hd.zip (he.zip (hf.zip (hg.zip (hh.zip (K 0)).succ).succ).succ).succ).succ).succ).succ).succ).succ

def args9 (t : Nat) {a b c d e f g h i : X → Nat}
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) (he : Calc u e) (hf : Calc u f) (hg : Calc u g) (hh : Calc u h) (hi : Calc u i) : Calc u (fun x => nodeCode t [a x,b x,c x,d x,e x,f x,g x,h x,i x]) :=
  ((K t).zip (ha.zip (hb.zip (hc.zip (hd.zip (he.zip (hf.zip (hg.zip (hh.zip (hi.zip (K 0)).succ).succ).succ).succ).succ).succ).succ).succ).succ).succ

instance : Pack E := ⟨termWord⟩
instance : Pack Signed := ⟨signWord⟩
instance : Pack SortTy := ⟨SortTy.level⟩

def Rep.E_p {a : X → Nat} {b : X → Nat}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.p (a x) (b x)) :=
  ⟨args2 0 ha.out hb.out⟩

def Rep.E_slot {a : X → Nat}
    (ha : Rep u a) : Rep u (fun x => E.slot (a x)) :=
  ⟨args1 1 ha.out⟩

def Rep.E_zero : Rep u (fun _ => E.zero) :=
  ⟨args0 2⟩

def Rep.E_succ {a : X → E}
    (ha : Rep u a) : Rep u (fun x => E.succ (a x)) :=
  ⟨args1 3 ha.out⟩

def Rep.E_add {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.add (a x) (b x)) :=
  ⟨args2 4 ha.out hb.out⟩

def Rep.E_mul {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.mul (a x) (b x)) :=
  ⟨args2 5 ha.out hb.out⟩

def Rep.E_abs {a : X → Nat} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.abs (a x) (b x)) :=
  ⟨args2 6 ha.out hb.out⟩

def Rep.E_bot : Rep u (fun _ => E.bot) :=
  ⟨args0 7⟩

def Rep.E_eq {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.eq (a x) (b x)) :=
  ⟨args2 8 ha.out hb.out⟩

def Rep.E_ap {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.ap (a x) (b x)) :=
  ⟨args2 9 ha.out hb.out⟩

def Rep.E_neg {a : X → E}
    (ha : Rep u a) : Rep u (fun x => E.neg (a x)) :=
  ⟨args1 10 ha.out⟩

def Rep.E_conj {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.conj (a x) (b x)) :=
  ⟨args2 11 ha.out hb.out⟩

def Rep.E_all {a : X → Nat} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => E.all (a x) (b x)) :=
  ⟨args2 12 ha.out hb.out⟩

def Rep.Signed_pos {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Signed.pos (a x)) :=
  ⟨args1 17 ha.out⟩

def Rep.Signed_neg {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Signed.neg (a x)) :=
  ⟨args1 18 ha.out⟩

def lineCode : Line → Nat
  | .hyp a b => nodeCode 0 [code a,code b]
  | .refl a => nodeCode 1 [code a]
  | .sym a => nodeCode 2 [lineCode a]
  | .trans a b => nodeCode 3 [lineCode a,lineCode b]
  | .succ a => nodeCode 4 [lineCode a]
  | .add a b => nodeCode 5 [lineCode a,lineCode b]
  | .mul a b => nodeCode 6 [lineCode a,lineCode b]
  | .inj a b c => nodeCode 7 [code a,code b,lineCode c]
  | .addZ a => nodeCode 8 [code a]
  | .addS a b => nodeCode 9 [code a,code b]
  | .mulZ a => nodeCode 10 [code a]
  | .mulS a b => nodeCode 11 [code a,code b]

instance : Pack Line := ⟨lineCode⟩

def Rep.Line_hyp {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Line.hyp (a x) (b x)) :=
  ⟨args2 0 ha.out hb.out⟩

def Rep.Line_refl {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Line.refl (a x)) :=
  ⟨args1 1 ha.out⟩

def Rep.Line_sym {a : X → Line}
    (ha : Rep u a) : Rep u (fun x => Line.sym (a x)) :=
  ⟨args1 2 ha.out⟩

def Rep.Line_trans {a : X → Line} {b : X → Line}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Line.trans (a x) (b x)) :=
  ⟨args2 3 ha.out hb.out⟩

def Rep.Line_succ {a : X → Line}
    (ha : Rep u a) : Rep u (fun x => Line.succ (a x)) :=
  ⟨args1 4 ha.out⟩

def Rep.Line_add {a : X → Line} {b : X → Line}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Line.add (a x) (b x)) :=
  ⟨args2 5 ha.out hb.out⟩

def Rep.Line_mul {a : X → Line} {b : X → Line}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Line.mul (a x) (b x)) :=
  ⟨args2 6 ha.out hb.out⟩

def Rep.Line_inj {a : X → E} {b : X → E} {c : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Line.inj (a x) (b x) (c x)) :=
  ⟨args3 7 ha.out hb.out hc.out⟩

def Rep.Line_addZ {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Line.addZ (a x)) :=
  ⟨args1 8 ha.out⟩

def Rep.Line_addS {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Line.addS (a x) (b x)) :=
  ⟨args2 9 ha.out hb.out⟩

def Rep.Line_mulZ {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Line.mulZ (a x)) :=
  ⟨args1 10 ha.out⟩

def Rep.Line_mulS {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Line.mulS (a x) (b x)) :=
  ⟨args2 11 ha.out hb.out⟩

def treeCode : Tree → Nat
  | .bot => nodeCode 0 []
  | .clash a b => nodeCode 1 [code a,code b]
  | .clashE a => nodeCode 2 [code a]
  | .impossible a b => nodeCode 3 [code a,code b]
  | .notT a b => nodeCode 4 [code a,treeCode b]
  | .notF a b => nodeCode 5 [code a,treeCode b]
  | .andT a b c => nodeCode 6 [code a,code b,treeCode c]
  | .andF a b c d => nodeCode 7 [code a,code b,treeCode c,treeCode d]
  | .allT a b c d => nodeCode 8 [code a,code b,code c,treeCode d]
  | .fresh a b c d => nodeCode 9 [code a,code b,code c,treeCode d]
  | .betaT a b c d => nodeCode 10 [code a,code b,code c,treeCode d]
  | .betaF a b c d => nodeCode 11 [code a,code b,code c,treeCode d]

instance : Pack Tree := ⟨treeCode⟩

def Rep.Tree_bot : Rep u (fun _ => Tree.bot) :=
  ⟨args0 0⟩

def Rep.Tree_clash {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Tree.clash (a x) (b x)) :=
  ⟨args2 1 ha.out hb.out⟩

def Rep.Tree_clashE {a : X → Line}
    (ha : Rep u a) : Rep u (fun x => Tree.clashE (a x)) :=
  ⟨args1 2 ha.out⟩

def Rep.Tree_impossible {a : X → E} {b : X → Line}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Tree.impossible (a x) (b x)) :=
  ⟨args2 3 ha.out hb.out⟩

def Rep.Tree_notT {a : X → E} {b : X → Tree}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Tree.notT (a x) (b x)) :=
  ⟨args2 4 ha.out hb.out⟩

def Rep.Tree_notF {a : X → E} {b : X → Tree}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Tree.notF (a x) (b x)) :=
  ⟨args2 5 ha.out hb.out⟩

def Rep.Tree_andT {a : X → E} {b : X → E} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Tree.andT (a x) (b x) (c x)) :=
  ⟨args3 6 ha.out hb.out hc.out⟩

def Rep.Tree_andF {a : X → E} {b : X → E} {c : X → Tree} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) : Rep u (fun x => Tree.andF (a x) (b x) (c x) (d x)) :=
  ⟨args4 7 ha.out hb.out hc.out hd.out⟩

def Rep.Tree_allT {a : X → Nat} {b : X → E} {c : X → E} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) : Rep u (fun x => Tree.allT (a x) (b x) (c x) (d x)) :=
  ⟨args4 8 ha.out hb.out hc.out hd.out⟩

def Rep.Tree_fresh {a : X → Nat} {b : X → E} {c : X → Nat} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) : Rep u (fun x => Tree.fresh (a x) (b x) (c x) (d x)) :=
  ⟨args4 9 ha.out hb.out hc.out hd.out⟩

def Rep.Tree_betaT {a : X → Nat} {b : X → E} {c : X → E} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) : Rep u (fun x => Tree.betaT (a x) (b x) (c x) (d x)) :=
  ⟨args4 10 ha.out hb.out hc.out hd.out⟩

def Rep.Tree_betaF {a : X → Nat} {b : X → E} {c : X → E} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) : Rep u (fun x => Tree.betaF (a x) (b x) (c x) (d x)) :=
  ⟨args4 11 ha.out hb.out hc.out hd.out⟩

def Rep.E_plug {a b : X → E} {n : X → Nat} (ha : Rep u a) (hn : Rep u n)
    (hb : Rep u b) : Rep u (fun x => E.plug (a x) (n x) (b x)) :=
  ⟨(hb.out.zip hn.nat).combine ha.out StockIndexedUnifiedPRRawPlug.plugPR
    (fun _ => StockIndexedUnifiedPRRawPlug.plugFromWord _ _ _)⟩

def Rep.E_roof {a : X → E} (ha : Rep u a) : Rep u (fun x => (a x).roof) :=
  fromCalc (ha.out.map StockIndexedUnifiedPRRawPaintRows.roofPR
    (fun _ => StockIndexedUnifiedPRRawPaintRows.roofExact _))

def Rep.level {a : X → SortTy} (h : Rep u a) : Rep u (fun x => (a x).level) :=
  fromCalc h.out

def Rep.sortNat : Rep u (fun _ => SortTy.nat) := ⟨Static.K 0⟩
def Rep.sortSet {a : X → SortTy} (h : Rep u a) : Rep u (fun x => (a x).set) := ⟨h.out.succ⟩

#print axioms Rep.Tree_andF
#print axioms Rep.E_plug

end StockSponsor.Static
