import SourceProofTransport.Sponsor.StockSponsorDescRec
/-!
**Search terms** · Nat exposure | finite transitivity continuation |
old and authored number support | relational membership |
primitive recursive image of actual Nat proofs

Exposure has an output computable before the continuation. Its constructor
list is in execution order. Its signed prefix is in reverse block order,
since each newly exposed relation prepends to the current bracket.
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

open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
open StockSealedRelationTermSelf (Desc NatTerm Mode Request Sketch NumSupport NatView)
open StockScopedLinkedNumber (Basis Layout prepareNumber)
open Numerals (Term)

open Relate

namespace Relate

abbrev Aid := E × Line × Option Term
abbrev View := Aid × Aid × Line
abbrev Exposure := Piece × View

def old (x : E) (d : Line) : Aid := (x,d,none)
def held (t : Term) : Aid := (t.value,.refl t.value,some t)
def alone (p : Aid) : Exposure := (([],[]),p,p,.refl p.1)

def exposed (legacy : Bool) (x y : E) : Exposure :=
  let X := E.number x
  let Y := E.number y
  let e := E.eq x y
  let r := if legacy then old x (.hyp x y) else old y (.refl y)
  (([.andT X (.conj Y e),.andT Y e],[pos Y,pos e,pos X,pos (.conj Y e)]),
    old x (.refl x),r,.hyp x y)
def tied (x y : E) (rev : Bool) : Exposure :=
  let e := Line.hyp x y
  if rev then (([],[]),old y (.sym e),old y (.refl y),e)
  else (([],[]),old x (.refl x),old x e,e)
def flipView (p : Exposure) : Exposure := (p.1,p.2.2.1,p.2.1,.sym p.2.2.2)
def sequence (p q : Exposure) : Exposure :=
  ((p.1.1 ++ q.1.1,q.1.2 ++ p.1.2),p.2.1,q.2.2.1,.trans p.2.2.2 q.2.2.2)

def showNat : D → Bool → Exposure
  | .read x y,k => exposed k x y
  | .self x,_ => alone (old x (.refl x))
  | .term t,_ => alone (held t)
  | .link x y r,_ => tied x y r
  | .diag x y,k => exposed k x y
  | .flip d,k => flipView (showNat d k)
  | .chain d e,k => sequence (showNat d k) (showNat e k)

def aid (p : NumSupport) : Aid :=
  match p with
  | .old x _ d => old x d
  | .term t => held (describeTerm t)
def view (v : NatView) : View := (aid v.left,aid v.right,v.across)

theorem aid_up (p : NumSupport) (n : Nat) : aid (p.raise n) = aid p := by
  cases p <;> simp only [NumSupport.raise,aid,shift]

def useOld (x : E) (d : Line) (y : E) (C : Br) :=
  if x = y then StockCanonicalSpec.identity (E.number y) C else numberFrom C x y d

def supply (v : Aid) (y : E) (C : Br) :=
  if v.2.2.isSome then Numerals.number (v.2.2.getD .zero) C else useOld v.1 v.2.1 y C

theorem supply_eq {k : Nat} {p : NumSupport} {x : E} {C : Br} {t : Tree}
    (h : p.solve k x C = some t) : supply (aid p) x C = t := by
  cases p with
  | old a i d =>
    simp only [NumSupport.solve] at h
    split at h
    case isTrue => contradiction
    split at h
    case isTrue => contradiction
    change useOld a d x C = _
    unfold useOld
    split at h
    · rename_i e
      rw [ite_eq_left e]
      exact Option.some.inj h
    · rename_i e
      rw [ite_eq_right e]
      exact Option.some.inj h
  | term a =>
    simp only [NumSupport.solve] at h
    split at h
    · exact Numerals.prepared h
    · contradiction

def finish (good : Bool) (x y : E) (C : Br) (v : View) : Tree :=
  let n := E.number x
  let m := E.number y
  let e := E.eq x y
  if good then supply v.2.1 y C else
    .andF n (.conj m e) (supply v.1 x (neg n::C))
      (.andF m e (supply v.2.1 y (neg m::neg (.conj m e)::C)) (.clashE v.2.2))

def nat (legacy good : Bool) (d : D) (C : Br) : Tree :=
  let p := showNat d legacy
  plugTree p.1 (finish good d.ends.1 d.ends.2 (p.1.2 ++ C) p.2)

end Relate

def Rep.Relate_old {a : X → E} {b : X → Line}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Relate.old (a x) (b x)) := by
  simp only [Relate.old]
  assemble_words

def Rep.Relate_held {a : X → Term}
    (ha : Rep u a) :
    Rep u (fun x => Relate.held (a x)) := by
  simp only [Relate.held]
  assemble_words

def Rep.Relate_alone {a : X → Aid}
    (ha : Rep u a) :
    Rep u (fun x => Relate.alone (a x)) := by
  simp only [Relate.alone]
  assemble_words

def Rep.Relate_exposed {a : X → Bool} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Relate.exposed (a x) (b x) (c x)) := by
  simp only [Relate.exposed]
  have hr := Rep.ifBit ha (Rep.Relate_old hb (hb.Line_hyp hc)) (Rep.Relate_old hc hc.Line_refl)
  apply Rep.pair
  · assemble_words
  · exact (hb.Relate_old hb.Line_refl).pair (hr.pair (hb.Line_hyp hc))

def Rep.Relate_tied {a : X → E} {b : X → E} {c : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Relate.tied (a x) (b x) (c x)) := by
  simp only [Relate.tied]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Relate_flipView {a : X → Exposure}
    (ha : Rep u a) :
    Rep u (fun x => Relate.flipView (a x)) := by
  simp only [Relate.flipView]
  assemble_words

def Rep.Relate_sequence {a : X → Exposure} {b : X → Exposure}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Relate.sequence (a x) (b x)) := by
  simp only [Relate.sequence]
  have hl := ha.first.first.append hb.first.first
  have hr := hb.first.second.append ha.first.second
  exact (hl.pair hr).pair (ha.second.first.pair (hb.second.second.first.pair
    (ha.second.second.second.Line_trans hb.second.second.second)))

def Rep.Relate_useOld {a : X → E} {b : X → Line} {c : X → E} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Relate.useOld (a x) (b x) (c x) (d x)) := by
  simp only [Relate.useOld]
  apply Rep.ifE
  all_goals assemble_words

def Rep.Relate_supply {a : X → Aid} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Relate.supply (a x) (b x) (c x)) := by
  simp only [Relate.supply]
  apply Rep.ifBit
  · exact ha.second.second.isSome
  · exact (ha.second.second.getD Rep.Term_zero).Numerals_number hc
  all_goals assemble_words

def Rep.Relate_finish {a : X → Bool} {b : X → E} {c : X → E} {d : X → Br} {e : X → View}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Relate.finish (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Relate.finish]
  apply Rep.ifBit
  all_goals assemble_words

def exposureRules : DRec.Rules showNat where
  readCase k x y := (k.Relate_exposed x y).finish
  selfCase _ x := (x.Relate_old x.Line_refl).Relate_alone.finish
  termCase _ t := t.Relate_held.Relate_alone.finish
  linkCase _ x y r := (x.Relate_tied y r).finish
  diagCase k x y := (k.Relate_exposed x y).finish
  flipCase k _ f := (f k).endWith fun _ p => p.Relate_flipView
  chainCase k _ _ f g := (f k).thenBoth (g k) fun _ p q => p.Relate_sequence q

def Rep.Relate_showNat {d : X → D} {k : X → Bool} (p : Rep u d) (h : Rep u k) :
    Rep u (fun x => showNat (d x) (k x)) := DRec.applyAt exposureRules p h

def Rep.Relate_nat {l g : X → Bool} {d : X → D} {c : X → Br}
    (a : Rep u l) (b : Rep u g) (z : Rep u d) (p : Rep u c) :
    Rep u (fun x => Relate.nat (l x) (g x) (d x) (c x)) := by
  let h := z.Relate_showNat a
  exact h.first.Static_plugTree (b.Relate_finish z.D_ends.first z.D_ends.second
    (h.first.second.append p) h.second)

#print axioms supply_eq
#print axioms Rep.Relate_nat
end StockSponsor.Static
