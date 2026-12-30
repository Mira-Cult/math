import SourceProofTransport.Sponsor.StockSponsorTravel
import SourceProofTransport.Source.StockSetRefutePass
/-!
**Search terms** · extensional relation provider | finite order response |
bidirectional call tree | erase sealed ports | exact preparation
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

open StockSetRefutePass (CodeRoof)

instance : Pack CodeRoof := ⟨fun z => code (z.sort,z.x,z.y,z.C)⟩

def Rep.CodeRoof_mk {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => CodeRoof.mk (a x) (b x) (c x) (d x)) := ⟨(ha.pair (hb.pair (hc.pair hd))).out⟩

def Rep.fieldsCodeRoof {f : X → CodeRoof} (p : Rep u f) :
    Rep u (fun x => ((f x).sort,(f x).x,(f x).y,(f x).C)) := ⟨p.out⟩

def Rep.CodeRoof_sort {f : X → CodeRoof} (p : Rep u f) :
    Rep u (fun x => (f x).sort) := p.fieldsCodeRoof.first
def Rep.CodeRoof_x {f : X → CodeRoof} (p : Rep u f) :
    Rep u (fun x => (f x).x) := p.fieldsCodeRoof.second.first
def Rep.CodeRoof_y {f : X → CodeRoof} (p : Rep u f) :
    Rep u (fun x => (f x).y) := p.fieldsCodeRoof.second.second.first
def Rep.CodeRoof_C {f : X → CodeRoof} (p : Rep u f) :
    Rep u (fun x => (f x).C) := p.fieldsCodeRoof.second.second.second

def Rep.CodeRoof_m {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.m (a x)) := by
  simp only [CodeRoof.m]
  assemble_words

def Rep.CodeRoof_a {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.a (a x)) := by
  simp only [CodeRoof.a]
  assemble_words

def Rep.CodeRoof_openA {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.openA (a x)) := by
  simp only [CodeRoof.openA]
  assemble_words

def Rep.CodeRoof_D {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.D (a x)) := by
  simp only [CodeRoof.D]
  assemble_words

def Rep.CodeRoof_b {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.b (a x)) := by
  simp only [CodeRoof.b]
  assemble_words

def Rep.CodeRoof_fa {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.fa (a x)) := by
  simp only [CodeRoof.fa]
  assemble_words

def Rep.CodeRoof_gb {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.gb (a x)) := by
  simp only [CodeRoof.gb]
  assemble_words

def Rep.CodeRoof_z {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.z (a x)) := by
  simp only [CodeRoof.z]
  assemble_words

def Rep.CodeRoof_f {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.f (a x)) := by
  simp only [CodeRoof.f]
  assemble_words

def Rep.CodeRoof_g {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.g (a x)) := by
  simp only [CodeRoof.g]
  assemble_words

def Rep.CodeRoof_I {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.I (a x)) := by
  simp only [CodeRoof.I]
  assemble_words

def Rep.CodeRoof_F {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.F (a x)) := by
  simp only [CodeRoof.F]
  assemble_words

def Rep.CodeRoof_L {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.L (a x)) := by
  simp only [CodeRoof.L]
  assemble_words

def Rep.CodeRoof_R {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => CodeRoof.R (a x)) := by
  simp only [CodeRoof.R]
  assemble_words


namespace Relate

def goLeft (j : CodeRoof) : Link := ⟨j.a,j.b,.read j.a j.b,false,j.L⟩
def goRight (j : CodeRoof) : Link := ⟨j.a,j.b,.read j.a j.b,true,j.R⟩

def shelter (j : CodeRoof) (p q : Piece) : Tree :=
  .fresh j.sort.level (.all j.sort.level j.m) (bound j.C)
    (.fresh j.sort.level j.openA (bound j.D)
      (impF j.z j.I (.andF j.f j.g
        (impF j.fa j.gb (plugTree p (.clash j.y j.b)))
        (impF j.gb j.fa (plugTree q (.clash j.x j.a))))))

def cover (t : SortTy) (a : Need) : CodeRoof := ⟨t,a.d.ends.1,a.d.ends.2,a.roof⟩

def solve (legacy : Bool) : Family
  | .nat,a => nat legacy a.good a.d a.roof
  | .set t,a =>
    let j := cover t a
    shelter j (travel (solve legacy t) t a.d (goLeft j))
      (travel (solve legacy t) t a.d (goRight j))

def response (r : Request) := solve false r.sort (demand r)

open StockSealedRelationTermSelf (prepare setRefute fill solveFuel)

theorem prepared {k : Nat} {r : Request} {s : Sketch} (h : prepare k r = some s) :
    render (solve false) s = response r := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨x,y⟩,e,_,_,h⟩ := h
  split at h
  case isTrue => contradiction
  unfold response
  cases z : r.sort with
  | nat =>
    rw [z] at h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (nat_ok e hp).symm
  | set t =>
    rw [z] at h
    simp only [setRefute,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    obtain ⟨_,hp,ep⟩ := travel_eq (solve false) hp
    obtain ⟨_,hq,eq⟩ := travel_eq (solve false) hq
    cases hp
    cases hq
    simp only [render,render_F,ep,eq,solve,cover,demand,endpoints e]
    rfl

theorem filled {sub : Request → Option Tree}
    (ok : ∀ r p, sub r = some p → p = response r)
    {C : Br} {s : Sketch} {p : Tree} (h : fill sub C s = some p) :
    p = render (solve false) s := by
  induction s generalizing C p with
  | ready => exact (Option.some.inj h).symm
  | hole r => rw [fill] at h; split at h; exact ok r p h; contradiction
  | andF _ _ _ _ l r =>
    simp only [fill,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,hp,_,hq,rfl⟩ := h
    rw [l hp,r hq]; rfl
  | notT _ _ ih | notF _ _ ih | andT _ _ _ ih | fresh _ _ _ _ ih | allT _ _ _ _ ih =>
    rw [fill] at h
    obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih hp]; rfl

theorem recursive {k n : Nat} {r : Request} {p : Tree} (h : solveFuel k n r = some p) :
    p = response r := by
  induction n generalizing r p with
  | zero => contradiction
  | succ n ih =>
    simp only [solveFuel,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨s,hs,q,hq,h⟩ := h
    split at h
    case isFalse => contradiction
    cases h
    rw [← prepared hs]
    exact filled (by intro r p h; split at h; exact ih h; contradiction) hq

end Relate

def Rep.Relate_goLeft {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => Relate.goLeft (a x)) := by
  simp only [Relate.goLeft]
  assemble_words

def Rep.Relate_goRight {a : X → CodeRoof}
    (ha : Rep u a) :
    Rep u (fun x => Relate.goRight (a x)) := by
  simp only [Relate.goRight]
  assemble_words

def Rep.Relate_shelter {a : X → CodeRoof} {b : X → Piece} {c : X → Piece}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Relate.shelter (a x) (b x) (c x)) := by
  simp only [Relate.shelter]
  assemble_words

def Rep.Relate_cover {a : X → SortTy} {b : X → Need}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Relate.cover (a x) (b x)) := by
  simp only [Relate.cover]
  assemble_words


#print axioms Relate.recursive
end StockSponsor.Static
