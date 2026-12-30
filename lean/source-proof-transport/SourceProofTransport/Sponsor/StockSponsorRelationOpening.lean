import SourceProofTransport.Sponsor.StockSponsorExposeExact
/-!
**Search terms** · diagonal guard invocation | exact method and hole |
continuation prefix | subordination of affirmative guard |
erased numerical request | typed relation opening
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
structure Need where
  d : D
  good : Bool
  roof : Br

instance : Pack Need := ⟨fun z => code (z.d,z.good,z.roof)⟩
end Relate

def Rep.Need_mk {a : X → D} {b : X → Bool} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Need.mk (a x) (b x) (c x)) := ⟨(ha.pair (hb.pair hc)).out⟩

def Rep.fieldsNeed {f : X → Need} (p : Rep u f) :
    Rep u (fun x => ((f x).d,(f x).good,(f x).roof)) := ⟨p.out⟩

def Rep.Need_d {f : X → Need} (p : Rep u f) :
    Rep u (fun x => (f x).d) := p.fieldsNeed.first
def Rep.Need_good {f : X → Need} (p : Rep u f) :
    Rep u (fun x => (f x).good) := p.fieldsNeed.second.first
def Rep.Need_roof {f : X → Need} (p : Rep u f) :
    Rep u (fun x => (f x).roof) := p.fieldsNeed.second.second


namespace Relate
structure Link where
  a : E
  b : E
  q : D
  rev : Bool
  roof : Br

instance : Pack Link := ⟨fun z => code (z.a,z.b,z.q,z.rev,z.roof)⟩
end Relate

def Rep.Link_mk {a : X → E} {b : X → E} {c : X → D} {d : X → Bool} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Link.mk (a x) (b x) (c x) (d x) (e x)) := ⟨(ha.pair (hb.pair (hc.pair (hd.pair he)))).out⟩

def Rep.fieldsLink {f : X → Link} (p : Rep u f) :
    Rep u (fun x => ((f x).a,(f x).b,(f x).q,(f x).rev,(f x).roof)) := ⟨p.out⟩

def Rep.Link_a {f : X → Link} (p : Rep u f) :
    Rep u (fun x => (f x).a) := p.fieldsLink.first
def Rep.Link_b {f : X → Link} (p : Rep u f) :
    Rep u (fun x => (f x).b) := p.fieldsLink.second.first
def Rep.Link_q {f : X → Link} (p : Rep u f) :
    Rep u (fun x => (f x).q) := p.fieldsLink.second.second.first
def Rep.Link_rev {f : X → Link} (p : Rep u f) :
    Rep u (fun x => (f x).rev) := p.fieldsLink.second.second.second.first
def Rep.Link_roof {f : X → Link} (p : Rep u f) :
    Rep u (fun x => (f x).roof) := p.fieldsLink.second.second.second.second


namespace Relate
open StockSealedRelationTermSelf (relBody)

def demand (r : Request) : Need := ⟨project r.d,good r.mode,r.roof⟩

def method (x a y b : E) (C : Br) : Piece :=
  let l := E.ap x a
  let r := E.ap y b
  ([.notT (.conj l (.neg r)),.andF l (.neg r) (.clash x a),.notF r],rightT l r C)

def iffBody (x a y b : E) := E.iff (.ap x a) (.ap y b)

def useIff (z x a y b : E) (rev : Bool) (C : Br) (p : Tree) : Piece :=
  let f := E.arr (.ap x a) (.ap y b)
  let g := E.arr (.ap y b) (.ap x a)
  let I := E.conj f g
  let R := pos f::pos g::rightT z I C
  let trail := if rev then method y b x a R else method x a y b R
  (.notT (.conj z (.neg I)) :: .andF z (.neg I) p :: .notF I :: .andT f g :: trail.1,trail.2)

def openAt (t : SortTy) (x y : E) (v : Link) :=
  let m' := E.plug v.a 1 (relBody t x y)
  let z := E.equality t v.a v.b
  let I := iffBody x v.a y v.b
  pos (E.arr z I) :: pos (.all t.level m') :: v.roof

def openAsk (t : SortTy) (x y : E) (v : Link) : Need :=
  ⟨v.q,false,leftT (E.equality t v.a v.b) (iffBody x v.a y v.b) (openAt t x y v)⟩

def openPart (t : SortTy) (x y : E) (v : Link) (p : Tree) : Piece :=
  let m := relBody t x y
  let m' := E.plug v.a 1 m
  let r := useIff (E.equality t v.a v.b) x v.a y v.b v.rev (openAt t x y v) p
  (.allT t.level (.all t.level m) v.a :: .allT t.level m' v.b :: r.1,r.2)

def pointAt (t : SortTy) (x y : E) (v : Link) :=
  pos (E.arr (E.guard t v.b) (iffBody x v.b y v.b)) :: v.roof

def pointAsk (t : SortTy) (x y : E) (v : Link) : Need :=
  ⟨v.q,true,leftT (E.guard t v.b) (iffBody x v.b y v.b) (pointAt t x y v)⟩

def pointPart (t : SortTy) (x y : E) (v : Link) (p : Tree) : Piece :=
  let m := E.arr (E.guard t (.slot 0))
    (E.iff (.ap (E.up 0 x) (.slot 0)) (.ap (E.up 0 y) (.slot 0)))
  let r := useIff (E.guard t v.b) x v.b y v.b v.rev (pointAt t x y v) p
  (.allT t.level m v.b :: r.1,r.2)

def Link.swap (v : Link) : Link := ⟨v.b,v.a,.flip v.q,!v.rev,v.roof⟩
def Link.old (v : Link) (C : Br) : Link := ⟨v.a,v.b,v.q,v.rev,C⟩
def Link.there (v : Link) (C : Br) : Link := ⟨v.b,v.b,v.q.both,v.rev,C⟩

end Relate

def Rep.StockSealedRelationTermSelf_relBody {a : X → SortTy} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockSealedRelationTermSelf.relBody (a x) (b x) (c x)) := by
  simp only [StockSealedRelationTermSelf.relBody]
  assemble_words

def Rep.Relate_method {a : X → E} {b : X → E} {c : X → E} {d : X → E} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Relate.method (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Relate.method]
  assemble_words

def Rep.Relate_iffBody {a : X → E} {b : X → E} {c : X → E} {d : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Relate.iffBody (a x) (b x) (c x) (d x)) := by
  simp only [Relate.iffBody]
  assemble_words

def Rep.Relate_useIff {a : X → E} {b : X → E} {c : X → E} {d : X → E} {e : X → E} {f : X → Bool} {g : X → Br} {j : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) (hj : Rep u j) :
    Rep u (fun x => Relate.useIff (a x) (b x) (c x) (d x) (e x) (f x) (g x) (j x)) := by
  simp only [Relate.useIff]
  apply Rep.pair
  · apply Rep.cons
    · assemble_words
    apply Rep.cons
    · assemble_words
    apply Rep.cons
    · assemble_words
    apply Rep.cons
    · assemble_words
    apply Rep.first
    apply Rep.ifBit
    all_goals assemble_words
  · apply Rep.second
    apply Rep.ifBit
    all_goals assemble_words

def Rep.Relate_openAt {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Link}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Relate.openAt (a x) (b x) (c x) (d x)) := by
  simp only [Relate.openAt]
  assemble_words

def Rep.Relate_openAsk {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Link}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Relate.openAsk (a x) (b x) (c x) (d x)) := by
  simp only [Relate.openAsk]
  assemble_words

def Rep.Relate_openPart {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Link} {e : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Relate.openPart (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Relate.openPart]
  assemble_words

def Rep.Relate_pointAt {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Link}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Relate.pointAt (a x) (b x) (c x) (d x)) := by
  simp only [Relate.pointAt]
  assemble_words

def Rep.Relate_pointAsk {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Link}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Relate.pointAsk (a x) (b x) (c x) (d x)) := by
  simp only [Relate.pointAsk]
  assemble_words

def Rep.Relate_pointPart {a : X → SortTy} {b : X → E} {c : X → E} {d : X → Link} {e : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Relate.pointPart (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Relate.pointPart]
  assemble_words

def Rep.Link_swap {a : X → Link}
    (ha : Rep u a) :
    Rep u (fun x => Link.swap (a x)) := by
  exact ha.Link_b.Link_mk ha.Link_a ha.Link_q.D_flip ha.Link_rev.not ha.Link_roof

def Rep.Link_old {a : X → Link} {b : X → Br}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Link.old (a x) (b x)) := by
  simp only [Link.old]
  assemble_words

def Rep.Link_there {a : X → Link} {b : X → Br}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Link.there (a x) (b x)) := by
  simp only [Link.there]
  assemble_words

#print axioms Rep.Relate_openPart
#print axioms Rep.Relate_pointPart
end StockSponsor.Static
