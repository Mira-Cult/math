import SourceProofTransport.Sponsor.StockSponsorGuardKeys
/-!
**Search terms** · erased ordinal input for relation requests |
oriented equality descriptor | variable layout | raise invariance |
exact entrance object | well-founded descriptor height

Erase only data tested as gates on a successful call. Keep both
endpoints, every transitivity fork and reversal, and the original
number program including the direction of each old equality line.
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


namespace Relate

inductive D where
  | read (x y : E)
  | self (x : E)
  | term (t : Term)
  | link (x y : E) (reverse : Bool)
  | diag (x y : E)
  | flip (d : D)
  | chain (d e : D)

def descr : D → Nat
  | .read a b => nodeCode 0 [code a,code b]
  | .self a => nodeCode 1 [code a]
  | .term a => nodeCode 2 [code a]
  | .link a b c => nodeCode 3 [code a,code b,code c]
  | .diag a b => nodeCode 4 [code a,code b]
  | .flip a => nodeCode 5 [descr a]
  | .chain a b => nodeCode 6 [descr a,descr b]

instance : Pack D := ⟨descr⟩


def D.ends : D → E × E
  | .read x y | .link x y _ | .diag x y => (x,y)
  | .self x => (x,x)
  | .term t => (t.value,t.value)
  | .flip d => (d.ends.2,d.ends.1)
  | .chain d e => (d.ends.1,e.ends.2)

def D.ht : D → Nat
  | .flip d => d.ht + 1
  | .chain d e => max d.ht e.ht + 1
  | _ => 1

def D.both (q : D) := D.chain (.flip q) q

theorem ht_pos (d : D) : 0 < d.ht := by cases d <;> simp [D.ht]
theorem ht_both (d : D) : d.both.ht = d.ht + 2 := by
  simp only [D.both,D.ht,Nat.max_eq_left (Nat.le_succ _)]

theorem ht_le (d : D) : d.ht ≤ code d := by
  change d.ht ≤ descr d
  induction d with
  | flip d h =>
    simp only [D.ht,descr]
    exact Nat.le_trans (Nat.succ_le_succ h) (Number.one_lower ..)
  | chain d e h g =>
    simp only [D.ht,descr]
    exact Nat.le_trans (by omega) (Number.two_lower 6 (descr d) (descr e))
  | _ =>
    simp only [D.ht,descr]
    exact Nat.one_le_iff_ne_zero.mpr Number.node_pos

def describeTerm (t : NatTerm) := Numerals.describe t.decode t.basis t.authored

def project : Desc → D
  | .read x y _ => .read x y
  | .natSelf x _ => .self x
  | .natTermSelf t => .term (describeTerm t)
  | .natLink x y _ _ r => .link x y r
  | .diagonal x y _ _ => .diag x y
  | .sym d => .flip (project d)
  | .trans d e => .chain (project d) (project e)

theorem ignore_port (ν : Names) (L : Layout) (f : Nat → Nat) (t : NumTm) :
    Numerals.describe ν (L.map fun b => {b with port := f b.port}) t =
      Numerals.describe ν L t := by
  have eq : Numerals.fromCell ν (L.map fun b => {b with port := f b.port}) =
      Numerals.fromCell ν L := by
    funext i
    simp only [Numerals.fromCell,List.getElem?_map]
    cases L[i]? <;> rfl
  rw [Numerals.describe,Numerals.describe,eq]

theorem shift (t : NatTerm) (n : Nat) : describeTerm (t.raise n) = describeTerm t :=
  ignore_port t.decode t.basis (fun i => n+i) t.authored

theorem raise (d : Desc) (n : Nat) : project (d.raise n) = project d := by
  induction d <;> simp only [Desc.raise,project,shift, *]

theorem term_value (t : NatTerm) : (describeTerm t).value = t.value :=
  Numerals.value t.decode t.basis t.authored

theorem endpoints {d : Desc} {x y : E} (h : d.ends = some (x,y)) :
    (project d).ends = (x,y) := by
  induction d generalizing x y with
  | sym d ih =>
    simp only [Desc.ends,Option.map_eq_some_iff] at h
    obtain ⟨⟨a,b⟩,p,e⟩ := h
    simp only [project,D.ends,ih p]
    exact e
  | trans d e hd he =>
    simp only [Desc.ends,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨a,b⟩,h,⟨c,z⟩,g,t⟩ := h
    split at t
    · simp only [project,D.ends,hd h,he g]
      exact Option.some.inj t
    · contradiction
  | _ =>
    simp only [Desc.ends,Option.some.injEq] at h
    simp only [project,D.ends,term_value]
    exact h

end Relate
open Relate
def Rep.D_read {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => D.read (a x) (b x)) :=
  ⟨args2 0 ha.out hb.out⟩

def Rep.D_self {a : X → E}
    (ha : Rep u a) : Rep u (fun x => D.self (a x)) :=
  ⟨args1 1 ha.out⟩

def Rep.D_term {a : X → Term}
    (ha : Rep u a) : Rep u (fun x => D.term (a x)) :=
  ⟨args1 2 ha.out⟩

def Rep.D_link {a : X → E} {b : X → E} {c : X → Bool}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => D.link (a x) (b x) (c x)) :=
  ⟨args3 3 ha.out hb.out hc.out⟩

def Rep.D_diag {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => D.diag (a x) (b x)) :=
  ⟨args2 4 ha.out hb.out⟩

def Rep.D_flip {a : X → D}
    (ha : Rep u a) : Rep u (fun x => D.flip (a x)) :=
  ⟨args1 5 ha.out⟩

def Rep.D_chain {a : X → D} {b : X → D}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => D.chain (a x) (b x)) :=
  ⟨args2 6 ha.out hb.out⟩

def Rep.D_both {a : X → D}
    (ha : Rep u a) :
    Rep u (fun x => D.both (a x)) := by
  simp only [D.both]
  assemble_words

#print axioms raise
#print axioms endpoints
end StockSponsor.Static
