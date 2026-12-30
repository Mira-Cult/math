import SourceProofTransport.Sponsor.StockSponsorLinkedSource
/-!
**Search terms** · finite representation of original Names | nominal push |
open binder lift | scoped translation | de Bruijn row lookup |
primitive recursive sorted environment

A push extends exactly one sort. A logical binder also lifts every
stored object in every sort. Outside the stored prefix, the original
default parameters remain available at their offset indices.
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
open Aperture.Tier.RigidLazyCompiler
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun srcTag tagRun)
open Z3Source (Ctx)
open StockTheoryLeafEnvelope (Binder nominal)
open StockNominalShells (guardsAt bracket)

def Rep.ifSort [Pack A] {s t : X → SortTy} {a b : X → A}
    (f : Rep u s) (g : Rep u t) (l : Rep u a) (m : Rep u b) :
    Rep u (fun x => if s x = t x then a x else b x) :=
  f.pick (fun _ _ => SortTy.level_injective) g l m

def Rep.ifNat [Pack A] {a b : X → A}
    (f : Rep u v) (g : Rep u w) (l : Rep u a) (m : Rep u b) :
    Rep u (fun x => if v x = w x then a x else b x) :=
  f.pick (fun _ _ e => e) g l m

def Rep.flat [Pack A] {l : X → List (List A)} (p : Rep u l) :
    Rep u (fun x => (l x).flatten) := by
  have h := Rep.ofInput (id : List A × List A → List A × List A)
  exact (Rep.foldRight (fun a b : List A => a ++ b) (h.first.append h.second) p Rep.nil).change
    (by intro x; induction l x <;> simp_all only [List.flatten_cons,List.flatten_nil,
      List.foldr_cons,List.foldr_nil])

def Rep.flatMap [Pack A] [Pack B] {l : X → List A} (f : X → A → List B)
    (p : Rep u l) (g : Rep (fun z : A × X => encode (code z.1) (u z.2))
      (fun z => f z.2 z.1)) : Rep u (fun x => (l x).flatMap (f x)) :=
  (Rep.tabulate f p g).flat.change (fun _ => List.flatMap_def.symm)

abbrev Scope := List (SortTy × E)

namespace Scope
def row (l : Scope) (s : SortTy) : List E :=
  l.flatMap fun d => if d.1 = s then [d.2] else []

def names : Scope → Names
  | [] => RichGentzen.names
  | (s,u)::l => StockNominalShells.push (names l) s u

def hold (l : Scope) (s : SortTy) (e : E) : Scope := (s,e)::l
def risen (l : Scope) := l.map fun p => (p.1,E.up 0 p.2)
def bind (l : Scope) (s : SortTy) := hold (risen l) s (.slot 0)
def trace (bs : List Binder) : Scope :=
  bs.foldl (fun l b => hold l b.sort (.p b.sort.level b.nominal)) []

theorem read (l : Scope) (s : SortTy) (i : Nat) :
    names l s i = ((row l s)[i]?).getD (.p s.level (i - (row l s).length)) := by
  induction l generalizing i with
  | nil => simp [row,names,RichGentzen.names]
  | cons d ds ih =>
    obtain ⟨t,y⟩ := d
    by_cases e : t = s
    · subst t
      cases i <;> simp [row,names,StockNominalShells.push]
      simpa [row] using ih _
    · simp [names,StockNominalShells.push,e,Ne.symm e,row]
      simpa [row] using ih i

theorem raised (l : Scope) (s : SortTy) (i : Nat) :
    names (risen l) s i = E.up 0 (names l s i) := by
  induction l generalizing i with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨t,y⟩ := d
    by_cases e : s = t
    · subst t
      cases i <;> simp [risen,names,StockNominalShells.push] <;> exact ih _
    · simp [risen,names,StockNominalShells.push,e]
      exact ih _

theorem hold_eq (l : Scope) (s : SortTy) (x : E) :
    names (hold l s x) = StockNominalShells.push (names l) s x := rfl

theorem bind_eq (l : Scope) (s : SortTy) :
    names (bind l s) = enter (names l) s := by
  funext t i
  simp only [bind,hold_eq,StockNominalShells.push,raised,enter]

theorem trace_eq (bs : List Binder) : names (trace bs) = nominal bs := by
  unfold trace nominal
  exact (List.foldl_hom names (init:=[]) (l:=bs)
    (g₁:=fun l b => hold l b.sort (.p b.sort.level b.nominal)) (g₂:=fun ν b =>
    StockNominalShells.push ν b.sort (.p b.sort.level b.nominal))
    (fun _ _ => rfl)).symm
end Scope

variable {l : X → Scope} {s : X → SortTy}

def Rep.Scope_row (f : Rep u l) (g : Rep u s) :
    Rep u (fun x => Scope.row (l x) (s x)) := by
  let p := Rep.item (A:=SortTy × E) u
  exact Rep.flatMap (fun x d => if d.1 = s x then [d.2] else []) f
    (p.first.ifSort (g.param _) (p.second.cons Rep.nil) Rep.nil)

def Rep.Scope_names (f : Rep u l) (g : Rep u s) (i : Rep u v) :
    Rep u (fun x => Scope.names (l x) (s x) (v x)) := by
  let row := f.Scope_row g
  exact ((row.get? i).getD (g.level.E_p (i.diff row.length))).change
    (fun _ => (Scope.read ..).symm)

def Rep.Scope_hold {a : X → E} (f : Rep u l) (g : Rep u s) (p : Rep u a) :
    Rep u (fun x => Scope.hold (l x) (s x) (a x)) := (g.pair p).cons f

def Rep.Scope_risen (f : Rep u l) : Rep u (fun x => Scope.risen (l x)) := by
  let p := Rep.item (A:=SortTy × E) u
  exact Rep.tabulate (fun _ d => (d.1,E.up 0 d.2)) f (p.first.pair ((Rep.K 0).E_up p.second))

def Rep.Scope_bind (f : Rep u l) (g : Rep u s) :
    Rep u (fun x => Scope.bind (l x) (s x)) :=
  f.Scope_risen.Scope_hold g (Rep.K 0).E_slot

def Rep.namesNat (f : Rep u l) :
    Rep (fun z : Nat × X => encode z.1 (u z.2)) (fun z => Scope.names (l z.2) .nat z.1) :=
  (f.param Nat).Scope_names Rep.sortNat (Rep.item (A:=Nat) u)

def Rep.numAt {t : X → NumTm} (f : Rep u l) (h : Rep u t) :
    Rep u (fun x => num (Scope.names (l x)) (t x)) :=
  (Rep.describe (ν:=fun x => Scope.names (l x)) f.namesNat Rep.nil h).Term_value.change
    (fun _ => Numerals.value ..)

def Rep.numberAt {t : X → NumTm} {c : X → Br} (f : Rep u l) (h : Rep u t) (b : Rep u c) :
    Rep u (fun x => StockScopedNumber.number (Scope.names (l x)) (t x) (c x)) :=
  Rep.plainNumber (ν:=fun x => Scope.names (l x)) f.namesNat h b

#print axioms Rep.numberAt
#print axioms Scope.bind_eq
#print axioms Scope.trace_eq

end StockSponsor.Static
