import SourceProofTransport.Sponsor.StockSponsorCalls

/-!
**Search terms** · primitive recursive vector folds | proof context plugging |
ordered trail actions | PR iteration with parameter | typed batch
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

open Aperture.Code (iterate runIterate loop loopStep)

variable [Pack A] [Pack B] [Pack C]

def foldStep (p : PR 1) : PR 1 :=
  let s := PR.proj 0
  let l := left s
  pair (tl l) (one p (pair (hd l) (right s)))

theorem fold_run (f : A → B → B) (p : Rep code (fun z : A × B => f z.1 z.2))
    (l : List A) (a : B) :
    loop (unary (foldStep p.out.pr)) l.length (encode (code l) (code a)) =
      encode 0 (code (l.foldl (fun x y => f y x) a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,loopStep,List.foldl_cons]
    have e := p.out.run (x,a)
    rw [pair_code] at e
    simp only [foldStep,code_cons,clock_code,one_run,e]
    exact ih _

def Rep.foldLeft (f : A → B → B) (p : Rep code (fun z : A × B => f z.1 z.2))
    {l : X → List A} {a : X → B} (items : Rep u l) (init : Rep u a) :
    Rep u (fun x => (l x).foldl (fun y z => f z y) (a x)) := by
  refine ⟨⟨right (two (iterate (foldStep p.out.pr)) items.length.out.pr
    (Aperture.Code.pair items.out.pr init.out.pr)),?_⟩⟩
  intro x
  rw [Aperture.Code.rightEq,two_run,runIterate,items.length.out.run,nat_code,
    Aperture.Code.pairEq,items.out.run,init.out.run,fold_run f p,decoded]

def Rep.List_reverse {l : X → List A} (p : Rep u l) : Rep u (fun x => (l x).reverse) := by
  refine ⟨p.out.combine (Static.K 0) Graph.Numeric.rev ?_⟩
  intro x
  rw [list_code,list_code,← packVec,← packVec,show 0 = Aperture.KB.pack [] from rfl,
    Graph.Numeric.rev_exact,List.append_nil,List.map_reverse]

def Rep.foldRight (f : A → B → B) (p : Rep code (fun z : A × B => f z.1 z.2))
    {l : X → List A} {a : X → B} (items : Rep u l) (init : Rep u a) :
    Rep u (fun x => (l x).foldr f (a x)) :=
  (Rep.foldLeft f p items.List_reverse init).change (fun x => by rw [List.foldl_reverse])

def Rep.ifBit {p : X → Bool} {a b : X → A}
    (t : Rep u p) (l : Rep u a) (m : Rep u b) :
    Rep u (fun x => if p x then a x else b x) := by
  refine ⟨(t.out.pick (Static.K 0) m.out l.out).change ?_⟩
  intro x
  cases p x <;> rfl

def Rep.ifE {p q : X → E} {a b : X → A}
    (f : Rep u p) (g : Rep u q) (l : Rep u a) (m : Rep u b) :
    Rep u (fun x => if p x = q x then a x else b x) :=
  f.pick StockIndexedUnifiedPRSourceArena.termInjective g l m

def Rep.uncons {l : X → List A} (p : Rep u l) : Rep u (fun x => (l x).isEmpty) :=
  ⟨(p.out.pick (Static.K 0) (Static.K 1) (Static.K 0)).change (by
    intro x
    cases l x with
    | nil => rfl
    | cons => rw [code_cons,ite_eq_right (Nat.succ_ne_zero _)]; rfl)⟩

def Rep.not {p : X → Bool} (f : Rep u p) : Rep u (fun x => !(p x)) :=
  ⟨(f.out.pick (Static.K 0) (Static.K 1) (Static.K 0)).change (by intro x; cases p x <;> rfl)⟩

def Rep.ofCode (t : A → B) (f : Rep code t) {a : X → A} (h : Rep u a) :
    Rep u (fun x => t (a x)) := f.via a h.out

def caseTag (s : PR 1) : List (PR 1) → PR 1
  | [] => constant 0
  | f::fs => chooseZero s f (caseTag (one pred s) fs)

theorem case_hit {s f : PR 1} {z i : Nat} {fs : List (PR 1)}
    (a : unary s z = i) (e : fs[i]? = some f) : unary (caseTag s fs) z = unary f z := by
  induction fs generalizing s i with
  | nil => simp at e
  | cons p ps ih =>
    rw [caseTag,Aperture.Code.zeroEq,a]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      rw [ite_eq_left rfl,e]
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      apply ih (i:=i) _ e
      rw [Aperture.Code.predEq,a,Nat.add_sub_cancel]

#print axioms Rep.foldRight
#print axioms case_hit

end StockSponsor.Static
