import SourceProofTransport.Sponsor.StockSponsorEqProgram
/-!
**Search terms** · exact signed bracket | fresh nominal computation |
primitive recursive map with parameters | scope list | unindexed roof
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

open StockIndexedUnifiedPRRawPaintRows (mapVec mapVecExact boundPR boundExact)
open StockIndexedCutTree (Frame Row Role bracket)
open StockIndexedUnifiedFiniteWords (frameWord rowWord roleWord)

def Rep.bind [Pack A] [Pack B] {f : X → A} {g : X → B}
    (a : Rep u f) (b : Rep (fun x => encode (u x) (code (f x))) g) : Rep u g :=
  ⟨b.out.before id ((input _).zip a.out)⟩

def Rep.raise [Pack A] {f : X → A} (h : Rep u f) (v : X → Nat) :
    Rep (fun x => encode (u x) (v x)) f := h.via id ((input _).fst (v:=u) (w:=v))

def Rep.answer [Pack A] (u : X → Nat) (f : X → A) :
    Rep (fun x => encode (u x) (code (f x))) f := ⟨(input _).snd (v:=u)⟩

def Rep.extract [Pack A] (p : Calc u v) (i : Nat) (a : X → A)
    (e : ∀ x, inspectWord (v x) i = code (a x)) : Rep u a :=
  ⟨(p.atField i).change e⟩

def binary (p : PR 1) : PR 2 := one p (pair (.proj 0) (.proj 1))

theorem binary_run (p : PR 1) (a b : Nat) : test (binary p) a b = unary p (encode a b) := by
  unfold test binary
  rw [Aperture.Code.runOne,Aperture.Code.runPair]
  rfl

def Rep.tabulate [Pack A] [Pack B] {l : X → List A} (f : X → A → B)
    (p : Rep u l) (g : Rep (fun z : A × X => encode (code z.1) (u z.2))
      (fun z => f z.2 z.1)) : Rep u (fun x => (l x).map (f x)) := by
  refine ⟨p.out.combine (input u) (mapVec (binary g.out.pr)) ?_⟩
  intro x
  rw [list_code,mapVecExact,list_code,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact (binary_run _ _ _).trans (g.out.run (a,x))

def Rep.append [Pack A] {l m : X → List A} (p : Rep u l) (q : Rep u m) :
    Rep u (fun x => l x ++ m x) := by
  refine ⟨p.out.combine q.out Graph.Numeric.cat ?_⟩
  intro x
  simp only [list_code,List.map_append,← packVec,Graph.Numeric.cat_exact]

def Rep.head [Pack A] {l : X → List A} {a : X → A}
    (p : Rep u (fun x => a x :: l x)) : Rep u a :=
  ⟨⟨hd p.out.pr,by intro x; simp only [clock_code,p.out.run,code_cons]⟩⟩

def Rep.tail [Pack A] {l : X → List A} {a : X → A}
    (p : Rep u (fun x => a x :: l x)) : Rep u l :=
  ⟨⟨tl p.out.pr,by intro x; simp only [clock_code,p.out.run,code_cons]⟩⟩

def Rep.getD [Pack A] {g : X → Option A} {f : X → A} (p : Rep u g) (q : Rep u f) :
    Rep u (fun x => (g x).getD (f x)) := by
  refine ⟨⟨chooseZero p.out.pr q.out.pr (one pred p.out.pr),?_⟩⟩
  intro x
  rw [Aperture.Code.zeroEq,Aperture.Code.predEq,p.out.run,q.out.run]
  cases g x with
  | none => rfl
  | some a =>
    rw [show code (Option.some a) = code a+1 from rfl,ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel]; rfl

def Rep.RichGentzen_bound {l : X → Br} (p : Rep u l) :
    Rep u (fun x => bound (l x)) := by
  let tag : Role := ⟨[],[]⟩
  let row : Signed → Row := fun s => ⟨tag,s⟩
  let f : PR 2 := StockIndexedUnifiedPRPaintThin.node2 19
    (StockIndexedUnifiedPRPaintThin.node2 16 .zero .zero) (.proj 0)
  have col (s : Signed) : test f (code s) 0 = rowWord (row s) := by
    unfold test f
    rw [StockIndexedUnifiedPRPaintThin.node2Exact,StockIndexedUnifiedPRPaintThin.node2Exact]
    rfl
  have w : Calc u (fun x => frameWord ((l x).map row)) := by
    refine p.out.combine (Static.K 0) (mapVec f) ?_
    intro x
    rw [list_code,mapVecExact,frameWord,List.map_map,List.map_map]
    congr 1
    exact List.map_congr_left (fun s _ => col s)
  refine fromCalc (w.map boundPR ?_)
  intro x
  rw [boundExact]
  simp [bracket,List.map_map,Function.comp_def,row]

#print axioms Rep.RichGentzen_bound

end StockSponsor.Static
