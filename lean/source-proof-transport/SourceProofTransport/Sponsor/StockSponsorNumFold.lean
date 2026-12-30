import SourceProofTransport.Sponsor.StockSponsorNumberPR
import SourceProofTransport.Sponsor.StockSponsorSourcePacking
/-!
**Search terms** · arithmetic source code | typed primitive recursive fold |
uniform numerical algebra | original variables | subterm table

Use the table of StockIndexedSourcePRNumTransform.numLocal with general
codomain and general operations. Each numeral is still read at its own
SourceCodes.number address. No external table is an input.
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
open Z3Source (SortTy NumTm Tm Fm Pf Seq PAAxiom)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)
open Aperture.Tier.RigidLazyCompiler
open Aperture.Tier.RigidLazyCompiler.SourceCodes (ax)
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun srcTag tagRun)

def Rep.item [Pack A] (u : X → Nat) :
    Rep (fun z : A × X => encode (code z.1) (u z.2)) Prod.fst :=
  ⟨(input _).fst (w:=fun z => u z.2)⟩

def Rep.param [Pack B] {f : X → B} (a : Rep u f) (A : Type) [Pack A] :
    Rep (fun z : A × X => encode (code z.1) (u z.2)) (fun z => f z.2) :=
  a.via Prod.snd ((input _).snd (v:=fun z : A × X => code z.1))

def Rep.fixed [Pack A] (a : A) : Rep u (fun _ => a) := ⟨Static.K (code a)⟩

namespace NumFold
open StockIndexedUnifiedPRTableAt (appendAt run3 courseAtExact)
open StockIndexedUnifiedPRTable (priorPR priorEval OnTable)
open Aperture.Code (runOne runTwo runPair)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (number node decodeNode nodeArgSmaller)

variable [Pack A]

def fold (atVar : Nat → A) (z : A) (s : A → A) (a m : A → A → A) : NumTm → A
  | .var i => atVar i
  | .zero => z
  | .succ t => s (fold atVar z s a m t)
  | .add l r => a (fold atVar z s a m l) (fold atVar z s a m r)
  | .mul l r => m (fold atVar z s a m l) (fold atVar z s a m r)

def step (v : PR 2) (z : Nat) (s : PR 1) (a m : PR 2) : PR 3 :=
  let w := PR.proj 0
  let tab := PR.proj 1
  let cfg := PR.proj 2
  let i := srcField w 0
  let j := srcField w 1
  let h := priorPR w i tab
  let g := priorPR w j tab
  testTag w 0 (two v i cfg) (testTag w 1 (constant z) (testTag w 2 (one s h)
    (testTag w 3 (two a h g) (two m h g))))

theorem step_run (v : PR 2) (z : Nat) (s : PR 1) (a m : PR 2) (w t cfg : Nat) :
    run3 (step v z s a m) w t cfg =
      let p := decode (w-1)
      let i := inspectWord p.2 0
      let h := inspectWord t (w-(i+1))
      let g := inspectWord t (w-(inspectWord p.2 1+1))
      if p.1 = 0 then test v i cfg else if p.1 = 1 then z else
      if p.1 = 2 then unary s h else if p.1 = 3 then test a h g else test m h g := by
  unfold run3 step
  simp only [testTagRun,runOne,runTwo,fieldRunSource,priorEval,Aperture.Code.runConstant,PR.eval]
  rfl

def result (f : NumTm → A) (w r : Nat) := ∀ t : NumTm, number t = w → r = code (f t)

theorem exactStep (v : Nat → A) (z : A) (s : A → A) (a m : A → A → A)
    (cfg : Nat) (vv : PR 2) (ss : PR 1) (aa mm : PR 2)
    (varEq : ∀ i, test vv i cfg = code (v i)) (sEq : ∀ x, unary ss (code x) = code (s x))
    (aEq : ∀ x y, test aa (code x) (code y) = code (a x y))
    (mEq : ∀ x y, test mm (code x) (code y) = code (m x y))
    (w t : Nat) (sub : OnTable (result (fold v z s a m)) w t) :
    result (fold v z s a m) w (run3 (step vv (code z) ss aa mm) w t cfg) := by
  intro b e
  subst w
  rw [step_run]
  have below (tag : Nat) (xs : List Nat) (q : NumTm) (p : number b = node tag xs)
      (h : number q ∈ xs) := by
    have lt : number q < number b := by rw [p]; exact nodeArgSmaller h
    simpa only [p] using sub _ lt q rfl
  cases b with
  | var i => simp [number,decodeNode,packVec,inspectVec,fold,varEq]
  | zero => simp [number,decodeNode,packVec,fold]
  | succ x =>
    have h := below 2 [number x] x rfl (by simp)
    simp [number,decodeNode,packVec,inspectVec,fold,h,sEq]
  | add x y =>
    have h := below 3 [number x,number y] x rfl (by simp)
    have g := below 3 [number x,number y] y rfl (by simp)
    simp [number,decodeNode,packVec,inspectVec,fold,h,g,aEq]
  | mul x y =>
    have h := below 4 [number x,number y] x rfl (by simp)
    have g := below 4 [number x,number y] y rfl (by simp)
    simp [number,decodeNode,packVec,inspectVec,fold,h,g,mEq]

def read (v : X → Nat → A) (z : A) (s : A → A) (a m : A → A → A)
    (vv : Rep (fun p : Nat × X => encode p.1 (u p.2)) (fun p => v p.2 p.1))
    (ss : Rep code s) (aa : Rep code (fun p : A × A => a p.1 p.2))
    (mm : Rep code (fun p : A × A => m p.1 p.2)) {t : X → NumTm} (f : Rep u t) :
    Rep u (fun x => fold (v x) z s a m (t x)) := by
  let b := step (binary vv.out.pr) (code z) ss.out.pr (binary aa.out.pr) (binary mm.out.pr)
  refine ⟨f.out.combine (input u) (appendAt b) ?_⟩
  intro x
  refine courseAtExact b (u x) (result (fold (v x) z s a m)) ?_ _ (t x) rfl
  exact exactStep (v x) z s a m (u x) _ _ _ _
    (fun i => (binary_run _ _ _).trans (vv.out.run (i,x))) ss.out.run
    (fun i j => (binary_run _ _ _).trans (aa.out.run (i,j)))
    (fun i j => (binary_run _ _ _).trans (mm.out.run (i,j)))

#print axioms read
end NumFold

end StockSponsor.Static
