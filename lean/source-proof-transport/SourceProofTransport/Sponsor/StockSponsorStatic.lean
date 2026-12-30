import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles
import PaidScripts.Graph.Numeric

/-!
**Search terms** · static provider compilation | primitive recursive words |
partial success domain | inherited scope | noninjective projection

An index can carry mathematical invariants about the original provider
including successful selection. Its input word is specified separately.
The *only* data read by the extracted PR term are that word.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static

open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (E unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode walk walkAfterFirst walkFixed iteratePR runIteratePR)

variable {X Y Z : Type} {u v w t : X → Nat} {a b c d i j n : Nat}


structure Calc {X : Type} (input output : X → Nat) where
  pr : E
  run : ∀ x, unary pr (input x) = output x

theorem one_run (p q : E) (s : Nat) : unary (one p q) s = unary p (unary q s) :=
  Aperture.Code.runOne _ _ _

theorem two_run (p : PR 2) (q r : E) (s : Nat) :
    unary (two p q r) s = test p (unary q s) (unary r s) :=
  Aperture.Code.runTwo _ _ _ _

def input (u : X → Nat) : Calc u u := ⟨.proj 0, fun _ => rfl⟩

def K (n : Nat) : Calc u (fun _ => n) := ⟨constant n, fun _ => Aperture.Code.constEq _ _⟩

def Calc.atMap (f : Calc u v) (g : Y → X) :
    Calc (fun y => u (g y)) (fun y => v (g y)) := ⟨f.pr, fun y => f.run (g y)⟩

def Calc.change (f : Calc u v) (eq : ∀ x, v x = w x) : Calc u w :=
  ⟨f.pr,fun x => (f.run x).trans (eq x)⟩

def Calc.before {p : Y → Nat} (f : Calc u v) (g : Y → X)
    (h : Calc p (fun y => u (g y))) : Calc p (fun y => v (g y)) :=
  ⟨one f.pr h.pr,fun y => by rw [one_run,h.run,f.run]⟩

def Calc.map (f : Calc u v) (p : E) (eq : ∀ x, unary p (v x) = w x) : Calc u w :=
  ⟨one p f.pr,fun x => by rw [one_run,f.run,eq]⟩

def Calc.combine (f : Calc u v) (g : Calc u w) (p : PR 2)
    (eq : ∀ x, test p (v x) (w x) = t x) : Calc u t :=
  ⟨two p f.pr g.pr,fun x => by rw [two_run,f.run,g.run,eq]⟩

def Calc.zip (f : Calc u v) (g : Calc u w) : Calc u (fun x => encode (v x) (w x)) :=
  ⟨pair f.pr g.pr,fun x => by simp only [clock_code,f.run,g.run]⟩

def Calc.fst (f : Calc u (fun x => encode (v x) (w x))) : Calc u v :=
  ⟨left f.pr,fun x => by simp only [clock_code,f.run]⟩

def Calc.snd (f : Calc u (fun x => encode (v x) (w x))) : Calc u w :=
  ⟨right f.pr,fun x => by simp only [clock_code,f.run]⟩

def Calc.succ (f : Calc u v) : Calc u (fun x => v x + 1) :=
  ⟨inc f.pr,fun x => by simp only [clock_code,f.run]⟩

def Calc.plus (f : Calc u v) (g : Calc u w) : Calc u (fun x => v x+w x) :=
  ⟨add f.pr g.pr,fun x => by simp only [clock_code,f.run,g.run]⟩

def Calc.minus (f : Calc u v) (g : Calc u w) : Calc u (fun x => v x-w x) :=
  ⟨sub f.pr g.pr,fun x => by simp only [clock_code,f.run,g.run]⟩

def Calc.pick (f : Calc u v) (g : Calc u w) {q : X → Nat} (l : Calc u t) (r : Calc u q) :
    Calc u (fun x => if v x = w x then t x else q x) :=
  ⟨eqIf f.pr g.pr l.pr r.pr,fun x => by simp only [clock_code,f.run,g.run,l.run,r.run]⟩

def Calc.len {l : X → List Nat} (f : Calc u (fun x => vec (l x))) :
    Calc u (fun x => (l x).length) :=
  f.map StockIndexedUnifiedPRRawRoles.lenPR (fun _ => StockIndexedUnifiedPRRawRoles.lenExact _)

def Calc.cons {l : X → List Nat} (f : Calc u v) (g : Calc u (fun x => vec (l x))) :
    Calc u (fun x => vec (v x :: l x)) :=
  ⟨consCode f.pr g.pr, fun x => by simp only [clock_code,f.run,g.run,vec]⟩

def Calc.rest {l : X → List Nat} (f : Calc u (fun x => vec (v x :: l x))) :
    Calc u (fun x => vec (l x)) := ⟨tl f.pr,fun x => by simp only [clock_code,f.run,vec]⟩

def Calc.top {l : X → List Nat} (f : Calc u (fun x => vec (v x :: l x))) :
    Calc u v := ⟨hd f.pr,fun x => by simp only [clock_code,f.run,vec]⟩

def Calc.node {l : X → List Nat} (k : Nat) (f : Calc u (fun x => vec (l x))) :
    Calc u (fun x => nodeCode k (l x)) := ((K k).zip f).succ

def Calc.atField (f : Calc u v) (i : Nat) :
    Calc u (fun x => StockIndexedUnifiedPRArithmetic.inspectWord (v x) i) :=
  ⟨StockIndexedUnifiedPRArithmetic.field f.pr i, fun x => by
    unfold unary
    rw [StockIndexedUnifiedPRArithmetic.fieldRun]
    exact congrArg (fun a => StockIndexedUnifiedPRArithmetic.inspectWord a i) (f.run x)⟩

#print axioms Calc.before
#print axioms Calc.atField

end StockSponsor.Static
