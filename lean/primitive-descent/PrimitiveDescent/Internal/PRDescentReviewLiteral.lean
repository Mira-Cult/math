import PrimitiveDescent.Internal.PRDescentReviewStructural

/-! Literal schematic values for the checker and for the 0 = 1 wrapper. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
/-- Constants for the finite schematic formulas are constructed from their
    syntax, not as unary repetitions up to the Gödel number of the formula. -/
def nLit : NumTm → E
  | .var i => pair (constant 0) (constant i)
  | .zero => pair (constant 1) (constant 0)
  | .succ a => pair (constant 2) (nLit a)
  | .add a b => pair (constant 3) (pair (nLit a) (nLit b))
  | .mul a b => pair (constant 4) (pair (nLit a) (nLit b))

def tLit : Tm → E
  | .num n => pair (constant 0) (nLit n)
  | .setVar s i => pair (constant (s.level+1)) (constant i)

def fLit : Fm → E
  | .bot => constant 0
  | .eq s x y => pair (constant 1) (pair (constant s.level) (pair (tLit x) (tLit y)))
  | .mem s x y => pair (constant 2) (pair (constant s.level) (pair (tLit x) (tLit y)))
  | .neg a => pair (constant 3) (fLit a)
  | .imp a b => pair (constant 4) (pair (fLit a) (fLit b))
  | .and a b => pair (constant 5) (pair (fLit a) (fLit b))
  | .or a b => pair (constant 6) (pair (fLit a) (fLit b))
  | .all s a => pair (constant 7) (pair (constant s.level) (fLit a))
  | .ex s a => pair (constant 8) (pair (constant s.level) (fLit a))

@[clock_code] theorem nLit_ok (n : NumTm) (z : Nat) : unary (nLit n) z = num n := by
  induction n <;> simp_all only [clock_code,nLit,num]
@[clock_code] theorem tLit_ok (t : Tm) (z : Nat) : unary (tLit t) z = term t := by
  cases t <;> simp only [clock_code,tLit,term]
@[clock_code] theorem fLit_ok (a : Fm) (z : Nat) : unary (fLit a) z = form a := by
  induction a <;> simp_all only [clock_code,fLit,form] <;> rfl

def sideLit (l : List Fm) := l.foldr (fun a x => consCode (fLit a) x) fail
@[clock_code] theorem sideLit_ok (l : List Fm) (z : Nat) : unary (sideLit l) z = side l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [show sideLit (a::t) = consCode (fLit a) (sideLit t) by rfl];simp only [clock_code,ih,sideCons]

def seqLit (q : Seq) := pair (sideLit q.ant) (sideLit q.suc)
@[clock_code] theorem seqLit_ok (q : Seq) (z : Nat) : unary (seqLit q) z = sequent q := by
  simp only [seqLit,clock_code,seqPair]

def lit (r : Nat) (d x y : E) := pair (constant r) (pair d (pair x y))
@[clock_code] theorem lit_ok (r : Nat) (d x y : E) (z : Nat) :
    unary (lit r d x y) z = node r (unary d z) (unary x z) (unary y z) := by
  simp only [lit,clock_code,node]

def pLit : Pf → E
  | .id a => lit 1 (fLit a) fail fail
  | .botL => lit 2 fail fail fail
  | .wkL a p => lit 3 (fLit a) (pLit p) fail
  | .wkR a p => lit 4 (fLit a) (pLit p) fail
  | .ctrL p => lit 5 fail (pLit p) fail
  | .ctrR p => lit 6 fail (pLit p) fail
  | .unfocusL i p => lit 7 (constant i) (pLit p) fail
  | .unfocusR i p => lit 8 (constant i) (pLit p) fail
  | .cut a p q => lit 9 (fLit a) (pLit p) (pLit q)
  | .negL p => lit 10 fail (pLit p) fail
  | .negR p => lit 11 fail (pLit p) fail
  | .impL p q => lit 12 fail (pLit p) (pLit q)
  | .impR p => lit 13 fail (pLit p) fail
  | .andL1 a p => lit 14 (fLit a) (pLit p) fail
  | .andL2 a p => lit 15 (fLit a) (pLit p) fail
  | .andR p q => lit 16 fail (pLit p) (pLit q)
  | .orL p q => lit 17 fail (pLit p) (pLit q)
  | .orR1 a p => lit 18 (fLit a) (pLit p) fail
  | .orR2 a p => lit 19 (fLit a) (pLit p) fail
  | .allL s a t p => lit 20 (pair (constant s.level) (pair (fLit a) (tLit t))) (pLit p) fail
  | .allR s a r p => lit 21 (pair (constant s.level) (pair (fLit a) (seqLit r))) (pLit p) fail
  | .exR s a t p => lit 22 (pair (constant s.level) (pair (fLit a) (tLit t))) (pLit p) fail
  | .exL s a r p => lit 23 (pair (constant s.level) (pair (fLit a) (seqLit r))) (pLit p) fail
  | .comp s a => lit 24 (pair (constant s.level) (fLit a)) fail fail
  | .ext s => lit 25 (constant s.level) fail fail
  | .ind a => lit 26 (fLit a) fail fail
  | .eqRefl s t => lit 27 (pair (constant s.level) (tLit t)) fail fail
  | .eqSubst s t u a => lit 28 (pair (constant s.level) (pair (tLit t) (pair (tLit u) (fLit a)))) fail fail
  | .pa x => lit 29 (constant (axiomNo x)) fail fail

@[clock_code] theorem pLit_ok (p : Pf) (z : Nat) : unary (pLit p) z = proof p := by
  induction p <;> simp_all only [clock_code,pLit,proof]

#print axioms fLit_ok
#print axioms pLit_ok
end DescentReview.Q
