
import BeeperPA.Spec

/-! Literal arithmetic syntax for Hilbert proof certificates. The eight
tags are a finite constructor Horn language. All argument equality
uses numerical syntax codes, not formula truth or ambient derivability.
Rows refer only to earlier authenticated rows. -/
namespace StairCore.ObjectCon
open BeeperPA.Spec.PA
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def pair (a b : Term) : Term :=
  let s := Term.add a b
  .succ (.add (.mul s s) a)

inductive CExpr where
  | var : Nat → CExpr
  | num : Nat → CExpr
  | pack : CExpr → CExpr → CExpr

def CExpr.term (offset : Nat) : CExpr → Term
  | .var i => .var (offset+i)
  | .num n => .num n
  | .pack a b => pair (a.term offset) (b.term offset)

def CExpr.vars : CExpr → List Nat
  | .var i => [i]
  | .num _ => []
  | .pack a b => a.vars ++ b.vars

inductive Test where
  | neq : CExpr → CExpr → Test

def tagged (k : Nat) (a : CExpr) : CExpr := CExpr.pack (.num k) a

def v : CExpr := .var 0
def w : CExpr := .var 1
def x : CExpr := .var 2
def y : CExpr := .var 3
def z : CExpr := .var 4
def p : CExpr := .var 5
def q : CExpr := .var 6
def r : CExpr := .var 7

def tv := tagged 0
def tz := tagged 1 (CExpr.num 0)
def ts := tagged 2
def ta (a b : CExpr) := tagged 3 (CExpr.pack a b)
def tm (a b : CExpr) := tagged 4 (CExpr.pack a b)
def eqn (a b : CExpr) := tagged 0 (CExpr.pack a b)
def ltn (a b : CExpr) := tagged 1 (CExpr.pack a b)
def imp (a b : CExpr) := tagged 2 (CExpr.pack a b)
def neg := tagged 3
def all (a b : CExpr) := tagged 4 (CExpr.pack a b)
def orN (a b : CExpr) := imp (neg a) b
def andN (a b : CExpr) := neg (imp a (neg b))
def iffN (a b : CExpr) := andN (imp a b) (imp b a)
def bottom : CExpr := neg (eqn tz tz)

structure Goal where
  tag : Nat
  args : List CExpr

structure Clause where
  head : Goal
  premises : List Goal := []
  tests : List Test := []

def gT (a : CExpr) := Goal.mk 1 [a]
def gF (a : CExpr) := Goal.mk 2 [a]
def gST (i s a b : CExpr) := Goal.mk 3 [i,s,a,b]
def gSF (i s a b : CExpr) := Goal.mk 4 [i,s,a,b]
def gNT (i a : CExpr) := Goal.mk 5 [i,a]
def gNF (i a : CExpr) := Goal.mk 6 [i,a]
def gS (i s a : CExpr) := Goal.mk 7 [i,s,a]
def gP (a : CExpr) := Goal.mk 8 [a]

def nz (a b : CExpr) : Test := .neq a b

def syntaxClauses : List Clause :=
  [⟨gT (tv v),[],[]⟩,⟨gT tz,[],[]⟩,⟨gT (ts v),[gT v],[]⟩,
   ⟨gT (ta v w),[gT v,gT w],[]⟩,⟨gT (tm v w),[gT v,gT w],[]⟩,
   ⟨gF (eqn v w),[gT v,gT w],[]⟩,⟨gF (ltn v w),[gT v,gT w],[]⟩,
   ⟨gF (imp v w),[gF v,gF w],[]⟩,⟨gF (neg v),[gF v],[]⟩,⟨gF (all v w),[gF w],[]⟩,
   -- variable x, replacement w, inputs v/y, outputs z/p
   ⟨gST x w (tv x) w,[gT w],[]⟩,⟨gST x w (tv v) (tv v),[gT w],[nz v x]⟩,
   ⟨gST x w tz tz,[gT w],[]⟩,⟨gST x w (ts v) (ts z),[gST x w v z],[]⟩,
   ⟨gST x w (ta v y) (ta z p),[gST x w v z,gST x w y p],[]⟩,
   ⟨gST x w (tm v y) (tm z p),[gST x w v z,gST x w y p],[]⟩,
   ⟨gSF x w (eqn v y) (eqn z p),[gST x w v z,gST x w y p],[]⟩,
   ⟨gSF x w (ltn v y) (ltn z p),[gST x w v z,gST x w y p],[]⟩,
   ⟨gSF x w (imp v y) (imp z p),[gSF x w v z,gSF x w y p],[]⟩,
   ⟨gSF x w (neg v) (neg z),[gSF x w v z],[]⟩,
   ⟨gSF x w (all x v) (all x v),[gT w,gF v],[]⟩,
   ⟨gSF x w (all y v) (all y z),[gSF x w v z],[nz y x]⟩,
   ⟨gNT x (tv v),[],[nz v x]⟩,⟨gNT x tz,[],[]⟩,
   ⟨gNT x (ts v),[gNT x v],[]⟩,⟨gNT x (ta v w),[gNT x v,gNT x w],[]⟩,
   ⟨gNT x (tm v w),[gNT x v,gNT x w],[]⟩,
   ⟨gNF x (eqn v w),[gNT x v,gNT x w],[]⟩,
   ⟨gNF x (ltn v w),[gNT x v,gNT x w],[]⟩,
   ⟨gNF x (imp v w),[gNF x v,gNF x w],[]⟩,
   ⟨gNF x (neg v),[gNF x v],[]⟩,
   ⟨gNF x (all x w),[gF w],[]⟩,⟨gNF x (all v w),[gNF x w],[nz v x]⟩,
   ⟨gS x w (eqn v y),[gT w,gT v,gT y],[]⟩,
   ⟨gS x w (ltn v y),[gT w,gT v,gT y],[]⟩,
   ⟨gS x w (imp v y),[gS x w v,gS x w y],[]⟩,
   ⟨gS x w (neg v),[gS x w v],[]⟩,
   ⟨gS x w (all x v),[gT w,gF v],[]⟩,
   ⟨gS x w (all y v),[gNT y w,gS x w v],[nz y x]⟩]

def hilbertClauses : List Clause :=
  [⟨gP q,[gP (imp p q),gP p],[]⟩,
   ⟨gP (all x p),[gP p],[]⟩,
   ⟨gP (imp p (imp q p)),[gF p,gF q],[]⟩,
   ⟨gP (imp (imp p (imp q r)) (imp (imp p q) (imp p r))),[gF p,gF q,gF r],[]⟩,
   ⟨gP (imp (imp (neg q) (neg p)) (imp p q)),[gF p,gF q],[]⟩,
   ⟨gP (imp (all x (imp p q)) (imp (all x p) (all x q))),[gF p,gF q],[]⟩,
   ⟨gP (imp p (all x p)),[gNF x p],[]⟩,
   ⟨gP (imp (all x p) q),[gS x w p,gSF x w p q],[]⟩,
   ⟨gP (eqn v v),[gT v],[]⟩,
   ⟨gP (imp (eqn v w) (imp q r)),[gS x v p,gS x w p,gSF x v p q,gSF x w p r],[]⟩,
   ⟨gP (neg (eqn (ts v) tz)),[gT v],[]⟩,
   ⟨gP (imp (eqn (ts v) (ts w)) (eqn v w)),[gT v,gT w],[]⟩,
   ⟨gP (eqn (ta v tz) v),[gT v],[]⟩,
   ⟨gP (eqn (ta v (ts w)) (ts (ta v w))),[gT v,gT w],[]⟩,
   ⟨gP (eqn (tm v tz) tz),[gT v],[]⟩,
   ⟨gP (eqn (tm v (ts w)) (ta (tm v w) v)),[gT v,gT w],[]⟩,
   ⟨gP (neg (ltn v tz)),[gT v],[]⟩,
   ⟨gP (iffN (ltn v (ts w)) (orN (ltn v w) (eqn v w))),[gT v,gT w],[]⟩,
   ⟨gP (imp q (imp (all x (imp p r)) (all x p))),
    [gS x tz p,gS x (ts (tv x)) p,gSF x tz p q,gSF x (ts (tv x)) p r],[]⟩]

def clauses : List Clause := syntaxClauses ++ hilbertClauses

abbrev shift (k : Nat) (e : CExpr) : Term := e.term k

def shiftTest : Test → Form
  | .neq a b => .neg (.eq (shift 12 a) (shift 12 b))

def railB (j : Nat) : Term := .var (1+2*j)
def railC (j : Nat) : Term := .var (2+2*j)

/-- Literal Gödel β atom with an independent binder 21. Row indices
are v0, v11 or v20; shifted local arguments use v12..v19. -/
def slot (column : Nat) (index value : Term) : Form :=
  let m := Term.succ (.mul (.succ index) (railC column))
  Form.and (.lt value m)
    (Form.bEx 21 (.succ (railB column))
      (.eq (railB column) (.add (.mul (.var 21) m) value)))

def row (index : Term) (g : Goal) : Form :=
  let args := (g.args ++ List.replicate 4 (CExpr.num 0)).take 4
  BeeperPA.Spec.TraceEncoding.conjList
    ((slot 0 index (.num g.tag)) ::
      (args.zipIdx.map (fun (arg,j) => slot (j+1) index (shift 12 arg))))

def premise (g : Goal) : Form := Form.bEx 20 (.var 11) (row (.var 20) g)

def clauseAt (c : Clause) : Form :=
  (List.range 8).foldr (fun j acc => Form.ex (12+j) acc)
    (BeeperPA.Spec.TraceEncoding.conjList
      (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise)))

def allRows : Form :=
  Form.bAll 11 (.succ (.var 0))
    (BeeperPA.Spec.TraceEncoding.disjList (clauses.map clauseAt))

def hasProofOfBottom : Form :=
  (List.range 11).foldr Form.ex (Form.and allRows (row (.var 0) (gP bottom)))

/-- Actual closed arithmetic formula in the exact Hilbert syntax.
This declaration is data, not a claim that PA derives it. -/
def ConPA : Form := Form.neg hasProofOfBottom

theorem clause_counts : syntaxClauses.length = 39 ∧ hilbertClauses.length = 19 := ⟨rfl,rfl⟩


end StairCore.ObjectCon
