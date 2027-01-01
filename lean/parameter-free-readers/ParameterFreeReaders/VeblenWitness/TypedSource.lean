import ParameterFreeReaders.ChronologicalLevel

namespace ParameterFreeReaders.VeblenWitness
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

abbrev arrow := Ty.arr
local infixr:60 " ⇒ " => arrow
abbrev N : Ty := .nat
abbrev R : Ty := .var 0
abbrev body (a : Ty) := a ⇒ (a ⇒ a) ⇒ ((N ⇒ a) ⇒ a) ⇒ a
abbrev O : Ty := .all (body R)
abbrev H : Ty := O ⇒ O
abbrev Family : Ty := N ⇒ H
abbrev Susp : Ty := N ⇒ N

structure Expr (Γ : List Ty) (a : Ty) where
  term : Term
  typed : LevelTyped 1 Γ term a

def Expr.var {Γ : List Ty} (i : Nat) (a : Ty)
    (hi : Γ[i]? = some a) (ha : AtLevel 1 a) : Expr Γ a :=
  ⟨.var i, .var hi ha⟩

def Expr.num {Γ : List Ty} (n : Nat) : Expr Γ N := ⟨.num n,.num⟩
def Expr.draw {Γ : List Ty} : Expr Γ N := ⟨.draw,.draw⟩
def Expr.lam {Γ : List Ty} {a b : Ty} (ha : AtLevel 1 a)
    (t : Expr (a::Γ) b) : Expr Γ (a⇒b) := ⟨.lam t.term,.lam ha t.typed⟩
def Expr.app {Γ : List Ty} {a b : Ty} (f : Expr Γ (a⇒b)) (x : Expr Γ a) :
    Expr Γ b := ⟨.app f.term x.term,.app f.typed x.typed⟩
def Expr.gen {Γ : List Ty} {a : Ty} (hc : a.closedAt 1) (hl : a.level+1≤1)
    (t : Expr (Γ.map (Ty.rename Nat.succ)) a) : Expr Γ (.all a) :=
  ⟨.gen t.term,.gen hc hl t.typed⟩
def Expr.spec {Γ : List Ty} {b : Ty} (a : Ty) (ha : AtLevel 1 a)
    (hb : AtLevel 1 (b.instantiate a)) (t : Expr Γ (.all b)) :
    Expr Γ (b.instantiate a) := ⟨.spec t.term,.spec ha hb t.typed⟩
def Expr.recur {Γ : List Ty} {a : Ty} (n : Expr Γ N) (z : Expr Γ a)
    (s : Expr Γ (N⇒a⇒a)) : Expr Γ a :=
  ⟨.recur n.term z.term s.term,.recur n.typed z.typed s.typed⟩
def Expr.prim {Γ : List Ty} (c : Nat) (t u : Expr Γ N) : Expr Γ N :=
  ⟨.prim c t.term u.term,.prim t.typed u.typed⟩
def Expr.closed {Γ : List Ty} {a : Ty} (t : Expr [] a) : Expr Γ a :=
  ⟨t.term,t.typed.closedInContext Γ⟩

macro "levelProof" : tactic =>
  `(tactic| simp [AtLevel,Ty.parameterFree,Ty.closedAt,Ty.level,Ty.instantiate,Ty.subst,Ty.liftSub,arrow])
macro "v!" i:term ", " a:term : term =>
  `(Expr.var $i $a (by rfl) (by levelProof))
macro "lam!" a:term ", " e:term : term =>
  `(Expr.lam (a := $a) (by levelProof) $e)
local infixl:65 " @@ " => Expr.app
def foldExpr {Γ : List Ty} {a : Ty} (ha : AtLevel 1 a)
    (t : Expr Γ O) (z : Expr Γ a) (s : Expr Γ (a⇒a))
    (l : Expr Γ ((N⇒a)⇒a)) : Expr Γ a := by
  have hb : AtLevel 1 ((body R).instantiate a) := by
    change AtLevel 1 (body a)
    exact arrowAtLevel ha (arrowAtLevel (arrowAtLevel ha ha)
      (arrowAtLevel (arrowAtLevel (arrowAtLevel (natAtLevel 1) ha) ha) ha))
  let tt : Expr Γ (body a) := Expr.spec a ha hb t
  exact Expr.app (Expr.app (Expr.app tt z) s) l

def zeroTree : Expr [] O :=
  Expr.gen (a := body R) (by levelProof) (by levelProof)
    (lam! R, lam! (R⇒R), lam! ((N⇒R)⇒R), v! 2,R)

def succTree : Expr [] H :=
  lam! O, Expr.gen (a := body R) (by levelProof) (by levelProof)
    (lam! R, lam! (R⇒R), lam! ((N⇒R)⇒R),
      (v! 1,(R⇒R)) @@
        (foldExpr (a := R) (by levelProof) (v! 3,O) (v! 2,R) (v! 1,(R⇒R)) (v! 0,((N⇒R)⇒R))))

def limitTree : Expr [] ((N⇒O)⇒O) :=
  lam! (N⇒O), Expr.gen (a := body R) (by levelProof) (by levelProof)
    (lam! R, lam! (R⇒R), lam! ((N⇒R)⇒R),
      (v! 0,((N⇒R)⇒R)) @@
        (lam! N, foldExpr (a := R) (by levelProof)
          ((v! 4,(N⇒O)) @@ (v! 0,N)) (v! 3,R) (v! 2,(R⇒R)) (v! 1,((N⇒R)⇒R))))

def addTree : Expr [] (O⇒H) :=
  lam! O, lam! O, foldExpr (a := O) (by levelProof) (v! 0,O) (v! 1,O)
    succTree.closed limitTree.closed

def timesOmegaTree : Expr [] H :=
  lam! O, limitTree.closed @@
    (lam! N, Expr.recur (v! 0,N) zeroTree.closed
      (lam! N, lam! O, addTree.closed @@ (v! 0,O) @@ (v! 3,O)))

def expTree : Expr [] H :=
  lam! O, foldExpr (a := O) (by levelProof) (v! 0,O)
    (succTree.closed @@ zeroTree.closed) timesOmegaTree.closed limitTree.closed

def commonNext : Expr [] (Family⇒H) :=
  lam! Family, lam! O, limitTree.closed @@
    (lam! N, Expr.recur (v! 0,N) (succTree.closed @@ (v! 1,O))
      (lam! N, lam! O, succTree.closed @@
        ((v! 4,Family) @@ Expr.prim 0 (v! 1,N) (Expr.num 0) @@ (v! 0,O))))

def enumTree : Expr [] (Family⇒H) :=
  lam! Family, lam! O, foldExpr (a := O) (by levelProof) (v! 0,O)
    (commonNext.closed @@ (v! 1,Family) @@ zeroTree.closed)
    (commonNext.closed @@ (v! 1,Family)) limitTree.closed

def veblenTree : Expr [] (O⇒H) :=
  lam! O, foldExpr (a := H) (by levelProof) (v! 0,O) expTree.closed
    (lam! H, enumTree.closed @@ (lam! N, v! 1,H)) enumTree.closed

def gammaTree : Expr [] O :=
  limitTree.closed @@
    (lam! N, Expr.recur (v! 0,N) (succTree.closed @@ zeroTree.closed)
      (lam! N, lam! O, veblenTree.closed @@ (v! 0,O) @@ zeroTree.closed))
def gammaSuccTree : Expr [] O := succTree.closed @@ gammaTree

def suspZero : Expr [] Susp := lam! N, Expr.num 0
def suspSucc : Expr [] (Susp⇒Susp) :=
  lam! Susp, lam! N, (v! 1,Susp) @@ Expr.draw
def suspLimit : Expr [] ((N⇒Susp)⇒Susp) :=
  lam! (N⇒Susp), lam! N, (v! 1,(N⇒Susp)) @@ Expr.draw @@ Expr.num 0

def observeTree : Expr [] (O⇒N) :=
  lam! O, foldExpr (a := Susp) (by levelProof) (v! 0,O)
    suspZero.closed suspSucc.closed suspLimit.closed @@ Expr.num 0

def gammaProgram : Expr [] N := observeTree @@ gammaTree
def gammaSuccProgram : Expr [] N := observeTree @@ gammaSuccTree

theorem gammaAccessible (op : Op) : Acc (Step op) (.eval gammaProgram.term [] .done) :=
  closedReader_accessible gammaProgram.typed.typed op
theorem gammaSuccAccessible (op : Op) : Acc (Step op) (.eval gammaSuccProgram.term [] .done) :=
  closedReader_accessible gammaSuccProgram.typed.typed op

#print axioms gammaAccessible
#print axioms gammaSuccAccessible
end ParameterFreeReaders.VeblenWitness
