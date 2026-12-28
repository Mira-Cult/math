import ArithmeticCalculus.Sorts

namespace Z3Source

/-! ### 2. Terms, formulas, lifting, and substitution -/

/-- Arithmetic terms of sort `Nat` (level 0). -/
inductive NumTm where
  | var (i : Nat)
  | zero
  | succ (t : NumTm)
  | add (a b : NumTm)
  | mul (a b : NumTm)
  deriving DecidableEq, Repr

def NumTm.numeral : Nat → NumTm
  | 0 => .zero
  | n + 1 => .succ (NumTm.numeral n)

def NumTm.wf (ctx : Ctx) : NumTm → Bool
  | .var i => ctx.allows .nat && decide (i < ctx.depth .nat)
  | .zero => ctx.allows .nat
  | .succ t => t.wf ctx
  | .add a b => a.wf ctx && b.wf ctx
  | .mul a b => a.wf ctx && b.wf ctx

def NumTm.lift (k : Nat) : NumTm → NumTm
  | .var i => if k ≤ i then .var (i + 1) else .var i
  | .zero => .zero
  | .succ t => .succ (t.lift k)
  | .add a b => .add (a.lift k) (b.lift k)
  | .mul a b => .mul (a.lift k) (b.lift k)

def NumTm.subst (k : Nat) (w : NumTm) : NumTm → NumTm
  | .var i =>
    if i = k then w
    else if k < i then .var (i - 1)
    else .var i
  | .zero => .zero
  | .succ t => .succ (NumTm.subst k w t)
  | .add a b => .add (NumTm.subst k w a) (NumTm.subst k w b)
  | .mul a b => .mul (NumTm.subst k w a) (NumTm.subst k w b)

/-- Object terms across all finite sorts: `.num t` has sort `Nat`,
and `.setVar elem i` has sort `Set elem` (level `≥ 1`). -/
inductive Tm where
  | num (t : NumTm)
  | setVar (elem : SortTy) (i : Nat)
  deriving DecidableEq, Repr

def Tm.ty : Tm → SortTy
  | .num _ => .nat
  | .setVar elem _ => .set elem

def Tm.var0 : SortTy → Tm
  | .nat => .num (.var 0)
  | .set elem => .setVar elem 0

def Tm.var (s : SortTy) (i : Nat) : Tm :=
  match s with
  | .nat => .num (.var i)
  | .set elem => .setVar elem i

def Tm.wf (ctx : Ctx) : Tm → Bool
  | .num t => t.wf ctx
  | .setVar elem i => ctx.allows (.set elem) && decide (i < ctx.depth (.set elem))

def Tm.has (ctx : Ctx) (s : SortTy) (t : Tm) : Bool :=
  t.wf ctx && decide (t.ty = s)

def Tm.lift (s : SortTy) (k : Nat) : Tm → Tm
  | .num t =>
    match s with
    | .nat => .num (t.lift k)
    | .set _ => .num t
  | .setVar elem i =>
    if s = .set elem ∧ k ≤ i then .setVar elem (i + 1) else .setVar elem i

def Tm.subst (s : SortTy) (k : Nat) (w : Tm) : Tm → Tm
  | .num t =>
    match s, w with
    | .nat, .num wn => .num (NumTm.subst k wn t)
    | _, _ => .num t
  | .setVar elem i =>
    if s = .set elem then
      if i = k then w
      else if k < i then .setVar elem (i - 1)
      else .setVar elem i
    else .setVar elem i

def under (s t : SortTy) (k : Nat) : Nat :=
  if s = t then k + 1 else k

/-- Formulas in the static finite-sort language. -/
inductive Fm where
  | bot
  | eq (s : SortTy) (x y : Tm)
  | mem (elem : SortTy) (x y : Tm)
  | neg (a : Fm)
  | imp (a b : Fm)
  | and (a b : Fm)
  | or (a b : Fm)
  | all (s : SortTy) (body : Fm)
  | ex (s : SortTy) (body : Fm)
  deriving DecidableEq, Repr

def Fm.iff (a b : Fm) : Fm := .and (.imp a b) (.imp b a)
def Fm.truth : Fm := .neg .bot
def Fm.eqN (a b : NumTm) : Fm := .eq .nat (.num a) (.num b)
def Fm.memN (t : NumTm) (x : Nat) : Fm := .mem .nat (.num t) (.setVar .nat x)
def Fm.memR (x c : Nat) : Fm := .mem .real (.setVar .nat x) (.setVar .real c)

def Fm.wf (ctx : Ctx) : Fm → Bool
  | .bot => true
  | .eq s x y => ctx.allows s && x.has ctx s && y.has ctx s
  | .mem elem x y => ctx.allows (.set elem) && x.has ctx elem && y.has ctx (.set elem)
  | .neg a => a.wf ctx
  | .imp a b | .and a b | .or a b => a.wf ctx && b.wf ctx
  | .all s body | .ex s body => ctx.allows s && body.wf (ctx.push s)

def Fm.lift (s : SortTy) (k : Nat) : Fm → Fm
  | .bot => .bot
  | .eq t x y => .eq t (x.lift s k) (y.lift s k)
  | .mem elem x y => .mem elem (x.lift s k) (y.lift s k)
  | .neg a => .neg (a.lift s k)
  | .imp a b => .imp (a.lift s k) (b.lift s k)
  | .and a b => .and (a.lift s k) (b.lift s k)
  | .or a b => .or (a.lift s k) (b.lift s k)
  | .all t body => .all t (body.lift s (under s t k))
  | .ex t body => .ex t (body.lift s (under s t k))

def Fm.subst (s : SortTy) (k : Nat) (w : Tm) : Fm → Fm
  | .bot => .bot
  | .eq t x y => .eq t (Tm.subst s k w x) (Tm.subst s k w y)
  | .mem elem x y => .mem elem (Tm.subst s k w x) (Tm.subst s k w y)
  | .neg a => .neg (Fm.subst s k w a)
  | .imp a b => .imp (Fm.subst s k w a) (Fm.subst s k w b)
  | .and a b => .and (Fm.subst s k w a) (Fm.subst s k w b)
  | .or a b => .or (Fm.subst s k w a) (Fm.subst s k w b)
  | .all t body => .all t (Fm.subst s (under s t k) (Tm.lift t 0 w) body)
  | .ex t body => .ex t (Fm.subst s (under s t k) (Tm.lift t 0 w) body)

/-- Substitute `S (var 0)` for `var 0` while keeping all ambient `Nat` variables intact. -/
def Fm.substSucc (phi : Fm) : Fm :=
  (phi.lift .nat 1).subst .nat 0 (.num (.succ (.var 0)))

/-! ### 3. Comprehension, extensionality, PA, and induction schemata -/

/-- Specification formula `∀ x : elem. x ∈ C ↔ phi[x]` under `∃ C : Set elem`.
`phi` may quantify over ALL sorts in the fragment (full impredicative comprehension). -/
def specFormula (elem : SortTy) (phi : Fm) : Fm :=
  .all elem (.iff (.mem elem (Tm.var0 elem) (.setVar elem 0)) (phi.lift (.set elem) 0))

/-- Full impredicative comprehension schema at sort `Set elem`:
`∃ C : Set elem. ∀ x : elem. x ∈ C ↔ phi[x]`. -/
def compFormula (elem : SortTy) (phi : Fm) : Fm :=
  .ex (.set elem) (specFormula elem phi)

/-- Extensionality at sort `Set elem`:
`∀ X Y : Set elem. (∀ x : elem. x ∈ X ↔ x ∈ Y) → X = Y`. -/
def extFormula (elem : SortTy) : Fm :=
  .all (.set elem) (.all (.set elem)
    (.imp
      (.all elem (.iff (.mem elem (Tm.var0 elem) (.setVar elem 1))
                       (.mem elem (Tm.var0 elem) (.setVar elem 0))))
      (.eq (.set elem) (.setVar elem 1) (.setVar elem 0))))

/-- Full mathematical induction schema on `Nat` for arbitrary formula `phi` in `ctx.push .nat`. -/
def indFormula (phi : Fm) : Fm :=
  .imp (phi.subst .nat 0 (.num .zero))
    (.imp (.all .nat (.imp phi phi.substSucc))
      (.all .nat phi))

/-- Standard Peano arithmetic axioms. -/
inductive PAAxiom where
  | succNeZero
  | succInj
  | addZero
  | addSucc
  | mulZero
  | mulSucc
  deriving DecidableEq, Repr

def PAAxiom.formula : PAAxiom → Fm
  | .succNeZero =>
      .all .nat (.neg (.eqN (.succ (.var 0)) .zero))
  | .succInj =>
      .all .nat (.all .nat (.imp (.eqN (.succ (.var 1)) (.succ (.var 0))) (.eqN (.var 1) (.var 0))))
  | .addZero =>
      .all .nat (.eqN (.add (.var 0) .zero) (.var 0))
  | .addSucc =>
      .all .nat (.all .nat (.eqN (.add (.var 1) (.succ (.var 0))) (.succ (.add (.var 1) (.var 0)))))
  | .mulZero =>
      .all .nat (.eqN (.mul (.var 0) .zero) .zero)
  | .mulSucc =>
      .all .nat (.all .nat (.eqN (.mul (.var 1) (.succ (.var 0))) (.add (.mul (.var 1) (.var 0)) (.var 1))))

end Z3Source
