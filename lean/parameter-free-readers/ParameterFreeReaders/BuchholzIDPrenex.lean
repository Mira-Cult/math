import ParameterFreeReaders.BuchholzIDFreeVars

/-! A capture-avoiding prenex transformation for the actual ordinary
NNF arithmetic/ID syntax. Quantifier lists are outermost first; the
matrix retains ordinary de Bruijn indexing. Arithmetic and row atoms,
including a distinguished oracle, are treated uniformly. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
namespace Prenex

/-- True represents a universal, false an existential quantifier. -/
def quant (q : Bool) (a : Formula) : Formula :=
  if q then .all a else .ex a

def connect (c : Bool) (a b : Formula) : Formula :=
  if c then .conj a b else .disj a b

def quantify : List Bool → Formula → Formula
  | [],a => a
  | q::qs,a => quant q (quantify qs a)

def liftRename : List Bool → (Nat→Nat) → (Nat→Nat)
  | [],f => f
  | _::qs,f => liftRename qs (renLift f)

theorem quantifyRename (qs : List Bool) (a : Formula) (f : Nat→Nat) :
    quantify qs (a.rename (liftRename qs f))=(quantify qs a).rename f := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    cases q <;> simp [quantify,quant,liftRename,Formula.rename,ih]

structure Form where
  quantifiers : List Bool
  matrix : Formula

def Form.formula (p : Form) := quantify p.quantifiers p.matrix
def Form.cons (q : Bool) (p : Form) : Form := ⟨q::p.quantifiers,p.matrix⟩
def Form.rename (p : Form) (f : Nat→Nat) : Form :=
  ⟨p.quantifiers,p.matrix.rename (liftRename p.quantifiers f)⟩

theorem Form.consFormula (q : Bool) (p : Form) :
    (p.cons q).formula=quant q p.formula := rfl
theorem Form.renameFormula (p : Form) (f : Nat→Nat) :
    (p.rename f).formula=p.formula.rename f :=
  quantifyRename _ _ _

/-- Move the right prefix outward, shifting the left operand once at
each newly enclosing binder. -/
def rightMerge (c : Bool) (a : Formula) : List Bool → Formula → Form
  | [],b => ⟨[],connect c a b⟩
  | q::qs,b => Form.cons q (rightMerge c (a.rename Nat.succ) qs b)

/-- First move the left prefix outward, shifting the free parameters
of the entire right prenex expression, not its already bound variables. -/
def merge (c : Bool) : List Bool → Formula → Form → Form
  | [],a,p => rightMerge c a p.quantifiers p.matrix
  | q::qs,a,p => Form.cons q (merge c qs a (p.rename Nat.succ))

def convert : Formula → Form
  | .arith s ts b => ⟨[],.arith s ts b⟩
  | .row i t b => ⟨[],.row i t b⟩
  | .conj a b =>
    let p:=convert a
    merge true p.quantifiers p.matrix (convert b)
  | .disj a b =>
    let p:=convert a
    merge false p.quantifiers p.matrix (convert b)
  | .all a => Form.cons true (convert a)
  | .ex a => Form.cons false (convert a)

def QF : Formula→Prop
  | .arith .. | .row .. => True
  | .conj a b | .disj a b => QF a ∧ QF b
  | .all _ | .ex _ => False

theorem qfRename (a : Formula) (f : Nat→Nat) : QF (a.rename f) ↔ QF a := by
  induction a generalizing f <;> simp [QF,Formula.rename, *]

theorem qfConnect (c : Bool) (a b : Formula) :
    QF (connect c a b) ↔ QF a ∧ QF b := by
  cases c <;> rfl

theorem rightMergeQF (c : Bool) (a b : Formula) (qs : List Bool)
    (ha : QF a) (hb : QF b) : QF (rightMerge c a qs b).matrix := by
  induction qs generalizing a with
  | nil => exact (qfConnect c a b).mpr ⟨ha,hb⟩
  | cons q qs ih =>
    exact ih _ ((qfRename a Nat.succ).mpr ha)

theorem mergeQF (c : Bool) (qs : List Bool) (a : Formula) (p : Form)
    (ha : QF a) (hp : QF p.matrix) : QF (merge c qs a p).matrix := by
  induction qs generalizing p with
  | nil => exact rightMergeQF c a p.matrix p.quantifiers ha hp
  | cons q qs ih =>
    exact ih _ ((qfRename p.matrix _).mpr hp)

theorem convertQF (a : Formula) : QF (convert a).matrix := by
  induction a with
  | arith | row => trivial
  | conj a b ha hb => exact mergeQF true _ _ _ ha hb
  | disj a b ha hb => exact mergeQF false _ _ _ ha hb
  | all a h | ex a h => exact h

/-- Exact free-variable occurrences, including repetitions, are
preserved by the reconstruction, not merely bounded by the old scope. -/
theorem bindFreeLift (xs : List Nat) (f : Nat→Nat) :
    bindFree (xs.map (renLift f))=(bindFree xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero => exact ih
    | succ x =>
      change f x :: bindFree (xs.map (renLift f)) = f x :: (bindFree xs).map f
      rw [ih]

theorem freeRename (a : Formula) (f : Nat→Nat) :
    (a.rename f).free=a.free.map f := by
  induction a generalizing f with
  | arith s ts b =>
    simp [Formula.rename,Formula.free,NTerm.free_rename,List.map_flatMap,List.flatMap_map]
  | row i t b => exact NTerm.free_rename t f
  | conj a b ha hb | disj a b ha hb =>
    simp [Formula.rename,Formula.free,ha,hb]
  | all a h | ex a h =>
    simp only [Formula.rename,Formula.free,h,bindFreeLift]

theorem bindFreeSucc (xs : List Nat) : bindFree (xs.map Nat.succ)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: bindFree (xs.map Nat.succ)=x::xs
    rw [ih]

theorem bindFreeAppend (xs ys : List Nat) :
    bindFree (xs++ys)=bindFree xs++bindFree ys := by
  simp [bindFree,List.filterMap_append]

theorem freeQuant (q : Bool) (a : Formula) : (quant q a).free=bindFree a.free := by
  cases q <;> rfl

theorem freeConnect (c : Bool) (a b : Formula) :
    (connect c a b).free=a.free++b.free := by
  cases c <;> rfl

theorem rightMergeFree (c : Bool) (a b : Formula) (qs : List Bool) :
    (rightMerge c a qs b).formula.free=a.free++(quantify qs b).free := by
  induction qs generalizing a with
  | nil => exact freeConnect c a b
  | cons q qs ih =>
    simp only [rightMerge,Form.consFormula,freeQuant,ih,freeRename,bindFreeAppend,
      bindFreeSucc,quantify]

theorem mergeFree (c : Bool) (qs : List Bool) (a : Formula) (p : Form) :
    (merge c qs a p).formula.free=(quantify qs a).free++p.formula.free := by
  induction qs generalizing p with
  | nil => exact rightMergeFree c a p.matrix p.quantifiers
  | cons q qs ih =>
    simp only [merge,Form.consFormula,freeQuant,ih,Form.renameFormula,freeRename,
      bindFreeAppend,bindFreeSucc,quantify]

theorem convertFree (a : Formula) : (convert a).formula.free=a.free := by
  induction a with
  | arith | row => rfl
  | conj a b ha hb | disj a b ha hb =>
    simp only [convert,mergeFree,Formula.free]
    change (convert a).formula.free++(convert b).formula.free=a.free++b.free
    rw [ha,hb]
  | all a h | ex a h =>
    simp [convert,Form.consFormula,freeQuant,Formula.free,h]

/-- Arithmetic/row symbol and polarity occurrences, in their original
left-to-right order. Terms are handled separately by capture-safe
renaming. In particular the distinguished oracle is neither invented
nor discarded by the transformation. -/
def atoms : Formula→List (Sum (Nat×Bool) (Nat×Bool))
  | .arith sym _ b => [.inl (sym,b)]
  | .row i _ b => [.inr (i,b)]
  | .conj a b | .disj a b => atoms a ++ atoms b
  | .all a | .ex a => atoms a

theorem atomsRename (a : Formula) (f : Nat→Nat) :
    atoms (a.rename f)=atoms a := by
  induction a generalizing f <;> simp [atoms,Formula.rename, *]

theorem atomsQuant (q : Bool) (a : Formula) :
    atoms (quant q a)=atoms a := by cases q <;> rfl

theorem atomsConnect (c : Bool) (a b : Formula) :
    atoms (connect c a b)=atoms a++atoms b := by cases c <;> rfl

theorem atomsQuantify (qs : List Bool) (a : Formula) :
    atoms (quantify qs a)=atoms a := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [quantify,atomsQuant,ih]

theorem rightMergeAtoms (c : Bool) (a b : Formula) (qs : List Bool) :
    atoms (rightMerge c a qs b).formula=atoms a++atoms b := by
  induction qs generalizing a with
  | nil => exact atomsConnect c a b
  | cons q qs ih =>
    simp only [rightMerge,Form.consFormula,atomsQuant,ih,atomsRename]

theorem mergeAtoms (c : Bool) (qs : List Bool) (a : Formula) (p : Form) :
    atoms (merge c qs a p).formula=atoms a++atoms p.formula := by
  induction qs generalizing p with
  | nil =>
    rw [merge,rightMergeAtoms]
    exact congrArg (atoms a ++ ·) (atomsQuantify _ _).symm
  | cons q qs ih =>
    simp only [merge,Form.consFormula,atomsQuant,ih,Form.renameFormula,atomsRename]

theorem convertAtomsFormula (a : Formula) : atoms (convert a).formula=atoms a := by
  induction a with
  | arith | row => rfl
  | all a ih | ex a ih =>
    simp [convert,Form.consFormula,atomsQuant,atoms,ih]
  | conj a b ha hb | disj a b ha hb =>
    simp only [convert,mergeAtoms,atoms]
    rw [←atomsQuantify (convert a).quantifiers (convert a).matrix]
    change atoms (convert a).formula++atoms (convert b).formula=_
    rw [ha,hb]

theorem convertAtoms (a : Formula) : atoms (convert a).matrix=atoms a :=
  (atomsQuantify _ _).symm.trans (convertAtomsFormula a)

/-- Lower-row scoping is precisely a restriction on the row-literal
occurrences. No extra oracle or row index can appear after conversion. -/
theorem lowerAtoms (a : Formula) (n : Nat) :
    a.lower n ↔ ∀ i b, Sum.inr (i,b)∈atoms a → i<n := by
  induction a with
  | arith sym ts b => simp [Formula.lower,atoms]
  | row j t b =>
    constructor
    · intro h i p hm
      simp only [atoms,List.mem_singleton,Sum.inr.injEq,Prod.mk.injEq] at hm
      obtain ⟨rfl,rfl⟩:=hm
      exact h
    · intro h
      exact h j b (by simp [atoms])
  | conj a b ha hb | disj a b ha hb =>
    simp only [Formula.lower,atoms,List.mem_append,ha,hb]
    constructor
    · rintro ⟨ha,hb⟩ i p (h|h)
      · exact ha i p h
      · exact hb i p h
    · intro h
      exact ⟨fun i p hi=>h i p (.inl hi),fun i p hi=>h i p (.inr hi)⟩
  | all a h | ex a h => exact h

theorem convertMatrixLowerIff (a : Formula) (n : Nat) :
    (convert a).matrix.lower n ↔ a.lower n := by
  rw [lowerAtoms,lowerAtoms,convertAtoms]

theorem convertMatrixLower (a : Formula) (n : Nat) (h : a.lower n) :
    (convert a).matrix.lower n :=
  (convertMatrixLowerIff a n).mpr h

#print axioms convertMatrixLower
#print axioms convertAtoms

end Prenex
end ParameterFreeReaders.Buchholz.ID
