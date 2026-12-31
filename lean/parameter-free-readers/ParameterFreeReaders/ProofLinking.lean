import ParameterFreeReaders.ArithmeticRules

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- Discharge a finite source axiom roster, latest entries innermost.
The resulting proof is ordinary finite first-order derivation data. -/
def dischargeFormula : List Formula → Formula → Formula
  | [], p => p
  | a::as, p => dischargeFormula as (.imp a p)

def Proof.discharge : (Γ : List Formula) → {p : Formula} →
    Proof Γ p → Proof [] (dischargeFormula Γ p)
  | [], _, d => d
  | _::Γ, _, d => Proof.discharge Γ (.impI d)

theorem Proof.dischargeNeed {Γ p} (d : Proof Γ p) :
    (Proof.discharge Γ d).need = d.need := by
  induction Γ generalizing p with
  | nil => rfl
  | cons a Γ ih => exact ih (.impI d)

/-- Install literal axiom programs by applying the discharged
proof program to them in the corresponding order. -/
def install : List Term → Term → Term
  | [], t => t
  | a::as, t => .app (install as t) a

def CheckedRoster (m : Nat) (A : Nat → Ty) : List Formula → List Term → Prop
  | [],[] => True
  | q::Γ,t::ts => LevelTyped m [] t (q.readerType A) ∧ CheckedRoster m A Γ ts
  | _,_ => False

def RealizingRoster (op : Op) (R : Candidate) (A : AtomReal) (ν : Nat → Nat) :
    List Formula → List Term → Prop
  | [],[] => True
  | q::Γ,t::ts => RealComp op (q.real op R A ν) t [] ∧ RealizingRoster op R A ν Γ ts
  | _,_ => False

theorem installLevelTyped {m A Γ ts p t}
    (h : LevelTyped m [] t ((dischargeFormula Γ p).readerType A))
    (hs : CheckedRoster m A Γ ts) :
    LevelTyped m [] (install ts t) (p.readerType A) := by
  induction Γ generalizing ts p with
  | nil => cases ts with
    | nil => exact h
    | cons a as => exact False.elim hs
  | cons q Γ ih =>
    cases ts with
    | nil => exact False.elim hs
    | cons a as =>
      exact .app (ih h hs.2) hs.1

theorem installReal {op R A ν Γ ts p t}
    (h : RealComp op ((dischargeFormula Γ p).real op R A ν) t [])
    (hs : RealizingRoster op R A ν Γ ts) :
    RealComp op (p.real op R A ν) (install ts t) [] := by
  induction Γ generalizing ts p with
  | nil => cases ts with
    | nil => exact h
    | cons a as => exact False.elim hs
  | cons q Γ ih =>
    cases ts with
    | nil => exact False.elim hs
    | cons a as =>
      exact evalApp (ih h hs.2) hs.1

/-- The complete linked program is executable recursion on the actual
proof and the literal axiom programs, without any proof search. -/
def Proof.linked {Γ p} (d : Proof Γ p) (axioms : List Term) : Term :=
  install axioms ((Proof.discharge Γ d).compile id id)

theorem Proof.linkedLevelTyped {m A Γ p} (d : Proof Γ p) (hn : d.need=0)
    (h : ∀ s, AtLevel m (A s)) {ts : List Term} (hs : CheckedRoster m A Γ ts) :
    LevelTyped m [] (d.linked ts) (p.readerType A) :=
  installLevelTyped ((Proof.discharge Γ d).compileClosedLevelTyped ((d.dischargeNeed).trans hn) A h) hs

theorem Proof.linkedReal {op R A ν Γ p} (d : Proof Γ p) (hn : d.need=0)
    {ts : List Term} (hs : RealizingRoster op R A ν Γ ts) :
    RealComp op (p.real op R A ν) (d.linked ts) [] :=
  installReal ((Proof.discharge Γ d).compileClosedReal ((d.dischargeNeed).trans hn) op R A ν) hs

#print axioms Proof.linkedLevelTyped
#print axioms Proof.linkedReal

end ParameterFreeReaders.ObjectID
