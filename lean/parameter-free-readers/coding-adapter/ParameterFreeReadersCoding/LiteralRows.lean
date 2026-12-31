
import ParameterFreeReaders.ObjectID
import ParameterFreeReadersCoding.BuchholzEnumeration

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code

def Argument.denote (ν : Nat → Nat) : Argument → Nat
  | .var i => ν i
  | .lit n => n

def extend (n : Nat) (ν : Nat → Nat) : Nat → Nat
  | 0 => n
  | i+1 => ν i

abbrev Interpretation := Nat → List Nat → Prop

def Holds (S : Interpretation) (ν : Nat → Nat) : Formula → Prop
  | .atom i xs => S i (xs.map (Argument.denote ν))
  | .bot => False
  | .imp p q => Holds S ν p → Holds S ν q
  | .all p => ∀ n, Holds S (extend n ν) p

def Formula.neg (p : Formula) := Formula.imp p .bot
def Formula.conj (p q : Formula) := (Formula.imp p q.neg).neg
def Formula.top := Formula.imp .bot .bot

theorem holdsConj (S : Interpretation) (ν : Nat → Nat) (p q : Formula) :
    Holds S ν (p.conj q) ↔ Holds S ν p ∧ Holds S ν q := by
  classical
  change ¬(Holds S ν p → ¬Holds S ν q) ↔ _
  by_cases hp : Holds S ν p <;> by_cases hq : Holds S ν q <;> simp [hp,hq]

theorem denotesRename (ν r : Nat → Nat) (a : Argument) :
    (a.rename r).denote ν = a.denote (ν ∘ r) := by cases a <;> rfl

theorem holdsRename (S : Interpretation) (ν r : Nat → Nat) (p : Formula) :
    Holds S ν (p.rename r) ↔ Holds S (ν ∘ r) p := by
  induction p generalizing ν r with
  | atom s xs =>
    simp [Holds,Formula.rename,List.map_map,Function.comp_def,denotesRename]
  | bot => rfl
  | imp p q ip iq => simp [Holds,Formula.rename,ip,iq]
  | all p ih =>
    simp only [Holds,Formula.rename]
    apply forall_congr'
    intro n
    rw [ih]
    have eq : extend n ν ∘ liftRen r=extend n (ν ∘ r) := by
      funext i; cases i <;> rfl
    rw [eq]

def rowSymbol (i : Nat) : Nat := i+4

/-- Distinct symbols for the actual literal numerical primitive
predicates and the successive inductively defined unary predicates. -/
def rowAtom (i : Nat) (a : Argument) : Formula := .atom (rowSymbol i) [a]
def legalAtom (a : Argument) : Formula := .atom 0 [a]
def OAtom (i : Nat) (a : Argument) : Formula := .atom 1 [.lit i,a]
def FAtom (i : Nat) (t u : Argument) : Formula := .atom 2 [.lit i,t,u]
def ltAtom (u t : Argument) : Formula := .atom 3 [u,t]

/-- Only the row predicates are interpreted by external predicates;
the arithmetic symbols use the literal, verified primitive-recursive
programs from BuchholzLegality and BuchholzGenerators. -/
def arithmeticModel (P : Nat → Buchholz.Term → Prop) : Interpretation
  | 0,[t] => unary Buchholz.legalPR t=1
  | 1,[i,t] => test Buchholz.OPR i t=1
  | 2,[i,t,u] => Buchholz.eval3 Buchholz.firstGeneratorPR t i u=1
  | 3,[u,t] => test Buchholz.comparePR u t=1
  | i+4,[t] => P i (Buchholz.uncode t)
  | _,_ => False

theorem holdsRow (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (i : Nat) (a : Argument) :
    Holds (arithmeticModel P) ν (rowAtom i a) ↔ P i (Buchholz.uncode (a.denote ν)) := by
  unfold rowAtom rowSymbol Holds
  simp only [List.map_cons,List.map_nil]
  rfl

theorem holdsLegal (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (a : Argument) :
    Holds (arithmeticModel P) ν (legalAtom a) ↔ Buchholz.Legal (Buchholz.uncode (a.denote ν)) :=
  Buchholz.legalPRExact _

theorem holdsO (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (i : Nat) (a : Argument) :
    Holds (arithmeticModel P) ν (OAtom i a) ↔ Buchholz.O i (Buchholz.uncode (a.denote ν)) := by
  classical
  change test Buchholz.OPR i (a.denote ν)=1 ↔ _
  rw [Buchholz.OPRExact]
  by_cases h : Buchholz.O i (Buchholz.uncode (a.denote ν)) <;> simp [h]

theorem holdsF (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (i : Nat) (t u : Argument) :
    Holds (arithmeticModel P) ν (FAtom i t u) ↔
      Buchholz.uncode (u.denote ν)∈Buchholz.F i (Buchholz.uncode (t.denote ν)) := by
  change Buchholz.eval3 Buchholz.firstGeneratorPR (t.denote ν) i (u.denote ν)=1 ↔ _
  rw [Buchholz.firstGeneratorPRExact]
  by_cases h : Buchholz.uncode (u.denote ν)∈Buchholz.F i (Buchholz.uncode (t.denote ν)) <;> simp [h]

theorem holdsLT (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (u t : Argument) :
    Holds (arithmeticModel P) ν (ltAtom u t) ↔
      Buchholz.LT (Buchholz.uncode (u.denote ν)) (Buchholz.uncode (t.denote ν)) := by
  change test Buchholz.comparePR (u.denote ν) (t.denote ν)=1 ↔ _
  rw [Buchholz.comparePRExact]
  unfold Buchholz.beforeCode
  rw [← Buchholz.before_iff]
  cases Buchholz.before (Buchholz.uncode (u.denote ν)) (Buchholz.uncode (t.denote ν)) <;> simp

def priorRows : Nat → Formula
  | 0 => Formula.top
  | j+1 => (priorRows j).conj
      (.all (.imp (FAtom j (.var 1) (.var 0)) (rowAtom j (.var 0))))

/-- Actual arithmetical M_i(t) of Article 6, with one free numerical
variable (code of t) and earlier inductive predicate atoms. -/
def guard (i : Nat) : Formula :=
  (legalAtom (.var 0)).conj ((OAtom i (.var 0)).conj (priorRows i))

def orderTemplate : Formula := ltAtom (.var 0) (.var 1)

theorem priorRowsExact (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (i : Nat) :
    Holds (arithmeticModel P) ν (priorRows i) ↔
      ∀ j<i, ∀ u, u∈Buchholz.F j (Buchholz.uncode (ν 0)) → P j u := by
  induction i with
  | zero => simp [priorRows,Formula.top,Holds]
  | succ i ih =>
    rw [priorRows,holdsConj,ih]
    change (_ ∧ ∀ n, Holds (arithmeticModel P) (extend n ν) (FAtom i (.var 1) (.var 0)) →
      Holds (arithmeticModel P) (extend n ν) (rowAtom i (.var 0))) ↔ _
    simp only [holdsF,holdsRow,Argument.denote,extend]
    constructor
    · intro h j hj u hu
      by_cases hji : j<i
      · exact h.1 j hji u hu
      · have he : j=i := by omega
        subst j
        simpa [Buchholz.uncode_code] using h.2 (Buchholz.code u) (by simpa [Buchholz.uncode_code] using hu)
    · intro h
      exact ⟨fun j hj => h j (by omega),fun n hu => h i (by omega) _ hu⟩

theorem guardExact (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (i : Nat) :
    Holds (arithmeticModel P) ν (guard i) ↔ Buchholz.M P i (Buchholz.uncode (ν 0)) := by
  unfold guard Buchholz.M
  rw [holdsConj,holdsConj,holdsLegal,holdsO,priorRowsExact]
  rfl

def rowBody (i : Nat) : Formula :=
  (guard i).conj (predecessors (guard i) orderTemplate (rowAtom i (.var 0)))

/-- Literal formula-level interpretation of the positive operator:
all current-row occurrences enter only along the predecessor clause.
Earlier row predicates in M_i are independent parameters. -/
theorem rowBodyExact (P : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (i : Nat) :
    Holds (arithmeticModel P) ν (rowBody i) ↔
      Buchholz.M P i (Buchholz.uncode (ν 0)) ∧
      ∀ u, Buchholz.LT u (Buchholz.uncode (ν 0)) → Buchholz.M P i u → P i u := by
  unfold rowBody
  rw [holdsConj,guardExact]
  apply and_congr_right
  intro _
  unfold predecessors underY orderTemplate
  change (∀ n, Holds (arithmeticModel P) (extend n ν) (ltAtom (.var 0) (.var 1)) →
    Holds (arithmeticModel P) (extend n ν) ((guard i).rename (liftRen Nat.succ)) →
    Holds (arithmeticModel P) (extend n ν) ((rowAtom i (.var 0)).rename (liftRen Nat.succ))) ↔ _
  simp only [holdsLT,holdsRename,guardExact,holdsRow,Argument.denote,Function.comp_apply,liftRen,extend]
  constructor
  · intro h u hu hm
    simpa [Buchholz.uncode_code] using h (Buchholz.code u)
      (by simpa [Buchholz.uncode_code] using hu) (by simpa [Buchholz.uncode_code] using hm)
  · intro h n
    exact h _

theorem actualRowTI (i : Nat) (Q : Formula) :
    Derives [leastness (guard i) orderTemplate (rowAtom i (.var 0)) (guard i),
      leastness (guard i) orderTemplate (rowAtom i (.var 0)) (.imp (rowAtom i (.var 0)) Q)]
      (.imp (progress (rowAtom i (.var 0)) orderTemplate Q) (subset (rowAtom i (.var 0)) Q)) :=
  rowTI _ _ _ _

#print axioms guardExact
#print axioms rowBodyExact
#print axioms actualRowTI

end ParameterFreeReaders.ObjectID



namespace ParameterFreeReaders.ObjectID

/-- Syntactic absence of every row name at or above the given stage. -/
def AvoidFrom (i : Nat) : Formula → Prop
  | .atom s _ => s<rowSymbol i
  | .bot => True
  | .imp p q => AvoidFrom i p ∧ AvoidFrom i q
  | .all p => AvoidFrom i p

def PositiveAt (i : Nat) (pol : Bool) : Formula → Prop
  | .atom s _ => s≠rowSymbol i ∨ pol=true
  | .bot => True
  | .imp p q => PositiveAt i (!pol) p ∧ PositiveAt i pol q
  | .all p => PositiveAt i pol p

theorem avoidRename {i : Nat} {p : Formula} (h : AvoidFrom i p) (r : Nat → Nat) :
    AvoidFrom i (p.rename r) := by
  induction p generalizing r with
  | atom => exact h
  | bot => trivial
  | imp p q ip iq => exact ⟨ip h.1 r,iq h.2 r⟩
  | all p ih => exact ih h _

theorem avoidMono {i j : Nat} (h : i≤j) {p : Formula} (hp : AvoidFrom i p) :
    AvoidFrom j p := by
  induction p with
  | atom s xs =>
    change s<rowSymbol i at hp
    change s<rowSymbol j
    unfold rowSymbol at hp ⊢
    omega
  | bot => trivial
  | imp p q ip iq => exact ⟨ip hp.1,iq hp.2⟩
  | all p ih => exact ih hp

theorem avoidPositive {i : Nat} {p : Formula} (h : AvoidFrom i p) (pol : Bool) :
    PositiveAt i pol p := by
  induction p generalizing pol with
  | atom s xs =>
    change s<rowSymbol i at h
    exact Or.inl (by omega)
  | bot => trivial
  | imp p q ip iq => exact ⟨ip h.1 (!pol),iq h.2 pol⟩
  | all p ih => exact ih h pol

theorem avoidConj {i : Nat} {p q : Formula} (hp : AvoidFrom i p) (hq : AvoidFrom i q) :
    AvoidFrom i (p.conj q) := ⟨⟨hp,hq,True.intro⟩,True.intro⟩

theorem positiveConj {i : Nat} {p q : Formula} (hp : PositiveAt i true p)
    (hq : PositiveAt i true q) : PositiveAt i true (p.conj q) :=
  ⟨⟨hp,hq,True.intro⟩,True.intro⟩

theorem priorRowsAvoid (i : Nat) : AvoidFrom i (priorRows i) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    apply avoidConj (avoidMono (by omega) ih)
    change (2<rowSymbol (i+1)) ∧ rowSymbol i<rowSymbol (i+1)
    exact ⟨by unfold rowSymbol; omega,by unfold rowSymbol; omega⟩

theorem guardAvoid (i : Nat) : AvoidFrom i (guard i) := by
  apply avoidConj
  · change 0<rowSymbol i; unfold rowSymbol; omega
  · apply avoidConj
    · change 1<rowSymbol i; unfold rowSymbol; omega
    · exact priorRowsAvoid i

/-- Current inductive predicate appears only positively, in the exact
literal operator whose arithmetic interpretation was checked above. -/
theorem rowBodyPositive (i : Nat) : PositiveAt i true (rowBody i) := by
  apply positiveConj (avoidPositive (guardAvoid i) true)
  change (3≠rowSymbol i ∨ false=true) ∧
      PositiveAt i false (underY (guard i)) ∧
      (rowSymbol i≠rowSymbol i ∨ true=true)
  exact ⟨Or.inl (by unfold rowSymbol; omega),
    avoidPositive (avoidRename (guardAvoid i) (liftRen Nat.succ)) false,Or.inr rfl⟩

theorem guardExtensional {P Q : Nat → Buchholz.Term → Prop} (i : Nat)
    (h : ∀ j<i, ∀ t, P j t ↔ Q j t) (t : Buchholz.Term) :
    Buchholz.M P i t ↔ Buchholz.M Q i t := by
  constructor
  · intro hp
    exact ⟨hp.1,hp.2.1,fun j hj u hu => (h j hj u).mp (hp.2.2 j hj u hu)⟩
  · intro hq
    exact ⟨hq.1,hq.2.1,fun j hj u hu => (h j hj u).mpr (hq.2.2 j hj u hu)⟩

theorem rowBodyMonotone {P Q : Nat → Buchholz.Term → Prop} {i : Nat}
    (h : ∀ j<i, ∀ t, P j t ↔ Q j t)
    (hm : ∀ t, P i t → Q i t) (ν : Nat → Nat) :
    Holds (arithmeticModel P) ν (rowBody i) → Holds (arithmeticModel Q) ν (rowBody i) := by
  intro hp
  rw [rowBodyExact] at hp ⊢
  exact ⟨(guardExtensional i h _).mp hp.1,
    fun u hlu hmQ => hm u (hp.2 u hlu ((guardExtensional i h u).mpr hmQ))⟩

#print axioms guardAvoid
#print axioms rowBodyPositive
#print axioms rowBodyMonotone

end ParameterFreeReaders.ObjectID

