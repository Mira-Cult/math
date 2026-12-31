import L2Logic.ATR0Syntax

/-! Exact coded-model meaning of the ATR axiom: only the roster's
subsets enter the well-order test and only its sets witness recursion.
In particular no external well-foundedness of a roster's order is
inferred from its internal well-order assertion. -/
set_option autoImplicit false
namespace L2Logic.ATR0
open L2Logic.L2 L2Logic.CodedOmega
open PALogic.Spec.PA (Term)

def Relation (R : Real) (i x y : Nat) : Prop := member R i (pair x y)

def IsLinear (D : Nat→Prop) (r : Nat→Nat→Prop) : Prop :=
  (∀ x, D x → ¬ r x x) ∧
  (∀ x y, D x → D y → x≠y → r x y ∨ r y x) ∧
  (∀ x y z, D x → D y → D z → r x y → r y z → r x z)

def RosterWO (R : Real) (D : Nat→Prop) (r : Nat→Nat→Prop) : Prop :=
  ∀ i, (∀ x, member R i x → D x) → (∃ x, member R i x) →
    ∃ x, member R i x ∧ ∀ y, member R i y → ¬ r y x

private theorem graphExact (R : Real) (a b : Assignment) (X x y : Nat)
    (hx : 5≠x) (hy : 5≠y) :
    holds R a b (graph X x y) ↔ Relation R (lookup b X) (lookup a x) (lookup a y) := by
  unfold graph Relation
  rw [graphMember_exact _ _ _ _ _ _ _ (by simpa [Term.vars] using hx)
    (by simpa [Term.vars] using hy)]
  rfl

private theorem holdsOr (R : Real) (a b : Assignment) (p q : Form) :
    holds R a b (.or p q) ↔ holds R a b p ∨ holds R a b q := by
  classical
  change (¬ holds R a b p → holds R a b q) ↔ _
  by_cases h : holds R a b p <;> simp [h]

theorem linearExact (R : Real) (a b : Assignment) :
    holds R a b linear ↔ IsLinear (member R (lookup b 0)) (Relation R (lookup b 1)) := by
  simp [linear,IsLinear,holdsAnd,holdsOr,dom,rel,graphExact,holds,Term.eval,lookup]

theorem leastSubsetExact (R : Real) (a b : Assignment) :
    holds R a b leastSubset ↔ RosterWO R (member R (lookup b 0)) (Relation R (lookup b 1)) := by
  simp [leastSubset,RosterWO,holds,holdsAnd,holdsEx0,dom,rel,graphExact,Term.eval,lookup,and_imp]

theorem wellOrderExact (R : Real) (a b : Assignment) :
    holds R a b wellOrder ↔
      IsLinear (member R (lookup b 0)) (Relation R (lookup b 1)) ∧
      RosterWO R (member R (lookup b 0)) (Relation R (lookup b 1)) := by
  rw [wellOrder,holdsAnd,linearExact,leastSubsetExact]

theorem coverageExact (R : Real) (a b : Assignment) :
    holds R a b coverage ↔
      ∀ x n, Relation R (lookup b 3) x n → member R (lookup b 0) x := by
  simp [coverage,holds,dom,graphExact,Term.eval,lookup]

theorem sliceExact (R : Real) (a b : Assignment) :
    holds R a b slice ↔
      ∀ x n, Relation R (lookup b 4) x n ↔
        member R (lookup b 0) x ∧ Relation R (lookup b 1) x (lookup a 0) ∧
          Relation R (lookup b 3) x n := by
  simp [slice,holds,holdsAnd,holdsIff,dom,rel,graphExact,Term.eval,lookup]

theorem stageExact (R : Real) (a b : Assignment) (p : Form) :
    holds R a b (stage p) ↔
      ∃ I, (∀ x n, Relation R I x n ↔
        member R (lookup b 0) x ∧ Relation R (lookup b 1) x (lookup a 0) ∧
          Relation R (lookup b 3) x n) ∧
        ∀ n, Relation R (lookup b 3) (lookup a 0) n ↔
          holds R ((1,n)::a) ((4,I)::b) p := by
  simp [stage,holdsEx1,holdsAnd,holdsIff,sliceExact,holds,graphExact,lookup]

/-- The recursion really uses only the set consisting of all previously
constructed rows. The output set itself is not an available parameter
of the defining arithmetic formula. -/
def Recursion (R : Real) (a b : Assignment) (p : Form) : Prop :=
  ∃ Y, (∀ x n, Relation R Y x n → member R (lookup b 0) x) ∧
    ∀ x, member R (lookup b 0) x →
      ∃ I, (∀ v n, Relation R I v n ↔
        member R (lookup b 0) v ∧ Relation R (lookup b 1) v x ∧ Relation R Y v n) ∧
      ∀ n, Relation R Y x n ↔ holds R ((1,n)::(0,x)::a) ((4,I)::b) p

theorem recursionExact (R : Real) (a b : Assignment) (p : Form)
    (fresh : 3∉p.freeSetVars) :
    holds R a b (recursion p) ↔ Recursion R a b p := by
  simp only [recursion,Recursion,holdsEx1,holdsAnd,coverageExact,holds,dom,Term.eval,
    lookup,ite_true,show (0:Nat)≠3 by decide,ite_false,stageExact,
    show (1:Nat)≠3 by decide]
  have hide (x n I Y : Nat) :
      holds R ((1,n)::(0,x)::a) ((4,I)::(3,Y)::b) p ↔
      holds R ((1,n)::(0,x)::a) ((4,I)::b) p := by
    apply holdsSetCongr
    intro V hv
    by_cases e : V=4
    · simp [lookup,e]
    · have ne : V≠3 := fun eq=>fresh (eq ▸ hv)
      simp [lookup,e,ne]
  simp only [hide]

theorem axiomExact (R : Real) (a b : Assignment) (p : Form)
    (fresh : 3∉p.freeSetVars) :
    holds R a b (atrAx p) ↔
      (IsLinear (member R (lookup b 0)) (Relation R (lookup b 1)) →
        RosterWO R (member R (lookup b 0)) (Relation R (lookup b 1)) →
        Recursion R a b p) := by
  rw [atrAx,holds,wellOrderExact,recursionExact _ _ _ _ fresh]
  exact ⟨fun h l w=>h ⟨l,w⟩,fun h ⟨l,w⟩=>h l w⟩

def ModelRecursion (R : Real) : Prop :=
  ∀ p, Allowed p → ∀ a b,
    IsLinear (member R (lookup b 0)) (Relation R (lookup b 1)) →
    RosterWO R (member R (lookup b 0)) (Relation R (lookup b 1)) →
    Recursion R a b p

theorem modelExact {R S : Real} (h : Compositional R S) :
    ModelRecursion R ↔ ∀ f, Extra f→∀ a b, Sat S a b f := by
  constructor
  · intro m f hf a b
    obtain ⟨p,hp,e⟩ := hf
    rw [←e,adequacy h]
    exact (axiomExact R a b p hp.2).mpr (m p hp a b)
  · intro m p hp a b l w
    exact (axiomExact R a b p hp.2).mp
      ((adequacy h _ _ _).mp (m _ ⟨p,hp,rfl⟩ a b)) l w

theorem codedSound {R S : Real} (h : Compositional R S)
    (comp : ModelArithmeticComprehension S) (m : ModelRecursion R)
    {p : Form} (d : Derives p) : ∀ a b, Sat S a b p :=
  ACA0.codedSound h comp ((modelExact h).mp m) d

#print axioms linearExact
#print axioms leastSubsetExact
#print axioms wellOrderExact
#print axioms recursionExact
#print axioms axiomExact
#print axioms modelExact
#print axioms codedSound
end L2Logic.ATR0
