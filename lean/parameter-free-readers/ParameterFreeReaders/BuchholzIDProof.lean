import ParameterFreeReaders.BuchholzIDLanguage

namespace ParameterFreeReaders.Buchholz.ID

def Formula.shiftParams (F : Formula) : Formula := F.rename (renLift Nat.succ)

def Formula.conjunct (C : Formula) (n : Nat) : Formula :=
  match C with
  | .conj A B => if n=0 then A else B
  | .all A => A.at (.num n)
  | _ => C

def Formula.isConjunctive : Formula → Prop
  | .conj .. | .all .. => True
  | _ => False

def Formula.complexCut : Formula → Prop
  | .conj .. | .all .. | .row _ _ true => True
  | _ => False

def Formula.arithmeticLiteral : Formula → Prop
  | .arith .. => True
  | _ => False

def Formula.inductionFailure (F : Formula) : Formula :=
  .ex (.conj F (F.shiftParams.at (.succ (.var 0))).neg)

def Bank.operator (B : Bank) (i : Nat) : Formula :=
  B.operators[i]?.getD (.arith 0 [] true)

def Bank.closureFailure (B : Bank) (i : Nat) (F : Formula) : Formula :=
  .ex (.conj ((B.operator i).replace i F.shiftParams) F.neg)

def dropRen : Nat → Nat
  | 0 => 0
  | n+1 => n

/-- Finite proof terms of the one-sided ID calculus, including the five
finite term constructors whose exposed heads implement reductions.
The stored formula annotations are actual finite syntax. -/
inductive Proof where
  | ax (Γ : Sequent)
  | conj (A B : Formula) (left right : Proof)
  | disj (A B : Formula) (chooseRight : Bool) (child : Proof)
  | all (A : Formula) (eigenchild : Proof)
  | ex (A : Formula) (t : NTerm) (child : Proof)
  | closure (i : Nat) (t : NTerm) (child : Proof)
  | ind (F : Formula) (t : NTerm)
  | least (i : Nat) (F : Formula) (t : NTerm)
  | J (C : Formula) (n : Nat) (child : Proof)
  | R (C : Formula) (left right : Proof)
  | S (i : Nat) (F : Formula) (selected : Sequent) (child : Proof)
  | E (child : Proof)
  | D (σ : Nat) (child : Proof)
  deriving Repr, DecidableEq

/-- End sequent of the actual finite proof expression. Sequent lists
represent finite sets; duplicates are immaterial to the logical rules. -/
def Proof.sequent (B : Bank) : Proof → Sequent
  | .ax Γ => Γ
  | .conj A C x y => .conj A C :: ((x.sequent B).remove [A] ++ (y.sequent B).remove [C])
  | .disj A C right h => .disj A C :: (h.sequent B).remove [if right then C else A]
  | .all A h => .all A :: ((h.sequent B).remove [A]).map (Formula.rename dropRen)
  | .ex A t h => .ex A :: (h.sequent B).remove [A.at t]
  | .closure i t h => .row i t true :: (h.sequent B).remove [(B.operator i).at t]
  | .ind F t => [(F.at (.num 0)).neg,F.inductionFailure,F.at t]
  | .least i F t => [.row i t false,B.closureFailure i F,F.at t]
  | .J C n h => C.conjunct n :: (h.sequent B).remove [C]
  | .R C x y => (x.sequent B).remove [C] ++ (y.sequent B).remove [C.neg]
  | .S i F Pi h => B.closureFailure i F :: (h.sequent B).selectedReplace Pi i F
  | .E h | .D _ h => h.sequent B

def Proof.degree : Proof → Nat
  | .ax _ | .ind .. | .least .. => 0
  | .conj _ _ h q => max h.degree q.degree
  | .disj _ _ _ h | .all _ h | .ex _ _ h | .closure _ _ h | .J _ _ h | .S _ _ _ h
  | .D _ h => h.degree
  | .R C x y => max C.rank (max x.degree y.degree)
  | .E h => h.degree-1

def Proof.subst (f : Nat → NTerm) : Proof → Proof
  | .ax Γ => .ax (Γ.map (Formula.subst f))
  | .conj A B x y => .conj (A.subst f) (B.subst f) (x.subst f) (y.subst f)
  | .disj A B r h => .disj (A.subst f) (B.subst f) r (h.subst f)
  | .all A h => .all (A.subst (subLift f)) (h.subst (subLift f))
  | .ex A t h => .ex (A.subst (subLift f)) (t.subst f) (h.subst f)
  | .closure i t h => .closure i (t.subst f) (h.subst f)
  | .ind F t => .ind (F.subst (subLift f)) (t.subst f)
  | .least i F t => .least i (F.subst (subLift f)) (t.subst f)
  | .J C n h => .J (C.subst f) n (h.subst f)
  | .R C x y => .R (C.subst f) (x.subst f) (y.subst f)
  | .S i F Pi h => .S i (F.subst (subLift f)) (Pi.map (Formula.subst f)) (h.subst f)
  | .E h => .E (h.subst f)
  | .D σ h => .D σ (h.subst f)

theorem Proof.degree_subst (h : Proof) (f : Nat → NTerm) :
    (h.subst f).degree=h.degree := by
  induction h generalizing f <;> simp [subst,degree,Formula.rank_subst, *]

def Sequent.positive (Γ : Sequent) (i : Nat) : Prop := ∀ A∈Γ, A.pos i

def Sequent.closed (Γ : Sequent) : Prop := ∀ A∈Γ, A.need=0

def Sequent.need (Γ : Sequent) : Nat :=
  Γ.foldl (fun n p => max n p.need) 0

def Sequent.within (Γ : Sequent) (scope : Nat) : Prop := ∀ A∈Γ,A.need≤scope

def NTerm.free : NTerm → List Nat
  | .var n | .shifted n _ => [n]
  | .num _ => []

def bindFree (xs : List Nat) : List Nat :=
  xs.filterMap fun n => match n with | 0 => none | k+1 => some k

def Formula.free : Formula → List Nat
  | .arith _ args _ => args.flatMap NTerm.free
  | .row _ t _ => t.free
  | .conj a b | .disj a b => a.free++b.free
  | .all a | .ex a => bindFree a.free

def Sequent.free (Γ : Sequent) : List Nat := Γ.flatMap Formula.free

def Proof.free : Proof → List Nat
  | .ax Γ => Γ.free
  | .conj A B x y => A.free++B.free++x.free++y.free
  | .disj A B _ h => A.free++B.free++h.free
  | .all A h => bindFree (A.free++h.free)
  | .ex A t h => bindFree A.free++t.free++h.free
  | .closure _ t h => t.free++h.free
  | .ind F t | .least _ F t => bindFree F.free++t.free
  | .J C _ h => C.free++h.free
  | .R C x y => C.free++x.free++y.free
  | .S _ F Pi h => bindFree F.free++Pi.free++h.free
  | .E h | .D _ h => h.free

def Proof.closed (h : Proof) : Prop := h.free=[]

def variablesWithin (xs ys : List Nat) : Prop := ∀ x∈xs,x∈ys

/-- Finite syntax guards for the named-ID proof source. Arithmetic axiom
truth is the fixed interpretation of relation symbols, not a rank fact.
The actual finite source validity theorem still needs preservation by
all exposed head equations. -/
def Valid (B : Bank) (arithTruth : Nat → List Nat → Bool) : Proof → Prop
  | .ax Γ =>
    (∃ A∈Γ,A.neg∈Γ ∧ A.rank=0) ∨
      ∃ s args pos, Formula.arith s args pos ∈ Γ ∧
        ∀ env, arithTruth s (args.map (NTerm.eval env))=pos
  | .conj _ _ x y => Valid B arithTruth x ∧ Valid B arithTruth y
  | .R C x y =>
    (C.complexCut ∨ C.arithmeticLiteral) ∧
      variablesWithin C.free ((x.sequent B).remove [C] ++ (y.sequent B).remove [C.neg]).free ∧
      Valid B arithTruth x ∧ Valid B arithTruth y
  | .disj _ _ _ h | .E h => Valid B arithTruth h
  | .ex A t h =>
    variablesWithin t.free (Sequent.free (Formula.ex A :: (h.sequent B).remove [A.at t])) ∧
      Valid B arithTruth h
  | .all A h => Valid B arithTruth h ∧ 0 ∉ ((h.sequent B).remove [A]).free
  | .closure i _ h => i<B.operators.length ∧ Valid B arithTruth h
  | .ind _ _ => True
  | .least i F _ => i<B.operators.length ∧ F.lower i
  | .J C n h =>
    C.isConjunctive ∧ (match C with | .conj .. => n<2 | _ => True) ∧ Valid B arithTruth h
  | .S i F Pi h =>
    F.lower i ∧ Pi.positive i ∧
      (∃ q,h=.D i q ∧ q.degree=0 ∧ (q.sequent B).positive i ∧ q.closed) ∧
      variablesWithin Pi.free (Sequent.free (B.closureFailure i F :: (h.sequent B).selectedReplace Pi i F)) ∧
      Valid B arithTruth h
  | .D σ h => h.degree=0 ∧ (h.sequent B).positive σ ∧ Valid B arithTruth h

/-- The raw ordinal-witness interface intentionally admits every outer
Dμ term. The logical index class below imposes the additional degree,
positivity, closedness, and validity guards. -/
def RawIndex (μ : Nat) (h : Proof) : Prop := ∃ q,h=.D μ q

def IndexClass (B : Bank) (arithTruth : Nat → List Nat → Bool) (μ : Nat) (h : Proof) : Prop :=
  ∃ q,h=.D μ q ∧ q.degree=0 ∧ (q.sequent B).positive μ ∧
    q.closed ∧ Valid B arithTruth q

theorem IndexClass.raw {B : Bank} {truth : Nat → List Nat → Bool} {μ : Nat} {h : Proof}
    (hh : IndexClass B truth μ h) : RawIndex μ h := by
  obtain ⟨q,eq,_⟩ := hh
  exact ⟨q,eq⟩

#print axioms Proof.degree_subst

end ParameterFreeReaders.Buchholz.ID
