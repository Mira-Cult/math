import NativeAlgebraLevelOpening
namespace NativeAlgebraLexScope
noncomputable section
open Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

/-- Explicit diagonal enumeration of numerical pairs; no semantic
    object or ordinal enters the enumeration. -/
def pairNext (p : Nat×Nat) := if p.2=0 then (0,p.1+1) else (p.1+1,p.2-1)
def pairEnum : Nat→Nat×Nat
  | 0=>(0,0)
  | n+1=>pairNext (pairEnum n)

theorem pairBound (n : Nat) : (pairEnum n).1+(pairEnum n).2≤n := by
  induction n with
  | zero=>decide
  | succ n ih=>
    simp only [pairEnum,pairNext]
    split <;> simp_all <;> omega

theorem pairShift (n k a : Nat) (atStart : pairEnum n=(0,k)) (ak:a≤k) :
    pairEnum (n+a)=(a,k-a) := by
  induction a with
  | zero=>simpa using atStart
  | succ a ih=>
    rw [Nat.add_succ,pairEnum,ih (by omega)]
    simp [pairNext,show k-a≠0 by omega]
    omega

theorem diagonalStart (k : Nat) : ∃ n,pairEnum n=(0,k) := by
  induction k with
  | zero=>exact ⟨0,rfl⟩
  | succ k ih=>
    obtain ⟨n,h⟩:=ih
    refine ⟨n+k+1,?_⟩
    rw [pairEnum,pairShift n k k h (Nat.le_refl _)]
    simp [pairNext]

theorem pairEnumSurj : Function.Surjective pairEnum := by
  rintro ⟨a,b⟩
  obtain ⟨n,h⟩:=diagonalStart (a+b)
  exact ⟨n+a,by rw [pairShift n (a+b) a h (by omega)];simp⟩

def listEnum : Nat→List Nat
  | 0=>[]
  | n+1=>(pairEnum n).1::listEnum (pairEnum n).2
termination_by n=>n
decreasing_by have h:=pairBound n;omega

theorem listEnumSurj : Function.Surjective listEnum := by
  intro a
  induction a with
  | nil=>exact ⟨0,by rw [listEnum]⟩
  | cons a as ih=>
    obtain ⟨m,h⟩:=ih
    obtain ⟨n,eq⟩:=pairEnumSurj (a,m)
    exact ⟨n+1,by rw [listEnum,eq,h]⟩

theorem listMapSurj {A : Type} (e : Nat→A) (surj : Function.Surjective e) : Function.Surjective (List.map e) := by
  intro xs
  induction xs with
  | nil=>exact ⟨[],rfl⟩
  | cons a as ih=>
    obtain ⟨n,rfl⟩:=surj a
    obtain ⟨ns,eq⟩:=ih
    exact ⟨n::ns,by simp [eq]⟩

structure Enum (A : Type) where
  read : Nat→A
  onto : Function.Surjective read

def detectedEnum {A : Type} (P : ProductAlgebra A) (E : Enum A) : Enum (DetectedScope P.mul P.zero) where
  read n :=
    let xs:=(listEnum n).map E.read
    if h:detectDescending P.mul P.zero xs then ⟨xs,h⟩ else detectedZero P.mul P.zero
  onto:=by
    intro q
    obtain ⟨ns,eq⟩:=listMapSurj E.read E.onto q.val
    obtain ⟨n,rfl⟩:=listEnumSurj ns
    refine ⟨n,?_⟩
    have h : detectDescending P.mul P.zero ((listEnum n).map E.read):=eq.symm▸q.property
    change (if h:detectDescending P.mul P.zero ((listEnum n).map E.read) then (⟨(listEnum n).map E.read,h⟩ : DetectedScope P.mul P.zero) else detectedZero P.mul P.zero)=q
    unfold DetectedScope detectedZero at *
    rw [dite_eq_left h]
    exact Subtype.ext eq

def runEnum (P : Σ A : Type,ProductAlgebra A) (E : Enum P.1) : (n : Nat)→Enum (RunBundle P n).1
  | 0=>E
  | n+1=>detectedEnum (RunBundle P n).2 (runEnum P E n)

def allEnum (P : Σ A : Type,ProductAlgebra A) (E : Enum P.1) : Enum (AllLevels P) where
  read n := ⟨(pairEnum n).1,(runEnum P E (pairEnum n).1).read (pairEnum n).2⟩
  onto:=by
    rintro ⟨n,a⟩
    obtain ⟨i,rfl⟩:=(runEnum P E n).onto a
    obtain ⟨j,eq⟩:=pairEnumSurj (n,i)
    exact ⟨j,congrArg (fun p : Nat×Nat=>(⟨p.1,(runEnum P E p.1).read p.2⟩:AllLevels P)) eq⟩

def openEnum {A : Type} (E : Enum A) : Enum (Option A) where
  read
    | 0=>none
    | n+1=>some (E.read n)
  onto:=by intro a;cases a with
    | none=>exact ⟨0,rfl⟩
    | some a=>obtain ⟨n,rfl⟩:=E.onto a;exact ⟨n+1,rfl⟩

/-- The full all-move tree really has one branch per enumerated
    actual operand; legal duplicate operands simply duplicate
    branches. The order proof is used only for well-founded recursion. -/
def fullTree {A : Type} (O : StairOrder A) (E : Enum A) : A→Aperture.Tree Nat :=
  O.wf.fix (fun q rec=>if h:q=O.zero then .leaf else .node (fun i=>rec (op O q (E.read i))
    ((stepExact O _ _).mp ⟨h,E.read i,rfl⟩)))

theorem fullTreeEq {A : Type} (O : StairOrder A) (E : Enum A) (q : A) :
    fullTree O E q=if q=O.zero then .leaf else .node (fun i=>fullTree O E (op O q (E.read i))) := by
  unfold fullTree
  rw [WellFounded.fix_eq]
  split <;> rfl

theorem fullTreeCovered {A : Type} (O : StairOrder A) (E : Enum A) (q : A) :
    NativeRankFaithfulProductMap.Covers (op O) O.zero q (fullTree O E q) := by
  induction q using O.wf.induction with
  | h q ih=>
    rw [fullTreeEq]
    split
    · exact True.intro
    · rename_i ne
      intro i
      exact ⟨op O q (E.read i),⟨ne,E.read i,rfl⟩,ih _ ((stepExact O _ _).mp ⟨ne,E.read i,rfl⟩)⟩

theorem fullTreeUpper {A : Type} (O : StairOrder A) (E : Enum A) (T : Aperture.Tree Nat) :
    ∀ q,NativeRankFaithfulProductMap.Covers (op O) O.zero q T→Aperture.Tree.Below T (fullTree O E q) := by
  induction T with
  | leaf=>intro q h;exact True.intro
  | node f ih=>
    intro q h
    rw [fullTreeEq]
    split
    · rename_i eq
      obtain ⟨p,st,_⟩:=h 0
      exact False.elim (st.1 eq)
    · intro i
      obtain ⟨p,⟨_,s,e⟩,c⟩:=h i
      obtain ⟨j,rfl⟩:=E.onto s
      refine ⟨j,?_⟩
      change Aperture.Tree.Below (f i) (fullTree O E (op O q (E.read j)))
      rw [e]
      exact ih i p c

def fullOpenedTree (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (E : Enum P.1) :=
  fullTree (openOrder (allOrder P h)) (openEnum (allEnum P E)) none

theorem fullOpenedExact (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (E : Enum P.1) :
    NativeRankFaithfulProductMap.Covers (openedMul P) (some (allZero P)) none (fullOpenedTree P h E) ∧
    ∀ T,NativeRankFaithfulProductMap.Covers (openedMul P) (some (allZero P)) none T→Aperture.Tree.Below T (fullOpenedTree P h E) := by
  rw [openedMulExact P h,allZeroExact P h]
  exact ⟨fullTreeCovered _ _ _,fun T e=>fullTreeUpper _ _ T _ e⟩

#print axioms listEnumSurj
#print axioms fullTreeCovered
#print axioms fullTreeUpper
#print axioms fullOpenedExact
end
end NativeAlgebraLexScope
