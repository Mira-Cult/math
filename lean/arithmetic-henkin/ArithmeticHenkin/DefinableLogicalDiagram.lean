import ArithmeticHenkin.DefinableContextSound
import ArithmeticHenkin.CanonicalNumberQuotient

/-! Numerical Henkin readback for a definable-set expansion. Only the
number naming must repeat. In contrast to a SetDiagram, this construction
does not enumerate all definable sets to obtain set-witness axioms.
It suffices for the original PA graph compiler. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Aperture.Bridge Aperture.PRA
universe u
variable {M : Type} {A : Arithmetic M} {P Q : M→Prop}

-- The actual numerical naming condition is written explicitly, so
-- the older Repeated interface specializes definitionally.

def numericDiagram (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : ∀ (v : M) (F : List Nat),∃ i,i∉F ∧ a i=v) : LogicalDiagram (fun _=>False) where
  Has p := holds A p a s
  proof := fun h=>sourceSound A H (fun _ e=>False.elim e) h a s
  mp := fun h hp=>h hp
  neg := fun _=>Iff.rfl
  witness := by
    intro x p h
    change ¬∀ v : M, ¬holds A p (upd a x v) s at h
    obtain ⟨v,hv⟩:=Classical.not_forall.mp h
    obtain ⟨i,hi,e⟩:=na v (x::p.freeNumVars++boundNums p)
    have ne : x≠i := by intro he; apply hi; simp [he]
    have free : i∉p.freeNumVars := by intro hm; apply hi; simp [hm]
    have bound : i∉boundNums p := by intro hm; apply hi; simp [hm]
    refine ⟨i,ne,free,bound,?_⟩
    apply (holds_subst0 A p x (.var i) (safeVarOfNoBind x i p bound) a s).mpr
    rw [termEval,e]
    exact Classical.not_not.mp hv

noncomputable section
variable (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : ∀ (v : M) (F : List Nat),∃ i,i∉F ∧ a i=v)
local notation "Dg" => numericDiagram H a s na

def readNumeric : Number Dg → M :=
  Quotient.lift (termEval A a) (by intro t u h;exact h)

theorem readNumericMk (t : Term) :
    readNumeric H a s na (mkNumber Dg t)=termEval A a t := rfl

theorem readNumericInjective : Function.Injective (readNumeric H a s na) := by
  intro x y h
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

def nameAbove (v : M) (k : Nat) : Nat := Classical.choose (na v (List.range k))

theorem nameAboveIndex (v : M) (k : Nat) : k≤nameAbove a na v k := by
  have h : nameAbove a na v k ∉ List.range k := (Classical.choose_spec (na v (List.range k))).1
  exact Nat.le_of_not_gt (fun hk=>h (List.mem_range.mpr hk))

theorem nameAboveValue (v : M) (k : Nat) : a (nameAbove a na v k)=v :=
  (Classical.choose_spec (na v (List.range k))).2

/-- Explicit inverse numerical naming; the readback is a quotient
isomorphism, not a statement about standard values. -/
def encodeNumeric (v : M) : Number Dg := mkNumber Dg (.var (nameAbove a na v 0))

theorem readEncodeNumeric (v : M) : readNumeric H a s na (encodeNumeric H a s na v)=v :=
  nameAboveValue a na v 0

theorem encodeReadNumeric (v : Number Dg) : encodeNumeric H a s na (readNumeric H a s na v)=v :=
  readNumericInjective H a s na (readEncodeNumeric H a s na _)

open Aperture.Bridge Aperture.PRA in
def numericEval {k : Nat} (p : PR k) (xs : Fin k→M) : M :=
  readNumeric H a s na (@eval (Number Dg) (numberOps Dg) k p (fun i=>encodeNumeric H a s na (xs i)))

open Aperture.Bridge in
theorem numericEvalGraph {k : Nat} (p : PR k) (ts : Fin k→Term) (t : Term) :
    numericEval H a s na p (fun i=>termEval A a (ts i))=termEval A a t ↔
      holds A (graph p ts t) a s := by
  letI := numberOps Dg
  unfold numericEval
  have e (i : Fin k) : encodeNumeric H a s na (termEval A a (ts i))=mkNumber Dg (ts i) :=
    encodeReadNumeric H a s na (mkNumber Dg (ts i))
  simp only [e]
  rw [←readNumericMk H a s na t]
  exact ⟨fun h=>(evalGraphHas Dg p ts t).mp (readNumericInjective H a s na h),
    fun h=>congrArg (readNumeric H a s na) ((evalGraphHas Dg p ts t).mpr h)⟩


/-- Arithmetic graph readback through the number isomorphism gives an
actual primitive-recursive evaluator satisfying all defining equations.
This is transported evaluation, not a newly postulated model. -/
@[instance_reducible] def numericOps : Ops M := ⟨numericEval H a s na⟩

theorem encodeZero : encodeNumeric H a s na A.zero=@Z (Number Dg) (numberOps Dg) := by
  apply readNumericInjective H a s na
  rw [readEncodeNumeric,ZValue,readNumericMk]
  rfl

theorem encodeSucc (x : M) :
    encodeNumeric H a s na (A.succ x)=@S (Number Dg) (numberOps Dg) (encodeNumeric H a s na x) := by
  let t := Term.var (nameAbove a na x 0)
  have ht : termEval A a t=x := nameAboveValue a na x 0
  apply readNumericInjective H a s na
  rw [readEncodeNumeric]
  change A.succ x=readNumeric H a s na (@S (Number Dg) (numberOps Dg) (mkNumber Dg t))
  rw [succValue,readNumericMk]
  change A.succ x=A.succ (termEval A a t)
  rw [ht]

theorem numericZero {k : Nat} (xs : Fin k→M) : numericEval H a s na .zero xs=A.zero := by
  unfold numericEval
  rw [zeroValue,readNumericMk]
  rfl

theorem numericSucc (x : M) : numericEval H a s na .succ (push x Fin.elim0)=A.succ x := by
  have he : (fun i=>encodeNumeric H a s na (push x Fin.elim0 i)) =
      push (encodeNumeric H a s na x) Fin.elim0 := funext (fun i=>Fin.cases rfl (fun j=>Fin.elim0 j) i)
  unfold numericEval
  rw [he]
  change readNumeric H a s na (@S (Number Dg) (numberOps Dg) (encodeNumeric H a s na x))=_
  rw [←encodeSucc H a s na,readEncodeNumeric]

theorem numericProj {k : Nat} (i : Fin k) (xs : Fin k→M) :
    numericEval H a s na (.proj i) xs=xs i := by
  unfold numericEval
  rw [numberProj,readEncodeNumeric]

theorem numericComp {k l : Nat} (p : PR l) (ps : Fin l→PR k) (xs : Fin k→M) :
    numericEval H a s na (.comp p ps) xs=numericEval H a s na p (fun i=>numericEval H a s na (ps i) xs) := by
  unfold numericEval
  rw [numberComp]
  simp only [encodeReadNumeric]

theorem numericRecZ {k : Nat} (b : PR k) (p : PR (k+2)) (xs : Fin k→M) :
    numericEval H a s na (.recN b p) (push A.zero xs)=numericEval H a s na b xs := by
  have he : (fun i=>encodeNumeric H a s na (push A.zero xs i))=
      push (@Z (Number Dg) (numberOps Dg)) (fun i=>encodeNumeric H a s na (xs i)) :=
    funext (fun i=>Fin.cases (encodeZero H a s na) (fun _=>rfl) i)
  unfold numericEval
  rw [he,numberRecZ]

theorem numericRecS {k : Nat} (b : PR k) (p : PR (k+2)) (xs : Fin k→M) (x : M) :
    numericEval H a s na (.recN b p) (push (A.succ x) xs)=
      numericEval H a s na p (push (numericEval H a s na (.recN b p) (push x xs)) (push x xs)) := by
  have he : (fun i=>encodeNumeric H a s na (push (A.succ x) xs i))=
      push (@S (Number Dg) (numberOps Dg) (encodeNumeric H a s na x))
        (fun i=>encodeNumeric H a s na (xs i)) :=
    funext (fun i=>Fin.cases (encodeSucc H a s na x) (fun _=>rfl) i)
  have he' : (fun i=>encodeNumeric H a s na (push x xs i))=
      push (encodeNumeric H a s na x) (fun i=>encodeNumeric H a s na (xs i)) :=
    funext (fun i=>Fin.cases rfl (fun _=>rfl) i)
  unfold numericEval
  rw [he,numberRecS,he']
  congr 1
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_ ) i
  · exact (encodeReadNumeric H a s na _).symm
  · exact (congrFun he' j).symm

#print axioms numericDiagram
#print axioms numericEvalGraph
end
end L2Logic.ACA0.DefinableSets
