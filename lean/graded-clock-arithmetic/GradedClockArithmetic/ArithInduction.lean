import GradedClockArithmetic.CandidateSignature

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Candidate
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

/-- Parameter-carrying arithmetic induction schema, with actual PR
symbols and fixed predicate assignment. The parameters range over
the entire (possibly nonstandard) number model. -/
def FullInduction (B:Nat→M→Prop):Prop:=
  ∀ {n:Nat}(r:Relation (n+1))(xs:Fin n→M),
    modelHolds B r (Fin.cases Z xs)→
    (∀ i,modelHolds B r (Fin.cases i xs)→modelHolds B r (Fin.cases (S i) xs))→
    ∀ i,modelHolds B r (Fin.cases i xs)

omit [Aperture.PRA.Model M] in
theorem FullInduction.simple {B:Nat→M→Prop}(I:FullInduction B):ArithmeticInduction B:=by
  intro r p q i
  have eq (a:M):(Fin.cases a Fin.elim0:Fin 1→M)=fun _=>a:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.elim0 k) j
  rw [←eq i]
  apply I r Fin.elim0
  · rwa [eq]
  · intro x hx
    rw [eq] at hx ⊢
    exact q x hx

def StrongF {n:Nat}(r:Relation (n+1)):Relation (n+1):=
  .all (.imp (ltF (.proj 0) (.proj 1))
    (substitute r (Fin.cases (.proj 0) (fun j=> .proj j.succ.succ))))

theorem strongFExact (B:Nat→M→Prop){n:Nat}(r:Relation (n+1))(xs:Fin n→M)(x:M):
    modelHolds B (StrongF r) (Fin.cases x xs)↔∀ y,y<ₚ x→modelHolds B r (Fin.cases y xs):=by
  unfold StrongF
  simp only [modelHolds,ltModel,Equations.proj,Fin.cases_zero,holdsSubstitute]
  apply forall_congr' fun y=>?_
  have e : (fun i=>eval (Fin.cases (.proj 0) (fun j=>.proj j.succ.succ) i)
    (Fin.cases y (Fin.cases x xs)))=Fin.cases y xs:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [Fin.cases_zero,Equations.proj,Fin.cases_zero,Fin.cases_zero]
    · rw [Fin.cases_succ,Equations.proj,Fin.cases_succ,Fin.cases_succ,Fin.cases_succ]
  rw [e]
  rfl

theorem FullInduction.strong {B:Nat→M→Prop}(I:FullInduction B)
    {n:Nat}(r:Relation (n+1))(xs:Fin n→M)
    (step:∀ x,(∀ y,y<ₚ x→modelHolds B r (Fin.cases y xs))→
      modelHolds B r (Fin.cases x xs)):
    ∀ i,modelHolds B r (Fin.cases i xs):=by
  have h:∀ i,modelHolds B (StrongF r) (Fin.cases i xs):=by
    apply I (StrongF r) xs
    · apply (strongFExact B r xs Z).mpr
      exact fun y hy=>(noSuccZ _ hy).elim
    · intro i hi
      apply (strongFExact B r xs (S i)).mpr
      have e:∀ y,y<ₚ i→modelHolds B r (Fin.cases y xs):=(strongFExact B r xs i).mp hi
      intro y hy
      rcases ltOrEq (lePred hy) with k|rfl
      · exact e y k
      · exact step _ e
  exact fun i=>step i ((strongFExact B r xs i).mp (h i))

theorem FullInduction.strongOn {B:Nat→M→Prop}(I:FullInduction B)
    {n:Nat}(r:Relation (n+1))(xs:Fin n→M){p:M→Prop}
    (exactness:∀ x,modelHolds B r (Fin.cases x xs)↔p x)
    (step:∀ x,(∀ y,y<ₚ x→p y)→p x):∀ i,p i:=by
  intro i
  apply (exactness i).mp
  apply I.strong r xs
  intro x h
  exact (exactness x).mpr (step x (fun y hy=>(exactness y).mp (h y hy)))

theorem FullInduction.least {B:Nat→M→Prop}(I:FullInduction B)
    {n:Nat}(r:Relation (n+1))(xs:Fin n→M)
    (p:∃ i,modelHolds B r (Fin.cases i xs)):
    ∃ i,modelHolds B r (Fin.cases i xs) ∧ ∀ j,j<ₚ i→¬modelHolds B r (Fin.cases j xs):=by
  classical
  by_cases h:∃ i,modelHolds B r (Fin.cases i xs) ∧ ∀ j,j<ₚ i→¬modelHolds B r (Fin.cases j xs)
  · exact h
  exfalso
  have all:∀ i,modelHolds B (.neg r) (Fin.cases i xs):=by
    apply I.strong (.neg r) xs
    intro i ih pi
    exact h ⟨i,pi,ih⟩
  obtain ⟨i,pi⟩:=p
  exact all i pi

theorem FullInduction.word {B:Nat→M→Prop}(I:FullInduction B){n:Nat}
    (r:Relation (n+1))(xs:Fin n→M){p:M→Prop}
    (exactness:∀ x,modelHolds B r (Fin.cases x xs)↔p x)
    (base:p Z)(step:∀ i w,p w→p (consN i w)):∀ i,p i:=by
  apply I.strongOn r xs exactness
  intro x ih
  rcases splitWord x with e|⟨i,w,e⟩
  · rwa [e]
  · rw [e]
    exact step i w (ih w (e.symm ▸ consGrows i w))

#print axioms FullInduction.strongOn
#print axioms FullInduction.least
#print axioms FullInduction.word
end Aperture.Graded.ArrowFloor.Model
