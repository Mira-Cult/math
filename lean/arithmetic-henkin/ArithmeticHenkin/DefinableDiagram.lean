import ArithmeticHenkin.DefinableSoundness
import ArithmeticHenkin.ArithSetSaturation
import ArithmeticHenkin.CanonicalNumberQuotient

/-! Actual ACA0 Henkin diagram induced by a countable arithmetic
definable-set expansion, with cofinally repeated names. -/
set_option autoImplicit false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec.PA (Term)
universe u

variable {M : Type u} {A : Arithmetic M} {P Q : M→Prop}

/-- A naming assignment has arbitrarily fresh names for each value. -/
def Repeated {C : Type u} (a : Nat→C) : Prop :=
  ∀ (v : C) (F : List Nat),∃ i,i∉F ∧ a i=v

theorem Repeated.surjective {C : Type u} {a : Nat→C}
    (h : Repeated a) (v : C) : ∃ i,a i=v := by
  obtain ⟨i,_,e⟩:=h v []
  exact ⟨i,e⟩

def diagram (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : Repeated a) (ns : Repeated s) :
    SetDiagram (fun _=>False) where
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
  arithCounter := by
    intro X p hp h
    change ¬∀ S : DSet A P Q,holds A p a (upd s X S) at h
    obtain ⟨v,hv⟩:=Classical.not_forall.mp h
    obtain ⟨i,hi,e⟩:=ns v (X::p.freeSetVars)
    have ne : X≠i := by intro he; apply hi; simp [he]
    have free : i∉p.freeSetVars := by intro hm; apply hi; simp [hm]
    refine ⟨i,ne,free,?_⟩
    rw [holds_subst1 A p X i (arithSafeSet p X i hp) a s,e]
    exact hv
  arithWitness := by
    intro X p hp h
    obtain ⟨v,hv⟩:=(holdEx1 A a s X p).mp h
    obtain ⟨i,hi,e⟩:=ns v (X::p.freeSetVars)
    have ne : X≠i := by intro he; apply hi; simp [he]
    have free : i∉p.freeSetVars := by intro hm; apply hi; simp [hm]
    refine ⟨i,ne,free,?_⟩
    rw [holds_subst1 A p X i (arithSafeSet p X i hp) a s,e]
    exact hv

section Number
variable (H : PAWithPredicates A P Q) (a : NEnv M) (s : SEnv A P Q)
    (na : Repeated a) (ns : Repeated s)
local notation "Dg" => SetDiagram.toLogicalDiagram (diagram H a s na ns)

/-- Evaluation of original terms is the quotient isomorphism, not a
standard-number comparison. -/
noncomputable def readNumber : Number Dg → M :=
  Quotient.lift (termEval A a) (by
    intro t u h
    exact h)

theorem readNumber_mk (t : Term) :
    readNumber H a s na ns (mkNumber Dg t)=termEval A a t := rfl

theorem readNumber_injective : Function.Injective (readNumber H a s na ns) := by
  intro x y h
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

theorem readNumber_surjective : Function.Surjective (readNumber H a s na ns) := by
  intro x
  obtain ⟨i,e⟩:=Repeated.surjective na x
  exact ⟨mkNumber Dg (.var i),e⟩

theorem readNumber_mem (Y : Nat) (t : Term) :
    (diagram H a s na ns).Has (.mem t Y) ↔ (s Y).val (readNumber H a s na ns (mkNumber Dg t)) := Iff.rfl
open Aperture.Bridge PALogic.PRRepresentation in
theorem readNumber_graph {n : Nat} (p : PR n) (ts : Fin n→Term) (t : Term) :
    letI := numberOps Dg
    readNumber H a s na ns (Aperture.PRA.eval p (fun i=>mkNumber Dg (ts i))) =
      termEval A a t ↔ holds A (graph p ts t) a s := by
  letI := numberOps Dg
  rw [←readNumber_mk H a s na ns t]
  exact ⟨fun e=>(evalGraphHas Dg p ts t).mp (readNumber_injective H a s na ns e),
    fun h=>congrArg (readNumber H a s na ns) ((evalGraphHas Dg p ts t).mpr h)⟩
end Number

#print axioms diagram
#print axioms readNumber_injective
#print axioms readNumber_surjective
#print axioms readNumber_graph
end L2Logic.ACA0.DefinableSets
