import L2Logic.RelationProject
import L2Logic.RelationCompValues
import L2Logic.RelationLeastRead
import L2Logic.RelationFiberScope
import ArithmeticCoding.PrimitiveOps

/-! A literal arithmetic stream and its range, with arbitrary fixed PR
pairing. The pairing program is never identified with a different coding. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code
variable {T:Form→Prop}{Γ:List Form}
def p2 {A:Type}(a b:A):Fin 2→A:=Fin.cases a (Fin.cases b Fin.elim0)
def p3 {A:Type}(a b c:A):Fin 3→A:=Fin.cases a (p2 b c)
def singleton {A:Type}(a:A):Fin 1→A:=fun _=>a

def row (X:Nat)(q:PR 2):Relation 2:=.mem X q
def totalBody (X:Nat)(q:PR 2):Relation 2:=(row X q).project (p2 1 0)
def total (X:Nat)(q:PR 2):Relation 0:=.all (.ex (totalBody X q))
def oldRow (X:Nat)(q:PR 2):Relation 3:=(row X q).project (p2 2 1)
def nextRow (X:Nat)(q:PR 2):Relation 3:=.mem X (.comp q (p2 (inc (.proj 2)) (.proj 0)))
def descentBody (X:Nat)(q p:PR 2):Relation 3:=
 .imp (oldRow X q) (.imp (nextRow X q) ((Relation.check p).project (p2 0 1)))
def desc (X:Nat)(q p:PR 2):Relation 0:=.all (.all (.all (descentBody X q p)))

/-- Extra argument j is untouched and allows reuse of the finite-alphabet
scoped range-comprehension and least-witness library. -/
def rangeBody (X:Nat)(q:PR 2):Relation 3:=(row X q).project (p2 0 1)
def rangeRel (X:Nat)(q:PR 2):Relation 2:=.ex (rangeBody X q)

theorem totalRowRead (X:Nat)(q:PR 2)(i a:Term):
 D T Γ ((totalBody X q).compile (p2 a i))↔D T Γ ((row X q).compile (p2 i a)):=by
 have h:=projectRead (T:=T) (Γ:=Γ) (row X q) (p2 1 0) (p2 a i)
 have e:(fun k=>p2 a i (p2 (1:Fin 2) 0 k))=p2 i a:=by funext k;cases k using Fin.cases with | zero=>rfl | succ k=>cases k using Fin.cases with | zero=>rfl | succ k=>exact Fin.elim0 k
 rw [e] at h
 exact h

theorem withRow (X:Nat)(q:PR 2)(i:Term)(goal:Form)(avoid:List Nat)
 (d:D T Γ ((total X q).compile Fin.elim0))
 (branch:∀ Δ a,a∉avoid→(∀ f∈Γ,f∈Δ)→D T Δ ((row X q).compile (p2 i (.var a)))→D T Δ goal):D T Γ goal:=by
 have ht:=allCompileElim (.ex (totalBody X q)) Fin.elim0 i d
 have e:(Fin.cases i Fin.elim0:Fin 1→Term)=singleton i:=by funext k;exact Fin.cases rfl (fun z=>Fin.elim0 z) k
 rw [e] at ht
 apply existsCompileElimFresh (totalBody X q) (singleton i) goal ht avoid
 intro a ha _ _ _
 let Δ:=Γ++[(totalBody X q).compile (Fin.cases (.var a) (singleton i))]
 have h:D T Δ ((totalBody X q).compile (p2 (.var a) i)):=by
   have e:(Fin.cases (.var a) (singleton i):Fin 2→Term)=p2 (.var a) i:=by
     funext k;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) k
   rw [←e]
   exact hyp (by simp [Δ])
 exact branch Δ a ha (fun f h=>List.mem_append_left _ h) ((totalRowRead X q i (.var a)).mp h)

theorem rangeRowRead (X:Nat)(q:PR 2)(i a j:Term):
 D T Γ ((rangeBody X q).compile (p3 i a j))↔D T Γ ((row X q).compile (p2 i a)):=by
 have h:=projectRead (T:=T) (Γ:=Γ) (row X q) (p2 0 1) (p3 i a j)
 have e:(fun k=>p3 i a j (p2 (0:Fin 3) 1 k))=p2 i a:=by
   funext k;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) k
 rw [e] at h
 exact h

theorem rangeIntro (X:Nat)(q:PR 2)(i a j:Term)(d:D T Γ ((row X q).compile (p2 i a))):
 D T Γ ((rangeRel X q).compile (p2 a j)):=by
 apply existsCompileIntro (rangeBody X q) (p2 a j) i
 exact (rangeRowRead X q i a j).mpr d

theorem withRange (X:Nat)(q:PR 2)(a j:Term)(goal:Form)(avoid:List Nat)
 (d:D T Γ ((rangeRel X q).compile (p2 a j)))
 (branch:∀ Δ i,i∉avoid→(∀ f∈Γ,f∈Δ)→D T Δ ((row X q).compile (p2 (.var i) a))→D T Δ goal):D T Γ goal:=by
 apply existsCompileElimFresh (rangeBody X q) (p2 a j) goal d avoid
 intro i hi _ _ _
 let Δ:=Γ++[(rangeBody X q).compile (p3 (.var i) a j)]
 have h:D T Δ ((rangeBody X q).compile (p3 (.var i) a j)):=hyp (by simp [Δ])
 exact branch Δ i hi (fun f h=>List.mem_append_left _ h) ((rangeRowRead X q (.var i) a j).mp h)


#print axioms withRow
#print axioms withRange
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
