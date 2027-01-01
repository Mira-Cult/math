import OrdinalAnalysisAdaptersSelectedArithmeticSource436.TowerCaseRead
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.StreamDescent
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadMinimum
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetFixedSubstitution

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Aperture.Bridge
open OrdinalProperties.Goodstein.Coded
open BeeperPA.Ordinal.Coding
open _root_.OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
variable {T:Form→Prop}{Γ:List Form}

theorem numVars (j:Nat):(Term.num j).vars=[]:=by induction j <;> simp_all [Term.num,Term.vars]

theorem alphabetAt (j:Nat):L2Logic.ACA0.Derives T (alphabetMinimum (.num j)):=by
 induction j with
 | zero=>exact alphabetMinimumZero
 | succ j ih=>exact .mp (alphabetMinimumSuccessorAt (.num j) (by simp [numVars]) (by simp [numVars])) ih

def domRel:Relation 2:=.check (projectPR domainCode (p2 1 0))
def badRange (X:Nat)(q:PR 2):Relation 2:=.and (rangeRel X q) (.neg domRel)
def goodRange (X:Nat)(q:PR 2):Relation 2:=.and (rangeRel X q) domRel

theorem domainRead (a j:Term):
 D T Γ (domRel.compile (p2 a j))↔D T Γ (graph domainCode (p2 j a) (.num 1)):=by
 have h:=projectCheckRead (T:=T) (Γ:=Γ) domainCode (p2 1 0) (p2 a j)
 have e:(fun k=>p2 a j (p2 (1:Fin 2) 0 k))=p2 j a:=by
   funext k;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) k
 rw [e] at h;exact h

theorem domainNegRead (a j:Term):
 D T Γ (.neg (domRel.compile (p2 a j)))↔D T Γ (.neg (graph domainCode (p2 j a) (.num 1))):=by
 constructor
 · intro d
   apply mp ((under T Γ).contrapos ?_) d
   apply introImp
   exact (domainRead a j).mpr (hyp (by simp))
 · intro d
   apply mp ((under T Γ).contrapos ?_) d
   apply introImp
   exact (domainRead a j).mp (hyp (by simp))

theorem singletonPair (a j:Term):(Fin.cases a (singleton j):Fin 2→Term)=p2 a j:=by
 funext i;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) i

theorem badIntro (X:Nat)(q:PR 2)(j a i:Term)
 (h:D T Γ ((row X q).compile (p2 i a)))
 (d:D T Γ (.neg (graph domainCode (p2 j a) (.num 1)))) :
 D T Γ ((badRange X q).compile (p2 a j)):=
 (under T Γ).and_intro (rangeIntro X q i a j h) ((domainNegRead a j).mpr d)

theorem badExistsIntro (X:Nat)(q:PR 2)(j a i:Term)
 (h:D T Γ ((row X q).compile (p2 i a)))
 (d:D T Γ (.neg (graph domainCode (p2 j a) (.num 1)))) :
 D T Γ ((Relation.ex (badRange X q)).compile (singleton j)):=by
 apply existsCompileIntro (badRange X q) (singleton j) a
 rw [singletonPair]
 exact badIntro X q j a i h d

theorem badParts (X:Nat)(q:PR 2)(j a:Term)(h:D T Γ ((badRange X q).compile (p2 a j))):
 D T Γ ((rangeRel X q).compile (p2 a j)) ∧
 D T Γ (.neg (graph domainCode (p2 j a) (.num 1))):=
 ⟨mp ((under T Γ).and_left _ _) h,(domainNegRead a j).mp (mp ((under T Γ).and_right _ _) h)⟩

theorem validFromNoBad (X:Nat)(q:PR 2)(j a i:Term)
 (h:D T Γ ((row X q).compile (p2 i a)))
 (d:D T Γ (.neg ((Relation.ex (badRange X q)).compile (singleton j)))) :
 D T Γ (graph domainCode (p2 j a) (.num 1)):=by
 let goal:=graph domainCode (p2 j a) (.num 1)
 apply mp ((under T Γ).clavius goal)
 apply introImp
 let Δ:=Γ++[.neg goal]
 have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
 have d':D T Δ ((Relation.ex (badRange X q)).compile (singleton j)):=
   badExistsIntro X q j a i (weaken h ext) (hyp (by simp [Δ,goal]))
 exact mp (mp ((under T Δ).ex_falso _ _) (weaken d ext)) d'

/-- The invalid padding case uses only literal arithmetic least-number
induction and actual comparison readback. -/
theorem invalidRangeContradiction (X:Nat)(q:PR 2)(j:Nat)(goal:Form)
 (d:D T Γ ((total X q).compile Fin.elim0))
 (s:D T Γ ((desc X q (towerComparator j)).compile Fin.elim0))
 (bad:D T Γ ((Relation.ex (badRange X q)).compile (singleton (.num j)))):D T Γ goal:=by
 let J:=Term.num j
 let ts:=singleton J
 apply withLeastRelationWitness (badRange X q) ts goal bad []
 intro Δ x y xy _ _ hx _ ex min pref
 rw [singletonPair] at min
 obtain ⟨range,invalid⟩:=badParts X q J (.var y) min
 apply withRange X q (.var y) J goal [] range
 intro Ξ i _ ex2 row'
 let P:=Form.imp (.lt (.var x) (.var y)) (.neg ((badRange X q).compile (Fin.cases (.var x) ts)))
 apply withNextLower X q (towerComparator j) (.var i) (.var y) goal (boundNums P) (weaken d (fun f hf=>ex2 f (ex f hf))) (weaken s (fun f hf=>ex2 f (ex f hf))) row'
 intro Ω b fresh ex3 row lt
 have inv:=weaken invalid (fun f hf=>ex3 f (ex2 f hf))
 have invalidNext:=invalidRetainRead j (.var b) (.var y) lt inv
 have numerical:=invalidNaturalRead j (.var b) (.var y) lt inv
 have newBad:=badIntro X q J (.var b) (.succ (.var i)) row invalidNext
 have rej:=leastRelationRejectAtVar (badRange X q) ts x y b xy hx fresh (weaken pref (fun f hf=>ex3 f (ex2 f hf))) numerical
 rw [singletonPair] at rej
 exact mp (mp ((under T Ω).ex_falso _ _) rej) newBad

#print axioms alphabetAt
#print axioms invalidRangeContradiction
end OrdinalAnalysisAdaptersSelectedArithmeticSource436
