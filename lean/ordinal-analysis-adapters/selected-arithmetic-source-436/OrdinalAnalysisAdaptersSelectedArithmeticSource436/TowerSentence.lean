import OrdinalAnalysisAdaptersSelectedArithmeticSource436.TowerWO
import ArithmeticCalculusL2

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open Aperture.Bridge
open _root_.OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
variable {T:Form→Prop}

def towerTotal (q:PR 2):Form:=(total 1 q).compile Fin.elim0
def towerDesc (q:PR 2)(j:Nat):Form:=(desc 1 q (towerComparator j)).compile Fin.elim0
def towerBad (q:PR 2)(j:Nat):Form:=(Relation.ex (badRange 1 q)).compile (singleton (.num j))
def noDescendingSentence (q:PR 2)(j:Nat):Form:=
 .all1 1 (.imp (towerTotal q) (.imp (towerDesc q j) .bot))

theorem totalSets (q:PR 2):(towerTotal q).freeSetVars=[1]:=by
 rw [towerTotal,Relation.compile_setVars]
 rfl
theorem descSets (q:PR 2)(j:Nat):(towerDesc q j).freeSetVars=[1,1]:=by
 rw [towerDesc,Relation.compile_setVars]
 rfl
theorem badSets (q:PR 2)(j:Nat):(towerBad q j).freeSetVars=[1]:=by
 rw [towerBad,Relation.compile_setVars]
 rfl

theorem badNumClosed (q:PR 2)(j:Nat):(towerBad q j).freeNumVars=[]:=by
 apply List.eq_nil_iff_forall_not_mem.mpr
 intro x h
 obtain ⟨k,hk⟩:=compile_numScope (Relation.ex (badRange 1 q)) (singleton (.num j)) x h
 simp [Stream.singleton,numVars] at hk

theorem validFresh1 (q:PR 2)(j:Nat):
 ∀ f∈[towerTotal q,towerDesc q j,.neg (towerBad q j)],1∉f.freeNumVars:=by
 intro f hf
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl|rfl|rfl
 · rw [towerTotal,closedNumerical];simp
 · rw [towerDesc,closedNumerical];simp
 · change 1∉(towerBad q j).freeNumVars
   rw [badNumClosed];simp

theorem validFreshSet (q:PR 2)(j:Nat):
 ∀ f∈[towerTotal q,towerDesc q j,.neg (towerBad q j)],0∉f.freeSetVars:=by
 intro f hf
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl|rfl|rfl
 · rw [totalSets];decide
 · rw [descSets];decide
 · change 0∉(towerBad q j).freeSetVars
   rw [badSets];decide

/-- Actual original ACA0 derivation: each finite hereditary CNF tower,
including every invalid raw code in the numerical padding, has no
descending total stream. The pairing is parameterized and exact. -/
theorem noDescendingDerives (q:PR 2)(j:Nat):L2Logic.ACA0.Derives T (noDescendingSentence q j):=by
 change D T [] (noDescendingSentence q j)
 unfold noDescendingSentence
 apply gen1
 · apply introImp
   apply introImp
   let G:List Form:=[towerTotal q,towerDesc q j]
   let B:=towerBad q j
   have bad:D T G (.imp B .bot):=by
     apply introImp
     let Δ:=G++[B]
     have t:D T Δ (towerTotal q):=hyp (by simp [Δ,G])
     have d:D T Δ (towerDesc q j):=hyp (by simp [Δ,G])
     have h:D T Δ B:=hyp (by simp [Δ])
     exact invalidRangeContradiction 1 q j .bot t d h
   have good:D T G (.imp (.neg B) .bot):=by
     apply introImp
     let Δ:=G++[.neg B]
     have t:D T Δ (towerTotal q):=hyp (by simp [Δ,G])
     have d:D T Δ (towerDesc q j):=hyp (by simp [Δ,G])
     have n:D T Δ (.neg B):=hyp (by simp [Δ])
     exact validRangeContradiction 1 q j .bot (by decide)
       (validFresh1 q j) (validFreshSet q j) (by decide) t d n
   exact mp ((under T G).or_elim bad good) ((under T G).imp_id (.neg B))
 · intro f hf;contradiction

theorem noDescendingSetClosed (q:PR 2)(j:Nat):(noDescendingSentence q j).freeSetVars=[]:=by
 simp [noDescendingSentence,Form.freeSetVars,totalSets,descSets,Form.bot]

theorem stockNoDescending (q:PR 2)(j:Nat):
 Nonempty (ArithmeticCalculusL2.Typed []
  (ArithmeticCalculusL2.Named.closedForm (noDescendingSentence q j) (noDescendingSetClosed q j))) :=
 ArithmeticCalculusL2.Named.closedDerives _ (noDescendingDerives q j)

#print axioms noDescendingDerives
#print axioms stockNoDescending
end OrdinalAnalysisAdaptersSelectedArithmeticSource436
