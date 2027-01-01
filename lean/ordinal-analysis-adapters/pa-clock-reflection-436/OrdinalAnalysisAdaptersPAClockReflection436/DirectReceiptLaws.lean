import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
private abbrev v {n:Nat}(i:Fin n):Arg n:=.var i
local notation "⟦" f "," n "⟧" => at1 f n
def binaryDirectBody (d s:Bool):GraphMacro 4 := (.imp
  (andG (twoG (binRaw d (.proj 0) (.proj 1)) (v 0) (v 1) (v 3))
    (andG (rawDirect (if d then s else true) (v 0) (v 2)) (rawDirect (if d then !s else true) (v 1) (v 2))))
  (rawDirect true (v 3) (v 2)))
def binaryDirectLaw (d s:Bool):GraphMacro 0 := closeG 4 (binaryDirectBody d s)
def exDirectBody :GraphMacro 4 := (.imp
  (andG (twoG (exRaw (.proj 0) (.proj 1)) (v 0) (v 1) (v 3))
    (exG (exG (andG (updateDirect (v 2) (v 1) (v 4) (v 0)) (rawDirect true (v 3) (v 0))))))
  (rawDirect true (v 3) (v 2)))
def exDirectLaw :GraphMacro 0 := closeG 4 (exDirectBody )
-- Here existential binders introduce value first, then updated environment:
-- 0=e', 1=value, 2=x, 3=q, 4=e, 5=parent.
theorem binaryDirectValid (d s:Bool):holds (M:=M) (binaryDirectLaw d s) Fin.elim0 := by
  rw [binaryDirectLaw,closeHolds,binaryDirectBody]
  simp only [holds,holdsAnd,holdsTwo,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,⟨a,aa,am,af,ae⟩,⟨b,ba,bm,bf,be⟩⟩
  have amode : (if d then (⟦mode I,a⟧=O ∧ ⟦env I,a⟧=xs 2) ∨ (⟦mode I,b⟧=O ∧ ⟦env I,b⟧=xs 2)
    else (⟦mode I,a⟧=O ∧ ⟦env I,a⟧=xs 2) ∧ (⟦mode I,b⟧=O ∧ ⟦env I,b⟧=xs 2)) := by
    cases d <;> cases s <;> simp only [ite_true,ite_false,Bool.not_true,Bool.not_false] at *
    · exact ⟨⟨am,ae rfl⟩,⟨bm,be rfl⟩⟩
    · exact ⟨⟨am,ae rfl⟩,⟨bm,be rfl⟩⟩
    · exact .inr ⟨bm,be True.intro⟩
    · exact .inl ⟨am,ae True.intro⟩
  let r:=binNodeM d (xs 2) a b
  refine ⟨r,admitBinSelective d (xs 2) a b aa ba amode,?_,?_,?_⟩
  · unfold r binNodeM;rw [nodeMode];rfl
  · unfold r binNodeM
    rw [nodeForm,af,bf,←hp]
    cases d <;> simp only [at2,binRawM,binRaw,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  · intro _;unfold r binNodeM;rw [nodeEnv]
theorem exDirectValid (B:Nat→M→Prop)(ind:FullInduction B):holds (M:=M) exDirectLaw Fin.elim0 := by
  rw [exDirectLaw,closeHolds,exDirectBody]
  simp only [holds,holdsAnd,holdsTwo,holdsEx,updateDirect,holdsThree,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,value,e',he,⟨a,aa,am,af,ae⟩⟩
  have he':setDyn (xs 0) value (xs 2)=e':=he
  have af':⟦form I,a⟧=xs 1:=af
  have ae':⟦env I,a⟧=setDyn (xs 0) value (xs 2):=by rw [he'];exact ae rfl
  let r:=exNodeM (xs 0) value (xs 2) a
  refine ⟨r,admitExDyn B ind _ _ _ a aa am ae',?_,?_,?_⟩
  · unfold r exNodeM;rw [nodeMode];rfl
  · unfold r exNodeM;rw [nodeForm,af',←hp]
    simp only [at2,exRaw,pairE,constE,Equations.proj]
    rfl
  · intro _;unfold r exNodeM;rw [nodeEnv]
theorem binaryDirectDerives (d s:Bool):Derives (L2Logic.PAOnly.erase (compile (binaryDirectLaw d s) Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>binaryDirectValid d s)
theorem exDirectDerives : Derives (L2Logic.PAOnly.erase (compile exDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ B ind=>exDirectValid B ind)
#print axioms binaryDirectDerives
#print axioms exDirectDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
