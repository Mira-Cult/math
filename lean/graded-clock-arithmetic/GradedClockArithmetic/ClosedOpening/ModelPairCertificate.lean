import GradedClockArithmetic.ClosedOpening.ModelRuleRead

/-! Raw stencil budget and exact child readback in arbitrary PRA
models, using the actual finite lookup code in pairPR. -/
set_option autoImplicit false
set_option maxRecDepth 2048
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem lessBounds (x y d : M) :
    less x y Z (less d x Z O) = O ↔ y ≤ₚ x ∧ x ≤ₚ d := by
  rcases leOrLt y x with low|low
  · rw [large low]
    rcases leOrLt x d with high|high
    · rw [large high]
      exact iff_of_true rfl ⟨low,high⟩
    · rw [small high]
      exact iff_of_false (fun h => Equations.nz _ h.symm)
        (fun h => notLT _ (leTrans high h.2))
  · rw [small low]
    exact iff_of_false (fun h => Equations.nz _ h.symm)
      (fun h => notLT _ (leTrans low h.1))

theorem pairRead (d : Nat) (a : Form) (r x c : M) (ok : Fold.bodyOK d a) :
    at2 (Fold.pairPR d) (row a r x) c = O ↔
      tag x = lit 6 ∧ F (G c) = lit (formEncode a) ∧
      G (G c) = G (G (G (args x))) ∧
      linkAt (flip (F (G (G (args x))))) Z (gapAt (F (G (args x)))) (F c) = S r ∧
      G (F (args x)) = lit (treeEncode a.blankTree) ∧
      lit a.blankTree.height ≤ₚ F (F (args x)) ∧ F (F (args x)) ≤ₚ lit d := by
  let p : E := left (.proj 0)
  let q : E := right (.proj 0)
  let box := right (right p)
  let data := Graded.Code.args box
  let body := left (right p)
  let w := left data
  let carried := bothE (checkE (left (right q)) body)
    (checkE (right (right q)) (right (right (right data))))
  let shiftOK := checkE (Graded.Code.getCode (neg (left (right (right data)))) (constant 0)
    (Graded.Code.gapCode (left (right data))) (left q)) (inc (left p))
  let stencilOK := bothE (checkE (one (Fold.blankLookupCode d) body) (inc (right w)))
    (ltIf (left w) (one (Fold.heightLookupCode d) body) (constant 0)
      (ltIf (constant d) (left w) (constant 0) (constant 1)))
  change at2 (one (bothE (checkE (Graded.Code.tag box) (constant 6))
    (bothE carried (bothE shiftOK stencilOK))) (pair (.proj 0) (.proj 1)))
    (row a r x) c = O ↔ _
  unfold at2
  rw [oneE,pairE]
  simp only [Equations.proj]
  dsimp only [p,q,box,data,body,w,checkE,bothE,carried,shiftOK,stencilOK]
  change at1 _ (pairN (row a r x) c) = O ↔ _
  unfold at1
  simp only [eqvE,lessE,oneE,constE,clock_model,pra_eval,row,Aperture.PRA.push,
    Fin.cases_zero,Equations.proj,fstPair,sndPair]
  rw [ModelBuild.unaryLit,ModelBuild.unaryLit,Fold.blankLookupCode_exact ok,
    Fold.heightLookupCode_exact ok]
  simp only [show (lit 1:M) = O from rfl, show (lit 0:M) = Z from rfl,eqvOneAnd,lessBounds]
  have eq : (lit (treeEncode a.blankTree+1):M) = S (G (F (args x))) ↔
      G (F (args x)) = lit (treeEncode a.blankTree) :=
    ⟨fun h => (Equations.inj _ _ h).symm,fun h => congrArg S h.symm⟩
  rw [eq]
  simp only [and_true,and_assoc]

theorem pairShape (d : Nat) (a : Form) (r x c : M) (ok : Fold.bodyOK d a)
    (h : at2 (Fold.pairPR d) (row a r x) c = O) :
    ∃ (w : Raw.Stencil 0) (j direction age child cache : M),
      w.u = a.blankTree ∧ w.h ≤ d ∧
      x = frame 6 (pairN (lit (stencilEncode w)) (pairN j (pairN direction child))) cache ∧
      c = row a age child ∧ linkAt (flip direction) Z (gapAt j) age = S r := by
  obtain ⟨ht,hb,hx,he,tree,lo,hi⟩ := (pairRead d a r x c ok).mp h
  obtain ⟨budget,hbgt,eq⟩ := belowLit (d+1) (F (F (args x))) (leSucc hi)
  have lower : a.blankTree.height ≤ budget := by
    rw [eq] at lo
    by_cases yes : a.blankTree.height ≤ budget
    · exact yes
    · exact False.elim (notLT _ (leTrans (ltLit (Nat.lt_of_not_ge yes)) lo))
  let w : Raw.Stencil 0 := ⟨budget,a.blankTree,lower⟩
  have enc : F (args x) = lit (stencilEncode w) := by
    change F (args x) = lit (Aperture.Batch.encode budget (treeEncode a.blankTree))
    rw [litPair,←eq,←tree,decodePair]
  refine ⟨w,F (G (args x)),F (G (G (args x))),F c,G (G c),G x,rfl,
    Nat.le_of_lt_succ hbgt,?_,?_,he⟩
  · rw [← enc,hx,decodePair,decodePair,decodePair,← frameDecode x ht]
  · rw [row,←hb,decodePair,decodePair]

#print axioms pairRead
#print axioms pairShape
end Aperture.Graded.Port.Numerical.FoldModel
