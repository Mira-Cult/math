import GradedClockArithmetic.ClosedOpening.ModelPrior

/-! Arbitrary numerical row readbacks for the original stored-fold
inferences, including the actual predecessor table. -/
set_option autoImplicit false
set_option maxRecDepth 2048
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem eqvOneAnd (a b c : M) : eqv a b c Z = O ↔ a = b ∧ c = O := by
  by_cases h : a = b
  · rw [eqvHit _ _ h]; simp [h]
  · rw [eqvMiss _ _ h]; simp only [h,false_and]
    exact iff_of_false (fun e => Equations.nz _ e.symm) (fun e => e)

theorem eqvOneOr (a b c : M) : eqv a b O c = O ↔ a = b ∨ c = O := by
  by_cases h : a = b
  · rw [eqvHit _ _ h]; simp [h]
  · rw [eqvMiss _ _ h]; simp [h]

def checkE (x y : E) := eqIf x y (constant 1) (constant 0)
def bothE (x y : E) := eqIf x (constant 1) y (constant 0)

theorem numberRead (r x : M) (a : Form) :
    at1 Fold.numberPR (row a r x) = O ↔
      tag x = lit 7 ∧ G (args x) = O ∧ a = Fold.numberBody := by
  let p : E := .proj 0
  let box := right (right p)
  change at1 (bothE (checkE (Graded.Code.tag box) (constant 7))
    (bothE (checkE (right (Graded.Code.args box)) (constant 1))
      (checkE (left (right p)) (constant (formEncode Fold.numberBody)))))
      (row a r x) = O ↔ _
  unfold at1
  dsimp only [p,box,bothE,checkE]
  simp only [eqvE,constE,clock_model,pra_eval,row,Aperture.PRA.push,
    Fin.cases_zero,Equations.proj,fstPair,sndPair]
  simp only [show (lit 1:M) = O from rfl, show (lit 0:M) = Z from rfl,eqvOneAnd]
  have eq : (lit (formEncode a) : M) = lit (formEncode Fold.numberBody) ↔ a = Fold.numberBody :=
    ⟨fun h => formEncode_inj (Packed.litInjective _ _ h),fun e => by rw [e]⟩
  rw [eq]
  simp

theorem frameDecode (x : M) {t : Nat} (h : tag x = lit t) :
    x = frame t (args x) (G x) := by
  unfold frame tag args at *
  rw [← h,decodePair,decodePair]

theorem guardRead (r x c : M) (a : Form) :
    at2 Fold.guardPR (row a r x) c = O ↔
      tag x = lit 9 ∧ F (G c) = lit (formEncode a) ∧
      G (G c) = G (G (G (args x))) ∧
      linkAt (F (G (G (args x)))) Z (F (G (args x))) (F c) = S r := by
  let p : E := left (.proj 0)
  let q : E := right (.proj 0)
  let box := right (right p)
  let data := Graded.Code.args box
  let carried := bothE (checkE (left (right q)) (left (right p)))
    (checkE (right (right q)) (right (right (right data))))
  change at2 (one (bothE (checkE (Graded.Code.tag box) (constant 9))
    (bothE carried (checkE (Graded.Code.getCode (left (right (right data))) (constant 0)
      (left (right data)) (left q)) (inc (left p))))) (pair (.proj 0) (.proj 1)))
    (row a r x) c = O ↔ _
  unfold at2
  rw [oneE,pairE]
  simp only [Equations.proj]
  dsimp only [p,q,box,data,checkE,bothE,carried]
  change at1 _ (pairN (row a r x) c) = O ↔ _
  unfold at1
  simp only [eqvE,constE,clock_model,pra_eval,row,Aperture.PRA.push,
    Fin.cases_zero,Equations.proj,fstPair,sndPair]
  simp only [show (lit 1:M) = O from rfl, show (lit 0:M) = Z from rfl,eqvOneAnd]
  simp only [and_true,and_assoc]

theorem numberShape (r x : M) (a : Form) (h : at1 Fold.numberPR (row a r x) = O) :
    a = Fold.numberBody ∧ ∃ v cache, x = frame 7 (pairN v O) cache := by
  obtain ⟨ht,ha,hb⟩ := (numberRead r x a).mp h
  refine ⟨hb,F (args x),G x,?_⟩
  rw [← ha,decodePair,← frameDecode x ht]

theorem guardShape (r x c : M) (a : Form) (h : at2 Fold.guardPR (row a r x) c = O) :
    ∃ height m direction age child cache,
      x = frame 9 (pairN height (pairN m (pairN direction child))) cache ∧
      c = row a age child ∧ linkAt direction Z m age = S r := by
  obtain ⟨ht,hb,hx,he⟩ := (guardRead r x c a).mp h
  refine ⟨F (args x),F (G (args x)),F (G (G (args x))),F c,
    G (G c),G x,?_,?_,?_⟩
  · rw [hx,decodePair,decodePair,decodePair,← frameDecode x ht]
  · rw [row,← hb,decodePair,decodePair]
  · exact he

/-- A successful non-number, non-closure inference has a genuinely
earlier certified table for one accepted original unary premise. -/
theorem unaryEarlier (n d : Nat) (a : Form) (r x t : M)
    (ok : certified n d (row a r x) (consN (row a r x) t))
    (nnum : at1 Fold.numberPR (row a r x) ≠ O)
    (nclos : at2 (Fold.closurePR n d) (row a r x) t ≠ O) :
    ∃ u c, u <ₚ consN (row a r x) t ∧ certified n d c u ∧
      (at2 Fold.guardPR (row a r x) c = O ∨ at2 (Fold.pairPR d) (row a r x) c = O) := by
  obtain ⟨hr,hv⟩ := (certificateCons n d _ _).mp ok
  rw [ruleEval,eqvOneAnd,eqvOneOr,eqvOneOr] at hr
  rcases hr.2 with yes|yes|hp
  · exact False.elim (nnum yes)
  · exact False.elim (nclos yes)
  change at2 (Fold.anyPR (unaryPremise d)) (row a r x) t = O at hp
  obtain ⟨u,_,hle,_,hu,hc⟩ := priorWitness n d (unaryPremise d) (row a r x) t hv hp
  refine ⟨u,head u,leTrans (leSucc hle) (consGrows _ _),hc,?_⟩
  unfold at2 unaryPremise at hu
  rw [eqvE,constE] at hu
  change eqv (at2 Fold.guardPR (row a r x) (head u)) O O
    (at2 (Fold.pairPR d) (row a r x) (head u)) = O at hu
  exact (eqvOneOr _ _ _).mp hu

#print axioms numberShape
#print axioms guardShape
#print axioms unaryEarlier
end Aperture.Graded.Port.Numerical.FoldModel
