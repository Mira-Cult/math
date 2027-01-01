import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzModel
import ParameterFreeReadersCoding.PrincipalPairArithmetic
import PRALogic.Completeness

/-! Model-generic literal dispatch and principal pair arithmetic, for
the exact finite-ID prefix numerical vocabulary. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

omit [Ops M] [Aperture.PRA.Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Aperture.PRA.Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Aperture.PRA.Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl

theorem litLe (a b : Nat) (h : a≤b) : (lit a : M) ≤ₚ lit b := by
  induction b generalizing a with
  | zero =>
    have he : a=0 := by omega
    subst a
    exact leR _
  | succ b ih =>
    cases a with
    | zero => exact leZ _
    | succ a => exact leSucc (ih a (by omega))

theorem litLt (a b : Nat) (h : a<b) : (lit a : M) <ₚ lit b := litLe (a+1) b (by omega)

private theorem threeE {n : Nat} (f : PR 3) (x y z : PR n) (v : Fin n→M) :
    eval (Buchholz.three f x y z) v=at3 f (eval x v) (eval y v) (eval z v) := by
  unfold Buchholz.three at3
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.elim0 l) k) j) i

private theorem numericConstE {n : Nat} (i : Nat) (v : Fin n→M) :
    eval (Aperture.Code.constant i) v=lit i := by
  induction i with
  | zero => exact Equations.zero _
  | succ i ih =>
    change eval (inc (Aperture.Code.constant i)) v=_
    rw [incE,ih]
    rfl

theorem switchLiteral {n : Nat} (t : PR n) (i k : Nat) (ps : List (PR n))
    (v : Fin n→M) (h : eval t v=lit (i+k)) :
    eval (Numeric.switch t i ps) v=eval (ps[k]?.getD .zero) v := by
  induction ps generalizing i k with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero =>
      unfold Numeric.switch
      apply eqIfSame
      rw [numericConstE,h,Nat.add_zero]
    | succ k =>
      unfold Numeric.switch
      rw [eqIfDiff]
      · apply ih (i+1) k
        rw [h]
        congr 1
        omega
      · rw [numericConstE,h]
        intro he
        have := litInjective _ _ he
        omega

theorem dispatchLiteral (ps : List (PR 2)) (tag : Nat) (w b : M) :
    at3 (Numeric.dispatcher ps) (lit tag) w b=at2 (ps[tag]?.getD .zero) w b := by
  unfold Numeric.dispatcher at3
  rw [switchLiteral (.proj 0) 0 tag _ _ (by rw [Equations.proj,push0,Nat.zero_add])]
  rw [List.getElem?_map]
  cases h:ps[tag]? with
  | none =>
    change eval .zero _=at2 (PR.zero : PR 2) w b
    rw [Equations.zero]
    unfold at2
    rw [Equations.zero]
  | some f =>
    change eval (two f (.proj 1) (.proj 2)) _=at2 f w b
    rw [twoE,Equations.proj,Equations.proj,push1,push2]

theorem otherLiteral (tag : Nat) (w : M) :
    at2 prefixOtherPR (lit tag) w=at2 (prefixRoster[tag]?.getD .zero) w Z := by
  unfold prefixOtherPR at2
  rw [threeE,Equations.proj,Equations.proj,Equations.zero,push0,push1,dispatchLiteral]
  rfl

theorem extendedLiteral (tag : Nat) (w : M) (h : tag≠0) :
    at2 (extendedCheckPR prefixOtherPR) (lit tag) w=Aperture.PRA.O ↔
      at2 (prefixRoster[tag]?.getD .zero) w Z=Aperture.PRA.O := by
  unfold at2 extendedCheckPR
  rw [chooseE,Equations.proj,push0,condNZ]
  · rw [eqIfE',twoE,Equations.proj,Equations.proj,push0,push1,otherLiteral,
      incE,Equations.zero]
    change (if at2 (prefixRoster[tag]?.getD .zero) w Z=Aperture.PRA.O then Aperture.PRA.O else Z)=Aperture.PRA.O ↔
      at2 (prefixRoster[tag]?.getD .zero) w Z=Aperture.PRA.O
    by_cases he : at2 (prefixRoster[tag]?.getD .zero) w Z=Aperture.PRA.O
    · rw [ite_eq_left he]; exact iff_of_true rfl he
    · rw [ite_eq_right he]
      exact iff_of_false (fun h=>Equations.nz _ h.symm) he
  · intro he
    exact h (litInjective tag 0 he)

theorem packedBinaryGraphModel (f : PR 2) (x y z : M) :
    at2 (packedBinaryGraphPR f) (consN x (consN y (consN z Z))) Z=Aperture.PRA.O ↔ at2 f x y=z := by
  unfold at2 packedBinaryGraphPR
  rw [eqIfE']
  let v := push (consN x (consN y (consN z Z))) (push Z Fin.elim0)
  have e1 : eval (two f (hd (.proj 0)) (hd (tl (.proj 0)))) v=at2 f x y := by
    simp only [twoE,headE,tailE,Equations.proj,v,push0,headCons,tailCons]
  have e2 : eval (hd (tl (tl (.proj 0)))) v=z := by
    simp only [headE,tailE,Equations.proj,v,push0,headCons,tailCons]
  change (if eval (two f (hd (.proj 0)) (hd (tl (.proj 0)))) v=eval (hd (tl (tl (.proj 0)))) v then eval (inc .zero) v else eval .zero v)=_ ↔ _
  rw [e1,e2,incE,Equations.zero]
  change (if at2 f x y=z then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ at2 f x y=z
  by_cases h : at2 f x y=z
  · rw [ite_eq_left h]; exact iff_of_true rfl h
  · rw [ite_eq_right h]
    exact iff_of_false (fun h=>Equations.nz _ h.symm) h

theorem packedBinaryPredModel (f : PR 2) (x y : M) :
    at2 (packedBinaryPredPR f) (consN x (consN y Z)) Z=at2 f x y := by
  unfold at2 packedBinaryPredPR
  simp only [twoE,headE,tailE,Equations.proj,push0,headCons,tailCons]
  rfl

theorem pairTagModel (i t p : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 12) (consN i (consN t (consN p Z)))=Aperture.PRA.O ↔
      pairN i t=p := by
  rw [extendedLiteral 12 _ (by decide)]
  change at2 (packedBinaryGraphPR pairPR) _ Z=Aperture.PRA.O ↔ _
  rw [packedBinaryGraphModel]
  unfold pairPR at2
  simp only [pairE,Equations.proj,push0,push1]

theorem principalLTTagModel (p q : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 2) (consN p (consN q Z))=Aperture.PRA.O ↔
      at2 Buchholz.principalComparePR p q=Aperture.PRA.O := by
  rw [extendedLiteral 2 _ (by decide)]
  change at2 (packedBinaryPredPR Buchholz.principalComparePR) _ Z=Aperture.PRA.O ↔ _
  rw [packedBinaryPredModel]

/-- Exactly the arithmetic matrix of the actual pairCrossAxiom,
valid in every PRA model, before object formula reification. -/
theorem pairCrossModel (i j : Nat) (hij : i<j) (t u p q : M)
    (hp : at2 (extendedCheckPR prefixOtherPR) (lit 12) (consN (lit i) (consN t (consN p Z)))=Aperture.PRA.O)
    (hq : at2 (extendedCheckPR prefixOtherPR) (lit 12) (consN (lit j) (consN u (consN q Z)))=Aperture.PRA.O) :
    at2 (extendedCheckPR prefixOtherPR) (lit 2) (consN q (consN p Z))≠Aperture.PRA.O := by
  intro h
  have he := (pairTagModel (lit i) t p).mp hp
  have hf := (pairTagModel (lit j) u q).mp hq
  have lt := (principalLTTagModel q p).mp h
  rw [← he,← hf,Buchholz.PRAModel.principalHeadGT _ _ _ _ (litLt i j hij)] at lt
  exact Equations.nz _ lt.symm

#print axioms pairCrossModel
end ParameterFreeReaders.ObjectID.PRAModel
