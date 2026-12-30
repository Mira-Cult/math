import OriginalSeedRecoder.Arithmetic.PRAWords

/-! Strict linearity of the exact numerical comparison symbols, in
    quantifier-free PRA. Invalid words are part of the order, not
    excused by a precondition. No well-foundedness is used. -/
namespace Aperture.PRA.Linear
open Bridge Code Graded Graded.PrimitiveDescent Levels Object
open Rows Exec

variable {M : Type} [Ops M] [Model M]
variable {x y z a b u v : M}

def Law (p : PR 2) (x y z : M) :=
  (at2 p x x ≠ O) ∧
  (at2 p x y = O → at2 p y z = O → at2 p x z = O) ∧
  (x = y ∨ at2 p x y = O ∨ at2 p y x = O)

theorem zeroNot : (Z:M) ≠ O := Ne.symm (Equations.nz _)

theorem numeric (x y : M) : less x y O Z = O ↔ x <ₚ y := by
  rcases leOrLt y x with h|h
  · rw [large h]
    exact ⟨fun e => False.elim (zeroNot e),fun a => False.elim (notLT _ (leTrans a h))⟩
  rw [small h];exact ⟨fun _ => h,fun _ => rfl⟩

theorem tri (x y : M) : x = y ∨ x <ₚ y ∨ y <ₚ x := by
  rcases leOrLt x y with le|lt
  · rcases ltOrEq le with l|e
    · exact .inr (.inl l)
    exact .inl e
  exact .inr (.inr lt)

theorem beforeNil (a v : M) : at2 compareWords (consN a v) Z = O :=
  skipSuccess (i:=Z) (runZ _ _) (leZ _)

theorem afterNil (x : M) : at2 compareWords Z x ≠ O := by
  rw [Specialize.words,runZ]
  unfold at1 finalTest
  simp only [pra_eval,push,Fin.cases_zero]
  exact zeroNot

theorem diff (e : a ≠ b) (u v : M) :
    at2 compareWords (consN a u) (consN b v) = O ↔ a <ₚ b := by
  have t : at1 skip (pairN (consN a u) (consN b v)) =
      pairN (consN a u) (consN b v) := by
    unfold at1 skip
    simp only [push,Fin.cases_zero,pra_eval,pra_exec,eqvMiss _ _ e,consN,head]
  rw [Specialize.words,runStable t,← numeric]
  unfold at1 finalTest
  simp only [push,Fin.cases_zero,pra_eval,pra_exec,consN,head]
  rfl

theorem lessLetter (h : a <ₚ b) (u v : M) :
    at2 compareWords (consN a u) (consN b v) = O :=
  (diff (ltNe h) u v).mpr h

theorem offOrSame (h : at2 compareWords (consN a u) (consN b v) = O) :
    a <ₚ b ∨ (a = b ∧ at2 compareWords u v = O) := by
  by_cases e : a = b
  · subst b; rw [Specialize.cancel] at h; exact .inr ⟨rfl,h⟩
  exact .inl ((diff e _ _).mp h)

theorem nilLaw (y z : M) : Law compareWords Z y z := by
  refine ⟨afterNil _,fun a => False.elim (afterNil _ a),?_⟩
  rcases Specialize.split y with rfl|⟨a,t,rfl⟩
  · exact .inl rfl
  exact .inr (.inr (beforeNil ..))

theorem consLaw (x y z : M) (ih : Law compareWords (tail x) (tail y) (tail z)) :
    Law compareWords x y z := by
  rcases Specialize.split x with rfl|⟨a,u,rfl⟩
  · exact nilLaw _ _
  simp only [tailCons] at ih
  refine ⟨fun e => ih.1 (by rw [Specialize.cancel] at e;exact e),?_,?_⟩
  · intro e f
    rcases Specialize.split y with rfl|⟨b,v,rfl⟩
    · exact False.elim (afterNil _ f)
    rcases Specialize.split z with rfl|⟨c,w,rfl⟩
    · exact beforeNil ..
    simp only [tailCons] at ih
    rcases offOrSame e with ab|⟨rfl,ab⟩ <;> rcases offOrSame f with bc|⟨rfl,bc⟩
    · exact lessLetter (leTrans ab (leTrans (leStep _) bc)) _ _
    · exact lessLetter ab _ _
    · exact lessLetter bc _ _
    rw [Specialize.cancel];exact ih.2.1 ab bc
  · rcases Specialize.split y with rfl|⟨b,v,rfl⟩
    · exact .inr (.inl (beforeNil ..))
    rcases tri a b with rfl|lt|gt
    · simp only [tailCons] at ih
      rw [Specialize.cancel,Specialize.cancel]
      rcases ih.2.2 with e|h
      · exact .inl (congrArg (consN a) e)
      exact .inr h
    · exact .inr (.inl (lessLetter lt _ _))
    exact .inr (.inr (lessLetter gt _ _))

theorem words (x y z : M) : Law compareWords x y z := by
  let n := width x
  have loop : ∀ j, j ≤ₚ n → Law compareWords (drop (n ⊖ₚ j) x)
      (drop (n ⊖ₚ j) y) (drop (n ⊖ₚ j) z) := by
    refine Model.induction _ (by unfold Law drop;pra_matrix) ?_ ?_
    · intro _;rw [subZ,widthEnd];exact nilLaw _ _
    intro j ih e
    have a := ih (leTrans (leStep _) e)
    rw [ltDiff e,dropS,dropS,dropS] at a
    exact consLaw _ _ _ a
  have ok := loop n (leR _)
  rw [subSelf,dropZ,dropZ,dropZ] at ok
  exact ok

#print axioms words

def valid (x : M) := at1 Wide.literalValid x

theorem literalAt (x y : M) :
    at2 Wide.literal x y = cond (valid x) (cond (valid y) (less x y O Z) O)
      (cond (valid y) Z (at2 compareWords (S x) (S y))) := by
  unfold at2 Wide.literal
  simp only [pra_eval,pra_exec,push,Fin.cases_zero]
  rfl

theorem literal (x y z : M) : Law Wide.literal x y z := by
  have ww := words (S x) (S y) (S z)
  simp only [Law,literalAt]
  refine ⟨?_,?_,?_⟩
  · by_cases a : valid x = Z
    · rw [a,condZ,condZ];exact fun h => notLT _ ((numeric _ _).mp h)
    rw [condNZ a,condNZ a];exact ww.1
  · by_cases a : valid x = Z <;> by_cases b : valid y = Z <;> by_cases c : valid z = Z <;>
      simp (disch := assumption) only [a,b,c,condZ,condNZ,zeroNot,false_implies,implies_true,numeric]
    · exact fun p q => leTrans p (leTrans (leStep _) q)
    exact ww.2.1
  · by_cases a : valid x = Z <;> by_cases b : valid y = Z <;>
      simp (disch := assumption) only [a,b,condZ,condNZ,zeroNot,or_true,true_or,numeric]
    · exact tri x y
    rcases ww.2.2 with h|h
    · exact .inl (Equations.inj _ _ h)
    exact .inr h

open Encoded (cmp)

def seatAt (g x : M) := pairN g (S x)

theorem cmpAt (g x y : M) :
    at3 cmp g x y = O ↔ F x <ₚ F y ∨ (F x = F y ∧
      at2 Wide.literal (seatAt g x) (seatAt g y) = O) := by
  have a : at3 cmp g x y =
      less (F x) (F y) O
        (eqv (F x) (F y) (at2 Wide.literal (seatAt g x) (seatAt g y)) Z) := by
    unfold at3 cmp
    simp only [pra_eval,pra_exec,push,Fin.cases_zero]
    rfl
  rw [a]
  rcases leOrLt (F y) (F x) with k|k
  · rw [large k]
    have nlt : ¬ F x <ₚ F y := fun l => notLT _ (leTrans l k)
    by_cases e : F x = F y
    · rw [eqvHit _ _ e];simp only [notLT,e,true_and,false_or]
    rw [eqvMiss _ _ e];simp only [nlt,e,false_and,false_or,zeroNot]
  rw [small k];exact ⟨fun _ => .inl k,fun _ => rfl⟩

def Dynamic (g x y z : M) :=
  (at3 cmp g x x ≠ O) ∧
  (at3 cmp g x y = O → at3 cmp g y z = O → at3 cmp g x z = O) ∧
  (x = y ∨ at3 cmp g x y = O ∨ at3 cmp g y x = O)

theorem dynamic (g x y z : M) : Dynamic g x y z := by
  obtain ⟨irr,trans,total⟩ := literal (seatAt g x) (seatAt g y) (seatAt g z)
  refine ⟨fun e => ?_,?_,?_⟩
  · rcases (cmpAt g x x).mp e with h|h
    · exact notLT _ h
    exact irr h.2
  · intro p q;apply (cmpAt ..).mpr
    rcases (cmpAt ..).mp p with p|⟨p,c⟩ <;> rcases (cmpAt ..).mp q with q|⟨q,d⟩
    · exact .inl (leTrans p (leTrans (leStep _) q))
    · exact .inl (q ▸ p)
    · exact .inl (p.symm ▸ q)
    exact .inr ⟨p.trans q,trans c d⟩
  · rcases tri (F x) (F y) with e|t|t
    · rcases total with v|v|v
      · apply Or.inl;apply Equations.inj
        have b := congrArg G v
        rw [seatAt,seatAt,sndPair,sndPair] at b
        exact b
      · exact .inr (.inl ((cmpAt ..).mpr (.inr ⟨e,v⟩)))
      exact .inr (.inr ((cmpAt ..).mpr (.inr ⟨e.symm,v⟩)))
    · exact .inr (.inl ((cmpAt ..).mpr (.inl t)))
    exact .inr (.inr ((cmpAt ..).mpr (.inl t)))

theorem bare (g : Nat) (x y z : M) : Law (Widths.bare g) x y z := by
  have h := dynamic (lit g) x y z
  simp only [Dynamic,Specialize.same] at h
  exact h

def strictOrder (test : Tm → Tm → Tm) :=
  let x := Tm.var 0
  let y := Tm.var 1
  let z := Tm.var 2
  let rel (i j : Tm) := Joint.yes (test i j)
  Fm.conj (rel x x).neg <|
    Fm.conj (.imp (rel x y) (.imp (rel y z) (rel x z))) <|
    Fm.disj (.eq x y) (.disj (rel x y) (rel y x))

def matrix (p : PR 2) := strictOrder (Tm.two p)
def dynamicMatrix := strictOrder (Tm.three cmp (.var 3))

theorem derive (p : PR 2) (h : ∀ (T : Type) [Ops T] [Model T] (x y z : T), Law p x y z) :
    Derives Object.plain [] (matrix p) := by
  apply Object.complete
  intro T o m _ ν _
  simp only [matrix,strictOrder,Fm.holdsConj,Fm.holdsDisj,Fm.holdsNeg,Fm.holds,
    Joint.readYes,Tm.valTwo,Tm.val]
  exact h T _ _ _

theorem literalOrder : Derives Object.plain [] (matrix Wide.literal) :=
  derive _ (fun _ _ _ => literal)

theorem bareOrder (g : Nat) : Derives Object.plain [] (matrix (Widths.bare g)) :=
  derive _ (fun _ _ _ => bare g)

theorem cmpOrder : Derives Object.plain [] dynamicMatrix := by
  apply Object.complete
  intro T o m _ ν _
  simp only [dynamicMatrix,strictOrder,Fm.holdsConj,Fm.holdsDisj,Fm.holdsNeg,Fm.holds,
    Joint.readYes,Tm.valThree,Tm.val]
  exact dynamic _ _ _ _

#print axioms cmpOrder
#print axioms literalOrder
#print axioms bareOrder
end Aperture.PRA.Linear
