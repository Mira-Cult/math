import OriginalSeedRecoder.Transport.ZeroCutoff

/-! De Bruijn laws with changing cutoffs. The arithmetic model need not
be standard, so recursion over Lean syntax would not suffice here. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv leOrLt)
variable {M : Type} [Ops M] [Model M]

private def nextPair (x e : M) :=
  pairN (advance (head x) (F e))
    (pairN (advance (head x) (F (G e))) (G (G e)))

theorem byFour (p : M → M → M → M → M → Prop)
    (test : Test fun u => p (F u) (F (G u)) (F (G (G u))) (F (G (G (G u)))) (G (G (G (G u)))))
    (leaf : ∀ i k a b, p Z i k a b)
    (var : ∀ t x y i k a b, F t = Z → p (tree t x y) i k a b)
    (node : ∀ t x y i k a b, F t ≠ Z →
       p x (advance t i) (advance t k) a b →
       p y (advance t i) (advance t k) a b → p (tree t x y) i k a b)
    (x i k a b : M) : p x i k a b := by
  let arg : Num fun u : M => nextPair (F u) (G u) := by
    unfold nextPair advance eqv; cert_matrix
  have fork : ∀ t x y e : M,
      let e' := nextPair (tree t x y) e
      p x (F e') (F (G e')) (F (G (G e'))) (G (G (G e'))) →
      p y (F e') (F (G e')) (F (G (G e'))) (G (G (G e'))) →
      p (tree t x y) (F e) (F (G e)) (F (G (G e))) (G (G (G e))) := by
    intro t l r e
    simp only [nextPair,tagTree,fstPair,sndPair]
    by_cases h : F t = Z
    · exact fun _ _ => var _ _ _ _ _ _ _ h
    · exact node _ _ _ _ _ _ _ h
  have step := byNodes (fun v e => p v (F e) (F (G e)) (F (G (G e))) (G (G (G e))))
    test nextPair nextPair arg arg (fun _ => leaf _ _ _ _) fork x (pairN i (pairN k (pairN a b)))
  simpa only [fstPair,sndPair] using step

theorem ltAddRight {x y : M} (e : x <ₚ y) (z : M) : x ⊕ₚ z <ₚ y ⊕ₚ z := by
  unfold LTh
  rw [←addSucc]
  exact leAddRight e z

namespace Printer
variable (p : Printer)

theorem liftJoin (x i k a b : M) (h : k ≤ₚ i) (h' : i ≤ₚ k ⊕ₚ a) :
    p.shift (p.shift x k a) i b = p.shift x k (a ⊕ₚ b) := by
  revert h h'
  refine byFour (fun x i k a b => k ≤ₚ i → i ≤ₚ k ⊕ₚ a →
    p.shift (p.shift x k a) i b = p.shift x k (a ⊕ₚ b)) ?_ ?_ ?_ ?_ x i k a b
  · unfold shift act; cert_matrix
  · intro i k a b _ _;rw [shiftZ,shiftZ,shiftZ]
  · intro t l r i k a b v lki lik
    rw [shiftAt _ v,shiftVar,shiftAt _ v]
    rcases leOrLt k (G t) with h|h
    · rw [shiftHigh h,shiftHigh (leTrans lik (leAddRight h a)),shiftHigh h,addAssoc]
    · rw [shiftLow h,shiftLow (leTrans h lki),shiftLow h]
  · intro t l r i k a b nt il ir lki lik
    have h := adv_le t lik
    rw [adv_add] at h
    rw [shiftNode _ nt,shiftSmart _ nt,shiftNode _ nt,il (adv_le t lki) h,ir (adv_le t lki) h]

theorem cancelAt (x i k d a : M) (h : k ≤ₚ i) (h' : i ≤ₚ k ⊕ₚ d) :
    p.plug (p.shift x k (S d)) i a = p.shift x k d := by
  revert h h'
  refine byFour (fun x i k d a => k ≤ₚ i → i ≤ₚ k ⊕ₚ d →
    p.plug (p.shift x k (S d)) i a = p.shift x k d) ?_ ?_ ?_ ?_ x i k d a
  · unfold shift plug act; cert_matrix
  · intro i k d a _ _;rw [shiftZ,plugZ,shiftZ]
  · intro t l r i k d a v lki lik
    rw [shiftAt _ v,plugV,shiftAt _ v]
    rcases leOrLt k (G t) with h|h
    · rw [shiftHigh h,addS,substHigh _ (leSucc (leTrans lik (leAddRight h d))),predS,shiftHigh h]
    · rw [shiftLow h,substLow _ (leTrans h lki),shiftLow h]
  · intro t l r i k d a nt il ir lki lik
    have h := adv_le t lik
    rw [adv_add] at h
    rw [shiftNode _ nt,plugSmart _ nt,shiftNode _ nt,il (adv_le t lki) h,ir (adv_le t lki) h]

theorem crossAt (x i k d a : M) (h : k ≤ₚ i) :
    p.plug (p.shift x k d) (i ⊕ₚ d) a = p.shift (p.plug x i a) k d := by
  revert h
  refine byFour (fun x i k d a => k ≤ₚ i →
    p.plug (p.shift x k d) (i ⊕ₚ d) a = p.shift (p.plug x i a) k d) ?_ ?_ ?_ ?_ x i k d a
  · unfold shift plug act; cert_matrix
  · intro i k d a _;rw [shiftZ,plugZ,plugZ,shiftZ]
  · intro t l r i k d a v lki
    rw [shiftAt _ v,plugV,plugAt _ v]
    rcases leOrLt k (G t) with h|h
    · rw [shiftHigh h]
      rcases leOrLt i (G t) with g|g
      · rcases ltOrEq g with e|e
        · have q : G t ≠ Z := by intro z;rw [z] at e;exact noSuccZ _ e
          have p1 : k ≤ₚ P (G t) := by
            apply lePred;rw [pos q];exact leTrans (leSucc lki) e
          rw [substHigh _ (ltAddRight e d),substHigh _ e,shiftVar,shiftHigh p1]
          rw [←pos q,addSucc,predS,predS]
        · rw [←e,substEq,substEq,liftJoin _ _ _ _ _ _ (leZ _) (by rw [addZero];exact lki)]
      · rw [substLow _ (ltAddRight g d),substLow _ g,shiftVar,shiftHigh h]
    · rw [shiftLow h,substLow _ (leTrans (leTrans h lki) (leParts i d)),
        substLow _ (leTrans h lki),shiftVar,shiftLow h]
  · intro t l r i k d a nt il ir lki
    rw [shiftNode _ nt,plugSmart _ nt,plugNode _ nt,shiftSmart _ nt,adv_add,
        il (adv_le t lki),ir (adv_le t lki)]

#print axioms crossAt
end Printer
end Aperture.PRA.Finite.Expr
