import FiniteOrderAnalysis.HenkinDefinableOrders
import FiniteOrderAnalysis.HenkinWordPrefix

/-! Internal well-foundedness of nonincreasing finite exponent words.
The proof chooses a least failing exponent bound and then removes its
leading repetition. It uses only definable numerical and set induction
in the original Henkin model, not external induction on its numbers. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinExponentOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinWordPrefix
noncomputable section
variable {B : Base}

structure WordSpec (B : Base) (r : Q B → Q B → Prop) where
  good : Q B → Prop
  before : Q B → Q B → Prop
  goodSeen : UnaryVisible B good
  beforeSeen : BinaryVisible B before
  empty : ∀ y, ¬ before y 0
  cons : ∀ i y j x, before (push i y) (push j x) → r i j ∨ (i=j ∧ before y x)
  nonincreasing : ∀ i w, good (push i w) → good w ∧ (w≠0 → head w=i ∨ r (head w) i)

def Bound (r : Q B → Q B → Prop) (a w : Q B) : Prop :=
  w=0 ∨ head w=a ∨ r (head w) a

def Strict (r : Q B → Q B → Prop) (a w : Q B) : Prop :=
  w=0 ∨ r (head w) a

def Guard {r : Q B → Q B → Prop} (E : WordSpec B r) (P : Q B → Prop) (y x : Q B) : Prop :=
  E.good y ∧ E.good x ∧ P y ∧ P x ∧ E.before y x

theorem boundSeen {r : Q B → Q B → Prop} (hr : BinaryVisible B r) : BinaryVisible B (Bound r) := by
  intro Y a u v h tu tv
  exact Form.disj (same tv (Term.fixed h 0)) (Form.disj (same tv.head tu) (hr h tv.head tu))

theorem strictSeen {r : Q B → Q B → Prop} (hr : BinaryVisible B r) : BinaryVisible B (Strict r) := by
  intro Y a u v h tu tv
  exact Form.disj (same tv (Term.fixed h 0)) (hr h tv.head tu)

theorem boundedSeen {r : Q B → Q B → Prop} (E : WordSpec B r) (hr : BinaryVisible B r) :
    TernaryVisible B (fun a => Guard E (Bound r a)) := by
  intro Y a u y x h tu ty tx
  exact Form.conj (E.goodSeen h ty) (Form.conj (E.goodSeen h tx)
    (Form.conj (boundSeen hr h tu ty) (Form.conj (boundSeen hr h tu tx) (E.beforeSeen h ty tx))))

theorem boundDown {r : Q B → Q B → Prop} (E : WordSpec B r)
    (trans : ∀ a b c, r a b → r b c → r a c) {a y x : Q B}
    (h : E.before y x) (hx : Bound r a x) : Bound r a y := by
  rcases word y with rfl|⟨i,u,rfl⟩
  · exact Or.inl rfl
  rcases word x with rfl|⟨j,v,rfl⟩
  · exact (E.empty _ h).elim
  have hb : j=a ∨ r j a := by simpa [Bound] using hx
  rcases E.cons _ _ _ _ h with e|⟨e,_⟩
  · rcases hb with b|b
    · exact Or.inr (Or.inr (by simpa [b] using e))
    · exact Or.inr (Or.inr (by simpa using trans _ _ _ e b))
  · subst i
    exact Or.inr (by simpa using hb)

theorem inBound {r : Q B → Q B → Prop} (a : Q B) (hr : BinaryVisible B r) :
    UnaryVisible B (Bound r a) := fun h t => boundSeen hr h (Term.fixed h a) t

/-- Intersect a pruning set with a downward-closed visible predicate,
and keep an actual witness in that intersection. -/
theorem badNarrow {r : Q B → Q B → Prop} (E : WordSpec B r)
    {P S : Q B → Prop} (vis : UnaryVisible B S)
    (A : Nat) (steps : ∀ x, Mem B A x → ∃ y, Mem B A y ∧ Guard E P y x)
    (ne : ∃ x, Mem B A x ∧ S x)
    (lower : ∀ x y, S x → E.before y x → S y) : Bad B (Guard E S) := by
  let R (x : Q B) := Mem B A x ∧ S x
  have rv : UnaryVisible B R := fun h t => Form.conj (memVisible A h t) (vis h t)
  obtain ⟨C,hC⟩ := (unaryPredicate rv).comprehension B.enough
  have conv (x : Q B) : Mem B C x ↔ R x := by simpa only [Mem,lit_raw] using hC (raw x)
  refine ⟨C,?_,?_⟩
  · obtain ⟨x,hx⟩ := ne; exact ⟨x,(conv x).mpr hx⟩
  · intro x hx
    obtain ⟨xa,xS⟩ := (conv x).mp hx
    obtain ⟨y,ya,yg,xg,_,_,h⟩ := steps x xa
    have yS := lower x y xS h
    exact ⟨y,(conv y).mpr ⟨ya,yS⟩,yg,xg,yS,xS,h⟩

/-- Every failure lies in some concrete maximal-head cutoff. The stronger
predicate P is retained only to obtain its actual bound witness. -/
theorem someBoundFailure {r : Q B → Q B → Prop} (E : WordSpec B r)
    (hr : BinaryVisible B r) (trans : ∀ a b c, r a b → r b c → r a c)
    {P : Q B → Prop} (bad : Bad B (Guard E P)) :
    ∃ x, P x ∧ x≠0 ∧ Bad B (Guard E (Bound r (head x))) := by
  obtain ⟨A,⟨x,hx⟩,steps⟩ := bad
  obtain ⟨y,_,_,_,_,px,h⟩ := steps x hx
  have nz : x≠0 := fun e => E.empty y (e ▸ h)
  refine ⟨x,px,nz,badNarrow E (inBound (head x) hr) A steps ⟨x,hx,Or.inr (Or.inl rfl)⟩ ?_⟩
  intro z w hz hw
  exact boundDown E trans hw hz

/-- Remove all leading copies of the bound. The remainder is a valid
word strictly below the bound, unless it is empty. -/
theorem restGood {r : Q B → Q B → Prop} (E : WordSpec B r) (hr : BinaryVisible B r)
    (a : Q B) : ∀ w, E.good w → Bound r a w → E.good (rest a w 0) ∧ Strict r a (rest a w 0) := by
  let P (w : Q B) := E.good w → Bound r a w → E.good (rest a w 0) ∧ Strict r a (rest a w 0)
  have vis : Predicate B P := by
    have h := root.next .nat
    have w := Term.here B base
    have ta := Term.fixed h a
    have t := termRest ta w (Term.fixed h 0)
    exact Form.arr (E.goodSeen h w) (Form.arr (boundSeen hr h ta w)
      (Form.conj (E.goodSeen h t) (strictSeen hr h ta t)))
  apply wordInd vis
  · intro g _; rw [restZero]; exact ⟨g,Or.inl rfl⟩
  · intro i w ih g bw
    by_cases h : i=a
    · subst i
      rw [restCons]
      obtain ⟨gtail,rel⟩ := E.nonincreasing _ _ g
      apply ih gtail
      by_cases e : w=0
      · exact Or.inl e
      · exact Or.inr (rel e)
    · rw [restDiff _ _ _ _ h]
      refine ⟨g,Or.inr ?_⟩
      have hh : i=a ∨ r i a := by simpa [Bound] using bw
      simp only [head_push]
      exact hh.resolve_left h

theorem compareStrip {r : Q B → Q B → Prop} (E : WordSpec B r) (hr : BinaryVisible B r)
    (asymm : ∀ a b, r a b → ¬ r b a) (a : Q B) :
    ∀ x y, E.good x → E.good y → Bound r a x → Bound r a y → E.before y x →
      count a y 0 < count a x 0 ∨ (count a y 0=count a x 0 ∧ E.before (rest a y 0) (rest a x 0)) := by
  let P (x : Q B) := ∀ y, E.good x → E.good y → Bound r a x → Bound r a y → E.before y x →
      count a y 0 < count a x 0 ∨ (count a y 0=count a x 0 ∧ E.before (rest a y 0) (rest a x 0))
  have vis : Predicate B P := by
    apply allQ
    have h := (root.next .nat).next .nat
    have x := (Term.here B base).old (s:=.nat)
    have y := Term.here B (ext .nat base)
    have ta := Term.fixed h a
    have z := Term.fixed h (0 : Q B)
    have cy := termCount ta y z
    have cx := termCount ta x z
    have ry := termRest ta y z
    have rx := termRest ta x z
    exact Form.arr (E.goodSeen h x) (Form.arr (E.goodSeen h y)
      (Form.arr (boundSeen hr h ta x) (Form.arr (boundSeen hr h ta y)
      (Form.arr (E.beforeSeen h y x)
        (Form.disj (seenLt cy cx) (Form.conj (same cy cx) (E.beforeSeen h ry rx)))))))
  apply wordInd vis
  · intro y _ _ _ _ h; exact (E.empty _ h).elim
  · intro j x ih y gx gy bx byy h
    rcases word y with rfl|⟨i,y,rfl⟩
    · by_cases ej : j=a
      · subst j
        rw [countZero,countCons]
        exact Or.inl (lt_s (zero_le _))
      · rw [countZero,countDiff _ _ _ _ ej,restZero,restDiff _ _ _ _ ej]
        exact Or.inr ⟨rfl,h⟩
    · by_cases ej : j=a
      · subst j
        by_cases ei : i=a
        · subst i
          obtain ⟨gxt,bxt⟩ := E.nonincreasing _ _ gx
          obtain ⟨gyt,byt⟩ := E.nonincreasing _ _ gy
          have xx : Bound r a x := by
            by_cases e : x=0
            · exact Or.inl e
            · exact Or.inr (bxt e)
          have yy : Bound r a y := by
            by_cases e : y=0
            · exact Or.inl e
            · exact Or.inr (byt e)
          have ht : E.before y x := by
            rcases E.cons _ _ _ _ h with b|⟨_,b⟩
            · exact (asymm _ _ b b).elim
            · exact b
          rw [countCons,countCons,restCons,restCons]
          rcases ih y gxt gyt xx yy ht with e|⟨e,ht'⟩
          · exact Or.inl (s_mono e)
          · exact Or.inr ⟨congrArg S e,ht'⟩
        · rw [countDiff _ _ _ _ ei,countCons]
          exact Or.inl (lt_s (zero_le _))
      · by_cases ei : i=a
        · subst i
          have hh : r j a := (show j=a ∨ r j a by simpa [Bound] using bx).resolve_left ej
          rcases E.cons _ _ _ _ h with e|⟨e,_⟩
          · exact (asymm _ _ hh e).elim
          · exact (ej e.symm).elim
        · rw [countDiff _ _ _ _ ei,countDiff _ _ _ _ ej,restDiff _ _ _ _ ei,restDiff _ _ _ _ ej]
          exact Or.inr ⟨rfl,h⟩

/-- The actual exponent-word closure. The only required semantic inputs
are well-foundedness of the exponent relation and the local formation/
comparison laws of the finite-word order. No well-foundedness of that
order, or of a supplied higher-order operation, is assumed. -/
theorem exponentNoBad {r : Q B → Q B → Prop} (E : WordSpec B r) (hr : BinaryVisible B r)
    (wf : NoBad B r) (trans : ∀ a b c, r a b → r b c → r a c)
    (asymm : ∀ a b, r a b → ¬ r b a) : NoBad B (Guard E (fun _=>True)) := by
  intro bad
  obtain ⟨x,_,_,hb⟩ := someBoundFailure E hr trans bad
  let BadAt (a : Q B) := Bad B (Guard E (Bound r a))
  have hseen : UnaryVisible B BadAt := by
    intro Y ctx x hv tx
    exact badVisible (R := fun a => Guard E (Bound r a)) (boundedSeen E hr) hv tx
  obtain ⟨a,ba,hmin⟩ := minimal wf hseen (show ∃ a,BadAt a from ⟨head x,hb⟩)
  have strictWF : NoBad B (Guard E (Strict r a)) := by
    intro bb
    obtain ⟨w,hw,nz,bb'⟩ := someBoundFailure E hr trans bb
    rcases hw with e|e
    · exact nz e
    · exact hmin (head w) bb' e
  have subWF : NoBad B (Guard E (Bound r a)) := by
    have hc : VisibleMap B (fun w=>count a w 0) := fun h t=>termCount (Term.fixed h a) t (Term.fixed h 0)
    have ht : VisibleMap B (fun w=>rest a w 0) := fun h t=>termRest (Term.fixed h a) t (Term.fixed h 0)
    apply NoBad.mono (dependentLexMapNoBad (u:=fun w=>count a w 0) (v:=fun w=>rest a w 0) hc ht (natNoBad B) (fun _=>strictWF))
    intro y x ⟨gy,gx,byy,bx,h⟩
    rcases compareStrip E hr asymm a x y gx gy bx byy h with e|⟨e,h'⟩
    · exact Or.inl e
    · obtain ⟨gy',by'⟩ := restGood E hr a y gy byy
      obtain ⟨gx',bx'⟩ := restGood E hr a x gx bx
      exact Or.inr ⟨e,gy',gx',by',bx',h'⟩
  exact subWF ba

#print axioms boundDown
#print axioms someBoundFailure
#print axioms restGood
#print axioms compareStrip
#print axioms exponentNoBad
end
end FiniteOrderAnalysis.HenkinExponentOrder
