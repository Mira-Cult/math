import OrdinalAnalysisAdaptersAggregate436.AddressComparePR
import PRALogic.ModelAutomation.PackedCourse
import NativeMacroPRCore
import FiniteOrderAnalysis.HenkinDefinableOrders
import MarkerHenkinBranch
import NativeValueRootStock

set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.OrderSemantic
open Aperture.Bridge Aperture.Code Aperture.PRA
open FiniteTrace.PRCourse NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
local notation "z" => (Z : M)
local notation "o" => (O : M)

/-- Actual model comparator and the two numerical constituent fields. -/
def before (a b : M) := at2 addressComparePR a b
def tag (a : M) := F (P a)
def payload (a : M) := G (P a)
def child0 (a : M) := F (payload a)
def child1 (a : M) := G (payload a)

theorem beforeCourse (a b : M) :
    before a b = courseM addrCompareStep (pairN a b) := by
  unfold before addressComparePR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

theorem pairMonoStrict {a b c d : M} (ha : a <ₚ c) (hb : b <ₚ d) :
    pairN a b <ₚ pairN c d := by
  unfold pairN LTh at *
  have hsum : a ⊕ₚ b ≤ₚ c ⊕ₚ d :=
    leTrans (leAddRight (leTrans (leStep _) ha) _) (leAddLeft _ (leTrans (leStep _) hb))
  have ht := triMono hsum
  rw [←addS]
  exact leTrans (leAddLeft _ hb) (leAddRight ht _)

theorem childBounds {a : M} (h : a≠Z) :
    payload a <ₚ a ∧ child0 a <ₚ a ∧ child1 a <ₚ a := by
  have h' : S (P a)=a := pos h
  have e := sndSmall (F (P a)) (G (P a))
  rw [show pairN (F (P a)) (G (P a))=P a from Packed.decodePair _] at e
  have pp : S (payload a) ≤ₚ a := by
    calc
      S (payload a) ≤ₚ S (P a) := leSucc e
      _ = a := h'
  have p0 : child0 a ≤ₚ payload a := by
    unfold child0
    have h : F (payload a) ≤ₚ pairN (F (payload a)) (G (payload a)) := Packed.fstSmall _ _
    rw [show pairN (F (payload a)) (G (payload a))=payload a from Packed.decodePair _] at h
    exact h
  have p1 : child1 a ≤ₚ payload a := by
    unfold child1
    have h := sndSmall (F (payload a)) (G (payload a))
    rw [show pairN (F (payload a)) (G (payload a))=payload a from Packed.decodePair _] at h
    exact h
  exact ⟨pp,leTrans (leSucc p0) pp,leTrans (leSucc p1) pp⟩

theorem chooseModel {k : Nat} (a b c : PR k) (v : Fin k → M) :
    eval (chooseZero a b c) v = if eval a v = Z then eval b v else eval c v := by
  classical
  rw [chooseE]
  by_cases h : eval a v=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

theorem constantModel {k : Nat} (n : Nat) (v : Fin k → M) :
    eval (constant n) v = lit n := by
  induction n with
  | zero=>exact Equations.zero _
  | succ n ih=>rw [constant,incE,ih];rfl

theorem ltModel {k : Nat} (a b c d : PR k) (v : Fin k → M) :
    eval (ltIf a b c d) v =
      if eval b v ≤ₚ eval a v then eval d v else eval c v := by
  classical
  rw [ltIf,chooseModel,subE]
  rfl

noncomputable def localResult (r : M → M → M) (a b : M) : M :=
  if a=Z then Z else if b=Z then Z else
  let ta := tag a; let tb := tag b
  let ca := payload a; let cb := payload b
  let lex := if r (child0 a) (child0 b)=Z then
      if child0 a=child0 b then r (child1 a) (child1 b) else Z else O
  if ta=lit 0 then
    if tb=lit 0 then r ca cb else if tb=lit 1 then O else Z
  else if ta=lit 1 then if tb=lit 1 then r ca cb else Z
  else if ta=lit 2 then if tb=lit 2 then lex else Z
  else if ta=lit 3 then if tb=lit 4 then O else Z
  else if ta=lit 4 then if tb=lit 4 then lex else Z
  else if ta=lit 5 then
    if tb=lit 5 then
      if child0 b ≤ₚ child0 a then
        if child0 a=child0 b then r (child1 a) (child1 b) else Z else O
    else Z
  else Z

noncomputable section
def lookup (t s a b : M) : M := Aperture.PRA.Rows.slot (P t ⊖ₚ pairN a b) s

theorem prevModel (a b : PR 2) (t s : M) :
    at2 (addrPrev a b) t s=lookup t s (at2 a t s) (at2 b t s) := by
  unfold addrPrev lookup lookupPrev at2
  rw [headE,twoE,subE,oneE,predE,Equations.proj,Equations.proj,iterE,pairE]
  rfl

theorem evalPrev (a b : PR 2) (t s : M) :
    eval (addrPrev a b) (push t (push s Fin.elim0)) =
      lookup t s (eval a (push t (push s Fin.elim0))) (eval b (push t (push s Fin.elim0))) :=
  prevModel a b t s

theorem localStep (t s : M) :
    at2 addrCompareStep t s=localResult (lookup t s) (F t) (G t) := by
  unfold addrCompareStep localResult addrLexStep addrChild₀ addrChild₁ addrTag addrPayload
  simp only [at2,chooseModel,eqIfModel,ltModel,evalPrev,oneE,predE,fE,gE,constantModel,
    Equations.proj,Equations.zero,Aperture.PRA.push,Fin.cases_zero,tag,payload,child0,child1]
  rfl

/-- A lookup at any strictly earlier pair in the actual model table
agrees with the actual recursive comparator at that pair. -/
theorem lookupEarlier (t a b : M) (h : pairN a b <ₚ t) :
    lookup t (tableM addrCompareStep t) a b=before a b := by
  unfold lookup
  rw [beforeCourse]
  have hn : t≠Z := fun e=>noSuccZ _ (e ▸ h)
  have e : P t ⊖ₚ pairN a b = t ⊖ₚ S (pairN a b) := by
    rw [←pos hn,subSS,predS]
  rw [e]
  change Packed.Rows.slot (t ⊖ₚ S (pairN a b)) (tableM addrCompareStep t)=_
  rw [tableSlotM addrCompareStep t _ (Packed.Rows.reflectLt h),Packed.Rows.reflectTwice h]

theorem beforeLocal (a b : M) :
    before a b=localResult before a b := by
  rw [beforeCourse,courseEqM,localStep,fstPair,sndPair]
  unfold localResult
  by_cases ha : a=Z
  · simp [ha]
  by_cases hb : b=Z
  · simp [hb]
  have ba := childBounds ha
  have bb := childBounds hb
  have h0 := lookupEarlier (pairN a b) (payload a) (payload b) (pairMonoStrict ba.1 bb.1)
  have h1 := lookupEarlier (pairN a b) (child0 a) (child0 b) (pairMonoStrict ba.2.1 bb.2.1)
  have h2 := lookupEarlier (pairN a b) (child1 a) (child1 b) (pairMonoStrict ba.2.2 bb.2.2)
  simp only [h0,h1,h2]

#print axioms beforeLocal
end
end NativeLongAsk.OrderSemantic.ModelAddress

set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.OrderSemantic
open Aperture.Bridge Aperture.Code Aperture.PRA
variable {M : Type} [Ops M] [Model M]
attribute [local irreducible] before
def Less (a b : M) : Prop := before a b ≠ Z
def Lex (a b : M) : Prop := Less (child0 a) (child0 b) ∨
  (child0 a=child0 b ∧ Less (child1 a) (child1 b))

inductive Cases (a b : M) : Prop where
  | left : tag a=lit 0 → tag b=lit 0 → Less (payload a) (payload b) → Cases a b
  | cross : tag a=lit 0 → tag b=lit 1 → Cases a b
  | right : tag a=lit 1 → tag b=lit 1 → Less (payload a) (payload b) → Cases a b
  | product : tag a=lit 2 → tag b=lit 2 → Lex a b → Cases a b
  | expCross : tag a=lit 3 → tag b=lit 4 → Cases a b
  | exp : tag a=lit 4 → tag b=lit 4 → Lex a b → Cases a b
  | indexed : tag a=lit 5 → tag b=lit 5 →
      (¬ child0 b ≤ₚ child0 a ∨ (child0 a=child0 b ∧ Less (child1 a) (child1 b))) → Cases a b

theorem lessNonzero {a b : M} (h : Less a b) : a≠Z ∧ b≠Z := by
  unfold Less at h
  rw [beforeLocal] at h
  unfold localResult at h
  by_cases ea:a=Z <;> by_cases eb:b=Z <;> simp_all

theorem lessCases {a b : M} (h : Less a b) : Cases a b := by
  obtain ⟨ha,hb⟩ := lessNonzero h
  unfold Less at h
  rw [beforeLocal] at h
  unfold localResult at h
  simp only [ha,hb,ite_false] at h
  split at h
  next ta =>
    split at h
    next tb => exact .left ta tb h
    next nb =>
      split at h
      next tb => exact .cross ta tb
      next _ => exact False.elim (h rfl)
  next ta =>
    split at h
    next ta' =>
      split at h
      next tb => exact .right ta' tb h
      next _ => exact False.elim (h rfl)
    next ta' =>
      split at h
      next ta'' =>
        split at h
        next tb =>
          apply Cases.product ta'' tb
          unfold Lex Less
          split at h
          next e => right; split at h <;> simp_all
          next e => exact Or.inl e
        next _ => exact False.elim (h rfl)
      next ta'' =>
        split at h
        next ta''' =>
          split at h
          next tb => exact .expCross ta''' tb
          next _ => exact False.elim (h rfl)
        next ta''' =>
          split at h
          next ta4 =>
            split at h
            next tb =>
              apply Cases.exp ta4 tb
              unfold Lex Less
              split at h
              next e => right; split at h <;> simp_all
              next e => exact Or.inl e
            next _ => exact False.elim (h rfl)
          next ta4 =>
            split at h
            next ta5 =>
              split at h
              next tb =>
                apply Cases.indexed ta5 tb
                split at h
                next e => right; split at h <;> simp_all [Less]
                next e => exact Or.inl e
              next _ => exact False.elim (h rfl)
            next _ => exact False.elim (h rfl)

theorem litInj {a b : Nat} (h : (lit a:M)=lit b) : a=b := by
  induction a generalizing b with
  | zero => cases b with | zero=>rfl | succ b=>exact False.elim (Equations.nz _ h.symm)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Equations.nz _ h)
    | succ b => exact congrArg Nat.succ (ih (Equations.inj _ _ h))

@[simp] theorem litEq (a b : Nat) : ((lit a:M)=lit b) ↔ a=b :=
  ⟨litInj,fun e=>congrArg lit e⟩
theorem casesLess {a b : M} (ha : a≠Z) (hb : b≠Z) (h : Cases a b) : Less a b := by
  unfold Less
  rw [beforeLocal]
  unfold localResult
  have nz : (O:M)≠Z := Equations.nz _
  cases h <;> simp_all [Lex,Less,litEq]
  all_goals try (split <;> simp_all)
  all_goals try (rcases ‹_ ∨ _› with h|⟨h,k⟩ <;> simp_all)

#print axioms lessCases
#print axioms casesLess
end NativeLongAsk.OrderSemantic.ModelAddress

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.OrderSemantic
open Aperture.PRA
noncomputable section
variable {M : Type} [Ops M] [Model M]
attribute [local irreducible] before tag payload child0 child1 Less

theorem lexTrans {a b c : M}
    (h : Lex a b) (k : Lex b c)
    (r0 : Less (child0 a) (child0 b) → Less (child0 b) (child0 c) → Less (child0 a) (child0 c))
    (r1 : Less (child1 a) (child1 b) → Less (child1 b) (child1 c) → Less (child1 a) (child1 c)) :
    Lex a c := by
  rcases h with h|⟨h,h'⟩ <;> rcases k with k|⟨k,k'⟩
  · exact Or.inl (r0 h k)
  · exact Or.inl (k ▸ h)
  · exact Or.inl (h.symm ▸ k)
  · exact Or.inr ⟨h.trans k,r1 h' k'⟩

def IndexedLex (a b : M) :=
  ¬ child0 b ≤ₚ child0 a ∨ (child0 a=child0 b ∧ Less (child1 a) (child1 b))

theorem indexedTrans {a b c : M} (h : IndexedLex a b) (k : IndexedLex b c)
    (ltT : ∀ x y z : M, ¬ y≤ₚ x → ¬ z≤ₚ y → ¬ z≤ₚ x)
    (r1 : Less (child1 a) (child1 b) → Less (child1 b) (child1 c) → Less (child1 a) (child1 c)) :
    IndexedLex a c := by
  rcases h with h|⟨h,h'⟩ <;> rcases k with k|⟨k,k'⟩
  · exact Or.inl (ltT _ _ _ h k)
  · exact Or.inl (k ▸ h)
  · exact Or.inl (h.symm ▸ k)
  · exact Or.inr ⟨h.trans k,r1 h' k'⟩

theorem localTrans {a b c : M} (h : Less a b) (k : Less b c)
    (ltT : ∀ x y z : M, ¬ y≤ₚ x → ¬ z≤ₚ y → ¬ z≤ₚ x)
    (rp : Less (payload a) (payload b) → Less (payload b) (payload c) → Less (payload a) (payload c))
    (r0 : Less (child0 a) (child0 b) → Less (child0 b) (child0 c) → Less (child0 a) (child0 c))
    (r1 : Less (child1 a) (child1 b) → Less (child1 b) (child1 c) → Less (child1 a) (child1 c)) :
    Less a c := by
  apply casesLess (lessNonzero h).1 (lessNonzero k).2
  have h' := lessCases h
  have k' := lessCases k
  cases h' <;> cases k' <;> simp_all only [litEq]
  all_goals first
    | contradiction
    | exact .left (by assumption) (by assumption) (rp (by first | assumption | trivial) (by first | assumption | trivial))
    | exact .right (by assumption) (by assumption) (rp (by first | assumption | trivial) (by first | assumption | trivial))
    | exact .cross (by assumption) (by assumption)
    | exact .expCross (by assumption) (by assumption)
    | exact .product (by assumption) (by assumption) (lexTrans (by assumption) (by assumption) r0 r1)
    | exact .exp (by assumption) (by assumption) (lexTrans (by assumption) (by assumption) r0 r1)
    | exact .indexed (by assumption) (by assumption) (indexedTrans (by assumption) (by assumption) ltT r1)

theorem localIrrefl {a : M} (h : Less a a)
    (rp : ¬ Less (payload a) (payload a)) (r0 : ¬ Less (child0 a) (child0 a))
    (r1 : ¬ Less (child1 a) (child1 a)) : False := by
  have c := lessCases h
  cases c <;> simp_all [Lex,litEq]
  all_goals first
    | exact rp (by assumption)
    | exact r0 (by assumption)
    | exact r1 (by assumption)
    | exact (show ¬ child0 a ≤ₚ child0 a from by assumption) (Aperture.PRA.leR _)
    | rcases ‹_ ∨ _› with h|⟨_,h⟩
      · first | exact r0 h | exact h (Aperture.PRA.leR _)
      · exact r1 h

#print axioms localTrans
#print axioms localIrrefl
end
end NativeLongAsk.OrderSemantic.ModelAddress

set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.OrderSemantic
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinNumericRecursion
open NativeLongAsk.FinitePlan.Numeric
noncomputable section
variable {B : Base}

theorem lessSeen : BinaryVisible B (Less (M:=Q B)) := by
  intro Y a f g hr tf tg
  exact (same (termPRA2 addressComparePR tf tg) (Term.fixed hr Aperture.PRA.Z)).neg

attribute [local irreducible] before Less

theorem lessIrrefl (a : Q B) : ¬ Less a a := by
  apply strongQ (P:=fun x=>¬ Less x x) (unaryPredicate (fun hr tx=>(lessSeen hr tx tx).neg)) _ a
  intro t ih h
  have b := childBounds (lessNonzero h).1
  exact localIrrefl h (ih _ ((praLtBridge _ _).mp b.1))
    (ih _ ((praLtBridge _ _).mp b.2.1)) (ih _ ((praLtBridge _ _).mp b.2.2))

def TransBound (n : Q B) := ∀ a b c : Q B, a≤n → b≤n → c≤n →
  Less a b → Less b c → Less a c

theorem transBoundVisible : Predicate B TransBound := by
  apply allQ
  apply allQ
  apply allQ
  have h := ((((root.next .nat).next .nat).next .nat).next .nat)
  let n := ((Term.here B base).old (s:=.nat)).old (s:=.nat) |>.old (s:=.nat)
  let a := ((Term.here B (ext .nat base)).old (s:=.nat)).old (s:=.nat)
  let b := (Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
  let c := Term.here B (ext .nat (ext .nat (ext .nat base)))
  exact Form.arr (seenLe a n) (Form.arr (seenLe b n) (Form.arr (seenLe c n)
    (Form.arr (lessSeen h a b) (Form.arr (lessSeen h b c) (lessSeen h a c)))))

theorem maxTriple (a b c : Q B) : ∃ d, a≤d ∧ b≤d ∧ c≤d ∧ (d=a ∨ d=b ∨ d=c) := by
  by_cases ab:a≤b
  · by_cases bc:b≤c
    · exact ⟨c,le_trans ab bc,bc,le_refl _,Or.inr (Or.inr rfl)⟩
    · exact ⟨b,ab,le_refl _,lt_le (not_le.mp bc),Or.inr (Or.inl rfl)⟩
  · by_cases ac:a≤c
    · exact ⟨c,ac,le_trans (lt_le (not_le.mp ab)) ac,le_refl _,Or.inr (Or.inr rfl)⟩
    · exact ⟨a,le_refl _,lt_le (not_le.mp ab),lt_le (not_le.mp ac),Or.inl rfl⟩

theorem transBound (n : Q B) : TransBound n := by
  apply strongQ transBoundVisible _ n
  intro m ih a b c ha hb hc x y
  have na := childBounds (lessNonzero x).1
  have nb := childBounds (lessNonzero x).2
  have nc := childBounds (lessNonzero y).2
  have smaller (u v w : Q B) (hu : u<a) (hv : v<b) (hw : w<c) :
      Less u v → Less v w → Less u w := by
    obtain ⟨d,d1,d2,d3,hd⟩ := maxTriple u v w
    have lt : d<m := by
      rcases hd with rfl|rfl|rfl
      · exact lt_le_trans hu ha
      · exact lt_le_trans hv hb
      · exact lt_le_trans hw hc
    exact ih d lt u v w d1 d2 d3
  have ltT (x y z : Q B) (h : ¬ Aperture.PRA.LEq y x) (k : ¬ Aperture.PRA.LEq z y) : ¬ Aperture.PRA.LEq z x := by
    simp only [praLeBridge,not_le] at h k ⊢; exact lt_trans h k
  exact localTrans x y ltT
    (smaller _ _ _ ((praLtBridge _ _).mp na.1) ((praLtBridge _ _).mp nb.1) ((praLtBridge _ _).mp nc.1))
    (smaller _ _ _ ((praLtBridge _ _).mp na.2.1) ((praLtBridge _ _).mp nb.2.1) ((praLtBridge _ _).mp nc.2.1))
    (smaller _ _ _ ((praLtBridge _ _).mp na.2.2) ((praLtBridge _ _).mp nb.2.2) ((praLtBridge _ _).mp nc.2.2))

theorem lessTrans {a b c : Q B} (h : Less a b) (k : Less b c) : Less a c := by
  obtain ⟨d,d1,d2,d3,_⟩ := maxTriple a b c
  exact transBound d a b c d1 d2 d3 h k

theorem lessAsymm {a b : Q B} (h : Less a b) (k : Less b a) : False :=
  lessIrrefl a (lessTrans h k)

#print axioms lessIrrefl
#print axioms lessTrans
#print axioms lessAsymm
end
end NativeLongAsk.OrderSemantic.ModelAddress
