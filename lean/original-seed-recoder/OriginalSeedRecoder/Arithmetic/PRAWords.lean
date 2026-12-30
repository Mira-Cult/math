import OriginalSeedRecoder.Arithmetic.PRATransfer
import OriginalSeedRecoder.Arithmetic.PRARows

/-! In the same arithmetic, independently of the ordering's treatment
of malformed codes, every generated word passes its literal recognizer.
The history has exactly n digits. Its i-th digit, when i < n, is fixed
by the proof and i alone, not by n. -/
namespace Aperture.PRA
open Bridge Code Graded Graded.PrimitiveDescent.Encoded Object
variable {M : Type} [Ops M] [Model M]

namespace History
open Rows
variable {h : PR 2} {x : M}

theorem dropWord (tr : Trace h x) {i n : M} (b : i ≤ₚ n) :
    drop i (word h x n) = suff h x n i := by
  refine Model.induction (fun k => k ≤ₚ n → drop k (word h x n) = suff h x n k)
    (by unfold drop;pra_matrix) ?_ ?_ i b
  · intro _;rw [dropZ,suffZ]
  · intro j ih a
    rw [dropS,ih (leTrans (leStep _) a),suffStep tr a,tailCons]

theorem wordSlot (tr : Trace h x) {i n : M} (b : i <ₚ n) :
    slot i (word h x n) = event h x i := by
  change head (drop i (word h x n)) = _
  rw [dropWord tr (leTrans (leStep _) b),suffStep tr b,headCons]

theorem wordWidth (tr : Trace h x) (n : M) : width (word h x n) = n := by
  have endAt : drop n (word h x n) = Z := by rw [dropWord tr (leR n),suffN]
  rcases Exec.leOrLt (width (word h x n)) n with e|e
  · rcases ltOrEq e with l|r
    · have bad := widthEnd (word h x n)
      rw [dropWord tr e,suffStep tr l] at bad
      exact False.elim (Equations.nz _ bad)
    exact r
  exact False.elim (bounds.mp e endAt)

end History


namespace Joint
variable (p : Joint)

/-- Variables 0,1,2 are the input, stage and digit index. All outputs
    are the printed numerical programs; no proof-side variables occur. -/
def wordShape :=
  let x := Tm.var 0
  let n := Tm.var 1
  let i := Tm.var 2
  let d := Tm.two (compose fixed p.build) n x
  let e := Tm.two (compose allGrades p.build) n x
  let headOf := Tm.one (hd (.proj 0))
  let history := Tm.one second d
  let inside := Fm.eq (.two (sub (.proj 0) (.proj 1)) i.succ n) .zero
  let digit := headOf (.two (iterate tails) i history)
  let emit := headOf (.two (compose reverseDigits p.build) i.succ x)
  Fm.imp p.accepted <| Fm.conj (yes (.one Wide.literalValid e)) <|
    Fm.conj (.eq (.one first e) (.one first x)) <|
    Fm.conj (.eq (.one second e) d.succ) <|
    Fm.conj (.eq (.one first d) (.one first (.one p.build x))) <|
    Fm.conj (.eq (.one Rows.widthCode history) n) (.imp inside (.eq digit emit))

def staticValid (g : Nat) :=
  let d := Tm.two (compose fixed p.build) (.var 1) (.var 0)
  Fm.imp p.accepted (.imp (.eq (.one first (.var 0)) (Specialize.literal g))
    (yes (.one (Wide.legalCode g) d.succ)))

theorem readHd (v : M) : at1 (hd (.proj 0)) v = head v := by
  rw [at1,headE,Equations.proj];rfl
theorem readLt (x y : M) : at2 (sub (.proj 0) (.proj 1)) (S x) y = Z ↔ x <ₚ y := by
  rw [at2,subE,Equations.proj,Equations.proj];rfl

theorem readWordShape (ν : Nat → M) :
    p.wordShape.holds ν ↔
      let x := ν 0
      let n := ν 1
      let i := ν 2
      let d := at2 (compose fixed p.build) n x
      let e := at2 (compose allGrades p.build) n x
      at1 p.check x = O →
        at1 Wide.literalValid e = O ∧ F e = F x ∧ G e = S d ∧
        F d = F (at1 p.build x) ∧ Rows.width (G d) = n ∧
        (i <ₚ n → Rows.slot i (G d) = History.event p.system.digits x i) := by
  simp only [wordShape,accepted,Fm.holdsConj,readYes,Fm.holds,Tm.valOne,Tm.valTwo,
    Tm.valSucc,Tm.valZero,Tm.val,readHd,readLt]
  rfl

theorem shapeAt (ν : Nat → M) (h : p.Local (ν 0)) : p.wordShape.holds ν := by
  simp only [readWordShape]
  intro ok
  have t := p.localSystem h
  have tr := p.system.digitsTrace (ν 0)
  have a := p.system.allAt' t ok (ν 1)
  have b := p.system.fixedAt' (ν 0) (ν 1)
  change at2 (compose allGrades p.build) (ν 1) (ν 0) = _ at a
  change at2 (compose fixed p.build) (ν 1) (ν 0) = _ at b
  rw [a,b,seat,fstPair,sndPair,fstPair,sndPair]
  exact ⟨p.system.accepted t ok _,rfl,rfl,rfl,History.wordWidth tr _,History.wordSlot tr⟩

theorem staticAt (ν : Nat → M) (h : p.Local (ν 0)) (g : Nat) :
    (p.staticValid g).holds ν := by
  simp only [staticValid,Fm.holds,accepted,readYes,Tm.valOne,Tm.valTwo,
    Tm.valSucc,Tm.val,Specialize.literalAt]
  intro ok hg
  change F (ν 0) = lit g at hg
  obtain ⟨legal,age,back,_⟩ := (p.readWordShape ν).mp (p.shapeAt ν h) ok
  rw [← Specialize.sameValid',← hg,← age,← back,Specialize.decode]
  exact legal

theorem wordDerivation : Derives p.rules [] p.wordShape :=
  complete (fun _ _ _ a ν _ => p.shapeAt ν (p.readRules.mp a _))

theorem staticDerivation (g : Nat) : Derives p.rules [] (p.staticValid g) :=
  complete (fun _ _ _ a ν _ => p.staticAt ν (p.readRules.mp a _) g)

end Joint

namespace Transfer
variable (p : Transfer)

theorem deriveShape (h : p.Adequate) : Derives plain [] p.joint.wordShape :=
  complete (fun M _ _ _ ν _ => p.joint.shapeAt ν (p.localTransfer (ν 0) (h M (ν 0))))

theorem deriveValid (h : p.Adequate) (g : Nat) : Derives plain [] (p.joint.staticValid g) :=
  complete (fun M _ _ _ ν _ => p.joint.staticAt ν (p.localTransfer (ν 0) (h M (ν 0))) g)

#print axioms deriveShape
#print axioms deriveValid
end Transfer
end Aperture.PRA
