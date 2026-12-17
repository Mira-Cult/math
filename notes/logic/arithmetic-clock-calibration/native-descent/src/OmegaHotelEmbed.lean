import OmegaHotelConclusion
import NativeComplete

/-! In the reindexed orders, every pair of generated positions reflects
    the reverse numerical order of the corresponding stages, in PRA. -/
namespace Aperture.PRA.Hotel
open Aperture.Bridge Aperture.Code Aperture.Graded
open Aperture.Graded.PrimitiveDescent.Admitted
open Object
variable {M : Type} [Ops M] [Model M]

open Aperture.Graded.PrimitiveDescent DescentReview
open Aperture.PRA.Finite.Checker.Adapter
open Finite.Expr.Native
open Joint (yes readYes)

def reflectFixed (g : Nat) (q : PR 1) (f : PR 2) :=
  let t (n : Nat) := Tm.two (recode (constant g) f) (.var n) (.var 0)
  Fm.imp (yes (.one q (.var 0))) (rev (.two (fixedCmp g) (t 1) (t 2)))

def reflectUnion (q k : PR 1) (f w : PR 2) :=
  let t (l : PR 2) (n : Nat) := Tm.two l (.var n) (.var 0)
  Fm.imp (yes (.one q (.var 0))) <| Fm.conj
    (rev (.three comparePR (.one k (.var 0)) (t (recode k f) 1) (t (recode k f) 2)))
    (rev (.two limitCmp (t (relaunch w) 1) (t (relaunch w) 2)))

theorem reflectFixedBy {g : Nat} {q : PR 1} {f : PR 2}
    (h : Finite.Expr.Native.Descent (bareMatrix g q f) (barePath g q f) (bareEmbed g q f)) :
    Derives Object.plain [] (reflectFixed g q f) := by
  apply complete
  intro T o m a ν u
  have z := sound h.order a ν u
  simp only [reflectFixed,bareEmbed,Fm.holds,readYes,readRev,Tm.valTwo,Tm.valOne,Tm.val,fixedE] at z ⊢
  intro e
  rw [fixedRecover h.valid _ _ e,fixedRecover h.valid _ _ e]
  exact z e

theorem reflectUnionBy {q k : PR 1} {f w : PR 2}
    (h : Finite.Expr.Native.Descent (bothMatrix q k f w) (bothPath q k f w) (bothEmbed q k f w)) :
    Derives Object.plain [] (reflectUnion q k f w) := by
  apply complete
  intro T o m a ν u
  have z := sound h.order a ν u
  simp only [reflectUnion,bothEmbed,Fm.holdsConj,Fm.holds,readYes,readRev,Tm.valTwo,Tm.valThree,
    Tm.valOne,Tm.val,compareE,limitE] at z ⊢
  intro e
  have x := unionRecover h.valid (ν 0) (ν 1) e
  have y := unionRecover h.valid (ν 0) (ν 2) e
  rw [x.1,x.2,y.1,y.2]
  exact z e

open DescentReview.Native (falseSeq minLocal minWide)

theorem embeddings :
    Derives Object.plain [] (reflectFixed 0 Q.fixed z2Chain) ∧
    Derives Object.plain [] (reflectFixed 0 (Q.fixedFor falseSeq) DescentReview.Raw.z2Chain01) ∧
    (∀ g, Derives Object.plain [] (reflectFixed g (Q.accepts (constant g) Walk.arg ⟨[],[]⟩)
      (Encoded.compose localChain (entryAt (constant g))))) ∧
    (∀ g, Derives Object.plain [] (reflectFixed g (Q.accepts (constant g) Walk.arg falseSeq)
      (Encoded.compose DescentReview.Raw.local01 (entryAt (constant g))))) ∧
    Derives Object.plain [] (reflectUnion Q.omega Scan.grade minLocal minWide) ∧
    Derives Object.plain [] (reflectUnion (Q.omegaFor falseSeq) Scan.grade
      DescentReview.Raw.least01 DescentReview.Raw.union01) :=
  ⟨reflectFixedBy Finite.Expr.Native.z2,reflectFixedBy z2_01,
    fun g => reflectFixedBy (atGrade g),fun g => reflectFixedBy (atGrade01 g),
    reflectUnionBy Finite.Expr.Native.omega,reflectUnionBy omega_01⟩

#print axioms embeddings
end Aperture.PRA.Hotel

