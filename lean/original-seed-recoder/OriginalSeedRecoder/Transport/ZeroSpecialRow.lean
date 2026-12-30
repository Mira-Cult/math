import OriginalSeedRecoder.Transport.ZeroSpecial
import OriginalSeedRecoder.Transport.ZeroIntro

/-! The local case analysis for the PR substitution algorithm. Every
branch uses only its immediate child checks and syntactic side conditions. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open Exec (eqv eqvLit)
variable {M : Type} [Ops M] [Model M]

def atCut (K : Channels) (e c T i v : M) :=
  Change (namesOf e) T i v → judged K e c = O →
    Typed K (dOf e) T (slots (typesOf e) i v) (ticketOf e)
      (machine.plug (outOf e) i v) (special c i v)

theorem atScope {K : Channels} {d D g p t c T i v : M} :
    atCut K (scope d D g p t) c T i v ↔
    (Change D T i v → Typed K d D g p t c →
    Typed K d T (slots g i v) p (machine.plug t i v) (special c i v)) := by
  simp only [atCut,dOf,namesOf,typesOf,ticketOf,outOf,scope,fstPair,sndPair,Typed,typedN]

def childNames (k T : M) := eqv k (lit 1) (consN O T) (eqv k (lit 2) (consN Z T) T)

theorem specializeBranch {K : Channels} (u : Preserves K M)
    (d D g p t k a b j q r l z T i v : M)
    (hl : atCut K (leftField d D g p k a b q) l (childNames k T) (childIndex k i) v)
    (hr : atCut K (rightField d D g a j r) z T i v) :
    atCut K (scope d D g p t) (tree (mark k a b j q r) l z) T i v := by
  apply atScope.mpr
  intro c e
  rw [specialRow]
  have w := (slotsLength g i v).symm
  have tags : k = lit 0 ∨ k = lit 1 ∨ k = lit 2 ∨ k = lit 3 ∨
      k = lit 4 ∨ k = lit 5 ∨ k = lit 6 ∨ k = lit 7 := by
    have m := (typeAt ..).mp e
    rcases m with m|m|m|m|m|m|m|m
    · exact .inl m.1
    · exact .inr (.inl m.1)
    · exact .inr (.inr (.inl m.1))
    · exact .inr (.inr (.inr (.inl m.1)))
    · exact .inr (.inr (.inr (.inr (.inl m.1))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl m.1)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl m.1))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr m.1))))))
  rcases tags with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨sel,h⟩ := row0.mp e
    simp (config := {decide := true}) only [markImage,eqvLit,ite_true,ite_false]
    exact row0.mpr ⟨sel.changeWidth w,inSlots h _ _⟩
  · obtain ⟨f,sel,rfl,_,ma,mb,ha,hb⟩ := row1.mp e
    simp (config := {decide := true}) only [leftField,childNames,childIndex,eqvLit,ite_true,ite_false] at hl
    have h := atScope.mp hl (c.up O) f
    rw [slotsCons,slotsWeak] at h
    simp (config := {decide := true}) only [markImage,childIndex,eqvLit,ite_true,ite_false,plugArrow]
    exact row1.mpr ⟨h,sel.changeWidth w,rfl,neatSlots ..,mobilePlug ma _ _,mobilePlug mb _ _,
      by rw [heightPlug ma];exact ha,by rw [heightPlug mb];exact hb⟩
  · obtain ⟨f,sel,rfl,_,m,ma,ha⟩ := row2.mp e
    simp (config := {decide := true}) only [leftField,childNames,childIndex,eqvLit,ite_true,ite_false] at hl
    have h := atScope.mp hl (c.up Z) f
    rw [slotsLift m.weakOf,slotsWeak] at h
    simp (config := {decide := true}) only [markImage,childIndex,eqvLit,ite_true,ite_false,plugUni]
    exact row2.mpr ⟨h,sel.changeWidth w,rfl,neatSlots ..,m.slotsOf i v,mobilePlug ma _ _,
      by rw [heightPlug ma];exact ha⟩
  · obtain ⟨f,x,sel,rfl,n⟩ := row3.mp e
    simp (config := {decide := true}) only [leftField,childNames,childIndex,eqvLit,ite_true,ite_false] at hl
    have h := atScope.mp hl c f
    have y := atScope.mp hr c x
    rw [plugArrow] at h
    rw [plugOpened] at y
    simp (config := {decide := true}) only [markImage,childIndex,eqvLit,ite_false,plugOpened]
    exact row3.mpr ⟨h,y,sel.changeWidth w,rfl,n.plug c⟩
  · obtain ⟨f,sel,_,card⟩ := row4.mp e
    simp (config := {decide := true}) only [leftField,childNames,childIndex,eqvLit,ite_false] at hl
    have h := atScope.mp hl c f
    have y := u.wire card i v
    rw [plugUni] at h
    rw [plugOpened] at y
    simp (config := {decide := true}) only [markImage,childIndex,eqvLit,ite_false]
    exact row4.mpr ⟨h,sel.changeWidth w,machine.normalPlug ..,y⟩
  · obtain ⟨f,sel,_,move⟩ := row5.mp e
    simp (config := {decide := true}) only [leftField,childNames,childIndex,eqvLit,ite_false] at hl
    have h := atScope.mp hl c f
    have y := u.move move i v
    rw [plugUni] at h
    rw [plugOpened] at y
    simp (config := {decide := true}) only [markImage,childIndex,eqvLit,ite_false]
    exact row5.mpr ⟨h,sel.changeWidth w,machine.normalPlug ..,y⟩
  · obtain ⟨f,ch⟩ := row6.mp e
    simp (config := {decide := true}) only [leftField,childNames,childIndex,eqvLit,ite_true,ite_false] at hl
    simp (config := {decide := true}) only [markImage,childIndex,eqvLit,ite_true,ite_false]
    exact row6.mpr ⟨atScope.mp hl c f,ch.plug c⟩
  · have h := inSlots (row7.mp e) i v
    rw [plugBot] at h
    simp (config := {decide := true}) only [markImage,eqvLit,ite_true,ite_false]
    exact row7.mpr h

#print axioms specializeBranch
end Aperture.PRA.Finite.Expr
