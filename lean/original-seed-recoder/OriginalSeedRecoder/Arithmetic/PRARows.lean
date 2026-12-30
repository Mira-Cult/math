import OriginalSeedRecoder.Arithmetic.PRAActions

/-!
Packed rows in arbitrary PRA models. A zero entry is data, not a terminator:
test the spine before taking its head. Width is computed by a bounded
primitive recursion whose stopping witness is available also at nonstandard
indices. No induction on an externally decoded list is used.
-/
namespace Aperture.PRA.Rows
open Bridge Exec

variable {M : Type} [Ops M] [Model M] {x y i j n w : M}

def drop (i w : M) := run Code.tails i w
def slot (i w : M) := Exec.getAt w i

theorem dropZ (w : M) : drop Z w = w := runZ _ _

theorem dropS (i w : M) : drop (S i) w = tail (drop i w) := by
  rw [drop,runS]
  unfold at1 Code.tails
  rw [tailE,Equations.proj]; rfl

theorem dropPlus (i j w : M) : drop (i ⊕ₚ j) w = drop j (drop i w) := runPlus _ _ _ _

theorem dropCons (i x w : M) : drop (S i) (consN x w) = drop i w := by
  rw [← addZero i,← addSucc,dropPlus,dropS,dropZ,tailCons,addZero]

theorem dropNil (i : M) : drop i Z = Z := by
  apply runStable (u:=Code.tails)
  unfold at1 Code.tails
  rw [tailE,Equations.proj]; change tail Z = (Z:M)
  rw [tail,predZ,sndZ]

theorem slotNil (i : M) : slot i Z = Z := by
  change head (drop i Z) = Z
  rw [dropNil,head,predZ,fstZ]

theorem slotZ (x w : M) : slot Z (consN x w) = x := by
  change head (drop Z (consN x w)) = x
  rw [dropZ,headCons]

theorem slotS (i x w : M) : slot (S i) (consN x w) = slot i w := by
  change head (drop (S i) (consN x w)) = head (drop i w)
  rw [dropCons]

theorem stopped (hi : drop i w = Z) (h : i ≤ₚ j) : drop j w = Z := by
  have e := dropPlus i (j ⊖ₚ i) w
  rw [invSub _ _ h,hi,dropNil] at e
  exact e

theorem shortTail {w : M} (h : w ≠ Z) : S (tail w) ≤ₚ w := by
  have bound : ∀ x : M, G x ≤ₚ x := by
    refine Model.induction _ (by pra_matrix) ?_ ?_
    · rw [sndZ];exact leR _
    · intro x ih
      by_cases a : tri (S (G x)) = S x
      · rw [sndSHit _ a];exact leZ _
      · rw [sndSMiss _ a]; exact leSucc ih
  rw [← pos h,tail,predS]
  exact leSucc (bound _)

theorem selfNil (w : M) : drop w w = Z := by
  have h : ∀ i, drop i w ≠ Z → drop i w ⊕ₚ i ≤ₚ w := by
    refine Model.induction _ (by pra_matrix) ?_ ?_
    · intro _;rw [dropZ,addZ];exact leR _
    · intro i ih hn
      have e : drop i w ≠ Z := fun a => hn (stopped a (leStep _))
      rw [dropS,addS,← addSucc]
      exact leTrans (leAddRight (shortTail e) _) (ih e)
  apply Classical.byContradiction;intro hn
  have hh := h w hn
  unfold LEq at hh;rw [cancelRight] at hh
  exact hn hh

def countCode : PR 2 :=
  .recN .zero (Code.chooseZero (Code.two (Code.iterate Code.tails) (.proj 1) (.proj 2))
    (.proj 0) (Code.inc (.proj 0)))

def widthCode : PR 1 := Code.two countCode (.proj 0) (.proj 0)
def width (w : M) := at1 widthCode w
def inBounds (i w : M) := i <ₚ width w
def At (i w a : M) := inBounds i w ∧ slot i w = a

theorem widthE (w : M) : width w = at2 countCode w w := by
  unfold width at1 widthCode
  rw [twoE,Equations.proj]; rfl

theorem countZ (w : M) : at2 countCode Z w = Z := by
  unfold at2 countCode
  rw [Equations.recZ,Equations.zero]

theorem countS (i w : M) : at2 countCode (S i) w =
    cond (drop i w) (at2 countCode i w) (S (at2 countCode i w)) := by
  unfold at2 countCode
  rw [Equations.recS,chooseE,twoE,incE,Equations.proj,Equations.proj,Equations.proj];rfl

theorem countSpec (i w : M) :
    (drop i w ≠ Z → at2 countCode i w = i) ∧
    drop (at2 countCode i w) w = drop i w ∧
    (at2 countCode i w ≠ Z → drop (P (at2 countCode i w)) w ≠ Z) := by
  refine Model.induction (fun j =>
    (drop j w ≠ Z → at2 countCode j w = j) ∧
    drop (at2 countCode j w) w = drop j w ∧
    (at2 countCode j w ≠ Z → drop (P (at2 countCode j w)) w ≠ Z)) (by pra_matrix) ?_ ?_ i
  · rw [countZ]; exact ⟨fun _ => rfl,rfl,fun h => False.elim (h rfl)⟩
  · intro j h
    rw [countS]
    by_cases a : drop j w = Z
    · rw [a,condZ,stopped a (leStep _)]
      exact ⟨fun hn => False.elim (hn rfl), h.2.1.trans a,h.2.2⟩
    · rw [condNZ a,h.1 a,predS]
      exact ⟨fun _ => rfl,rfl,fun _ => a⟩

theorem widthEnd (w : M) : drop (width w) w = Z := by
  rw [widthE,(countSpec w w).2.1,selfNil]

theorem bounds : inBounds i w ↔ drop i w ≠ Z := by
  constructor
  · intro h e
    have ne : width w ≠ Z := by
      intro z; rw [inBounds,z] at h;exact noSuccZ _ h
    have b : drop (P (width w)) w ≠ Z := by
      rw [widthE] at ne ⊢; exact (countSpec w w).2.2 ne
    rw [inBounds,← pos ne] at h
    exact b (stopped e (lePred h))
  · intro h
    rcases leOrLt (width w) i with a|a
    · exact False.elim (h (stopped (widthEnd w) a))
    · exact a

theorem outside (e : width w ≤ₚ i) : slot i w = Z := by
  change head (drop i w) = Z
  rw [stopped (widthEnd w) e,head,predZ,fstZ]

theorem widthNil : width (Z:M) = Z := by rw [widthE,countZ]

theorem widthCons (x w : M) : width (consN x w) = S (width w) := by
  rcases leOrLt (width (consN x w)) (S (width w)) with h|h
  · rcases ltOrEq h with l|e
    · have k := widthEnd (consN x w)
      rcases casesZS (width (consN x w)) with t|⟨y,t⟩
      · rw [t,dropZ] at k; exact False.elim (Equations.nz _ k)
      · rw [t,dropCons] at k;rw [t] at l
        exact False.elim (bounds.mp (show inBounds y w from lePred l) k)
    · exact e
  · exact False.elim (bounds.mp (show inBounds (S (width w)) (consN x w) from h)
      (by rw [dropCons,widthEnd]))

theorem At.zero (x w : M) : At Z (consN x w) x := by
  exact ⟨bounds.mpr (by rw [dropZ]; exact Equations.nz _),slotZ _ _⟩

theorem At.succ {a : M} (h : At i w a) (x : M) : At (S i) (consN x w) a := by
  exact ⟨bounds.mpr (by rw [dropCons];exact bounds.mp h.1), (slotS _ _ _).trans h.2⟩

theorem At.pred {a : M} (h : At (S i) (consN x w) a) : At i w a := by
  have e := bounds.mp h.1
  rw [dropCons] at e
  exact ⟨bounds.mpr e,(slotS _ _ _).symm.trans h.2⟩

#print axioms widthCons
#print axioms bounds
end Aperture.PRA.Rows
