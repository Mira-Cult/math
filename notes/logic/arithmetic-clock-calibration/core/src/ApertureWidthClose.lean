import ApertureWidthModel

/-! For the open-ended comparison the within-column call is a single
PR expression used after the grade has been fixed. At the next
ceiling the all-width theorem supplies exactly this call. -/
namespace Aperture.Names.Mixed.Numerics.WBank
open Z3Source Z3Source.Diagram Bridge Formula Levels.Widths
open Cut (recForm allAt moveTime)
variable {B : Base} {m G : Nat} {p : PR 2}

theorem tailOnly (B : Base) (c : Chain B.table (fork p) G)
    (b : NumTm) (a : Q B) (f : ∀ i, allAt B G b a i) :
    ∃ H, Chain B.table p H := by
  let R (i x : NumTm) := B.table.truth (record G (.add b i) x)
  have u : Uniform B.table .nat R := by
    intro Y s i x h v w
    exact recForm B G h ((h .nat b).add v) w
  obtain ⟨H,h,_⟩ := Uniform.graph (s := .nat) (M := B.table) (R := R) u B.enough B.enough
  have r : ∀ i x, B.table.truth (record H i x) ↔ R i x := by
    intro i x
    rw [← h i x]
    refine ⟨fun t => ⟨tag i x,Equal.refl B.enough _,t⟩,?_⟩
    rintro ⟨t,e,w⟩
    exact Member.change (s := .nat) (x := t) (y := tag i x) B.enough e w
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,t⟩ := c.1.1 (.add b i)
    exact ⟨x,(r _ _).mpr t⟩
  · rintro i x y ⟨s,t⟩
    exact c.1.2 (.add b i) x y ⟨(r _ _).mp s,(r _ _).mp t⟩
  · intro i x y s t
    have v := (r _ _).mp s
    have w := (r _ _).mp t
    have l : ¬first (lit B y) < first (lit B x) := by
      rw [f i.succ y w,f i x v]
      exact not_lt (le_refl _)
    apply (relation_iff B _ _ _).mpr
    exact (peel ((relation_iff B _ _ _).mp (c.2 _ _ _ v
      (moveTime (B := B) (addNext _ B.enough b i) w))) l).2

theorem close {M : Henkin (m+3)} (t : Terminates M p) : Terminates M (fork p) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  obtain ⟨a,b,x,w,e,l⟩ := minimum c
  exact chain.mpr (tailOnly (Colours.model M) c b a
    (fixed (Colours.model M) c b x w a e l)) t

end Aperture.Names.Mixed.Numerics.WBank
