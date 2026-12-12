import ApertureOmegaTail

/-! A definable unary map transports any chain by graph comprehension;
the map need not be injective in the diagram. -/
namespace Aperture.Levels.Omega
open Bridge

def along (p : PR 2) (f : PR 1) : PR 2 :=
  Code.two p (Code.one f (.proj 0)) (Code.one f (.proj 1))

theorem alongEval (p : PR 2) (f : PR 1) (y x : Nat) :
    test (along p f) y x = test p (Code.unary f y) (Code.unary f x) := by
  unfold test along
  rw [Code.runTwo,Code.runOne,Code.runOne]; rfl

end Aperture.Levels.Omega

namespace Aperture.Names.Mixed.Numerics.Cut
open Z3Source Z3Source.Diagram Bridge Formula Levels.Omega

noncomputable section
variable {B : Base} {G : Nat} {p : PR 2} {f : PR 1}

def image (B : Base) (f : PR 1) (G : Nat) (i v : NumTm) :=
  ∃ x, B.table.truth (record G i x) ∧ one f (lit B x) = lit B v

theorem imageSeen (B : Base) (f : PR 1) (G : Nat) :
    Uniform B.table .nat (image B f G) := by
  intro Y a i v h u w
  refine Form.some (s := .nat) (F := fun x y =>
    B.table.truth (record G (i y) x) ∧ one f (lit B x) = lit B (v y)) B.low ?_
  exact Form.conj (recForm B G (h.next .nat) u.old (.fresh _ _))
    (same (Term.one f (Term.here B _)) (Term.atom w.old))

theorem changeColumn (B : Base) (c : Chain B.table (along p f) G) :
    ∃ H, Chain B.table p H := by
  obtain ⟨H,q,_⟩ := Uniform.graph (s := .nat) (M := B.table)
    (R := image B f G) (imageSeen B f G) B.enough B.enough
  have z : ∀ i v, B.table.truth (record H i v) ↔ image B f G i v := by
    intro i v
    rw [← q i v]
    refine ⟨fun t => ⟨tag i v,Equal.refl B.enough _,t⟩,?_⟩
    rintro ⟨t,e,w⟩
    exact Member.change (s := .nat) (x := t) (y := tag i v) B.enough e w
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,u⟩ := c.1.1 i
    exact ⟨raw (one f (lit B x)),(z _ _).mpr ⟨x,u,(lit_raw _).symm⟩⟩
  · rintro i y v ⟨l,r⟩
    obtain ⟨x,u,e⟩ := (z _ _).mp l
    obtain ⟨w,t,a⟩ := (z _ _).mp r
    exact lit_eq.mp (e.symm.trans ((congrArg (one f)
      (lit_eq.mpr (c.1.2 i x w ⟨u,t⟩))).trans a))
  · intro i x y u v
    obtain ⟨a,h,e⟩ := (z _ _).mp u
    obtain ⟨b,t,r⟩ := (z _ _).mp v
    have k := (relation_iff B _ _ _).mp (c.2 _ _ _ h t)
    apply (relation_iff B _ _ _).mpr
    rw [← e,← r]
    rw [two,along,evTwo,evOne,evOne,evProj,evProj] at k
    exact k

theorem pull {n} {M : Henkin n} (e : 2 ≤ n)
    (t : Terminates M p) (f : PR 1) : Terminates M (along p f) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  exact chain.mpr (changeColumn ⟨n,e,M⟩ c) t

end
end Aperture.Names.Mixed.Numerics.Cut
