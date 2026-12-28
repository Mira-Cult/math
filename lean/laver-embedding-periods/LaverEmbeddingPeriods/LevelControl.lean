import LaverEmbeddingPeriods.LevelDiagram

/-! The top row must itself satisfy the level recurrence. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.LevelDiagram
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D a x H Y cap : V} {L o : Index → V}

def BelowOnly (m : Rel V) (d : V → V → V) (D a x : V) :=
  Transitive m a ∧ ∃ H, m H D ∧ Pane m d D H a x ∧
    ∀ c, m c D → m c a → ∀ z, m z D →
      (field m d H c z ↔ ∃ e, m e c ∧ ∀ w, m w z → field m d H e w)

/-- At ordinal zero the open-interval mutant names *any* nonempty
resident x. The genuine closed-interval formula cannot. -/
theorem top_row_needed (W : Layers m d D L) (ad : m a D) (xd : m x D)
    (empty : ∀ y, ¬m y a) (member : m Y x) :
    BelowOnly m d D a x ∧ ¬ Label m D namesF a x := by
  constructor
  · obtain ⟨i,ai,xi⟩ := W.joint a x ad xd
    obtain ⟨P,pD,p⟩ := W.bound i
    obtain ⟨H,hd,ok⟩ := W.subsets P pD (fun w => ∃ z, m z x ∧ w=pair d a z)
    refine ⟨fun y ya => False.elim (empty y ya),H,hd,?_,
      fun c _ ca => False.elim (empty c ca)⟩
    intro z _
    unfold field
    rw [ok]
    constructor
    · rintro ⟨_,b,bx,e⟩
      exact (pair_inj W.dbl e).2 ▸ bx
    · intro zx
      exact ⟨p _ _ ai (W.transL _ _ xi _ zx),z,zx,rfl⟩
  · intro label
    obtain ⟨_,_,_,p,r⟩ := (names_code W.ext W.dbl W.trans ad).mp label
    have yd := W.trans _ xd _ member
    obtain ⟨e,ea,_⟩ := (r _ ad (Or.inr rfl) Y yd).mp ((p _ yd).mpr member)
    exact empty e ea

#print axioms top_row_needed

end LaverCopy.Traces.LevelDiagram
