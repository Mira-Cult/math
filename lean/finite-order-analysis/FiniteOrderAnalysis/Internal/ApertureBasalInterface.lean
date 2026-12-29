import FiniteOrderAnalysis.Internal.ApertureBasalResidual

/-! Reduction for Graded.Code.program (vmax) d: the only remaining hypothesis is a local implementation against actual transition outputs, with initial state agreement. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

variable {d : Nat} {M : Henkin (vmax+2)}

/-- One coded transition on any model digit. State zero is a state,
not the absence of an edge. -/
def next (M : Henkin (vmax+2)) (n : Nat) (x k y l : NumTm) :=
  link (vmax) n (val M x) (val M k) (val M y) (val M l)

structure Interface (M : Henkin (vmax+2)) (n : Nat) where
  ops : Basal.Ops vmax
  data : Basal.Data vmax
  init : S (encode (val M data.dot) (val M (ops.push .launch data.nil))) =
    start (model M)
  localRules : ∀ U, Basal.Binary M U → Basal.Front (next M n) U →
    Basal.Local M {ops with run := U} data n

def walk (m : Interface M d) : Basal.Walk M (cones M (vmax) d) d where
  ops := m.ops
  data := m.data
  next := next M d
  check := m.localRules
  atState w x k := active (vmax) d (val M w) (val M x) (val M k)
  describe := by
    intro Y a w x k p uw ux uk
    exact seenActive (vmax) d p (Term.atom (B := model M) uw) (Term.atom ux) (Term.atom uk)
  follow := by
    intro w x k i v h e
    obtain ⟨y,l,p,q⟩ := propagate h (i := val M i) (v := val M v) e
    refine Or.inr ⟨raw y,raw l,?_⟩
    change link _ _ _ _ (val M (raw y)) (val M (raw l)) ∧
      active _ _ _ (val M (raw y)) (val M (raw l))
    rw [val_raw,val_raw]; exact ⟨p,q⟩

theorem interprets (m : Interface M d) :
    Basal.Interprets M (Graded.Code.program (vmax) d) d := by
  refine ⟨_,laws M _ d,walk m,?_⟩
  change active (vmax) d 0 (val M m.data.dot) (val M (m.ops.push .launch m.data.nil))
  intro t
  rw [cat_zero,valid_at,m.init]

theorem proved (s : ∀ M : Henkin (vmax+2), Nonempty (Interface M d)) :
    ∃ p : Pf, infer (Ctx.empty (vmax+2)) p =
      some ⟨[],[WO (formula (Graded.Code.program (vmax) d))]⟩ :=
  Basal.stockProof (d := d) fun M => interprets (Classical.choice (s M))

end
end Aperture.Names.Mixed.Numerics.BasalColours
