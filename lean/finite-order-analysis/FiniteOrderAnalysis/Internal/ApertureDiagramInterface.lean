import FiniteOrderAnalysis.Internal.ApertureDiagramResidual

/-! Reduction for Code.program d: the only remaining hypothesis is a local implementation against actual transition outputs, with initial state agreement. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {F : Code.Family} {d n : Nat} {M : Henkin 3}

/-- One coded transition on any model digit. State zero is a state,
not the absence of an edge. -/
def next (M : Henkin 3) (F : Code.Family) (n : Nat) (x k y l : NumTm) :=
  link F n (val M x) (val M k) (val M y) (val M l)

structure Interface (M : Henkin 3) (F : Code.Family) (n : Nat) where
  ops : Board.Ops
  data : Board.Data
  init : S (encode (val M data.dot) (val M (ops.push .launch data.nil))) =
    start (model M) (F n)
  localRules : ∀ U, Board.Binary M U → Board.Front (next M F n) U →
    Board.Local M {ops with run := U} data n

def walk (m : Interface M F n) (d : Nat) : Board.Walk M (cones M F d) n where
  ops := m.ops
  data := m.data
  next := next M F n
  check := m.localRules
  atState w x k := active F d n (val M w) (val M x) (val M k)
  describe := by
    intro Y a w x k p uw ux uk
    exact seenActive F d n p (Term.atom (B := model M) uw) (Term.atom ux) (Term.atom uk)
  follow := by
    intro w x k i v h e
    obtain ⟨y,l,p,q⟩ := propagate h (i := val M i) (v := val M v) e
    refine Or.inr ⟨raw y,raw l,?_⟩
    change link _ _ _ _ (val M (raw y)) (val M (raw l)) ∧
      active _ _ _ _ (val M (raw y)) (val M (raw l))
    rw [val_raw,val_raw]; exact ⟨p,q⟩

def join (s : ∀ n, n ≤ d → Interface M F n) : Board.Join M (cones M F d) d where
  header n w := header F d n (val M w)
  initial := topHeader _ _
  zero := by
    intro w h
    let m := s 0 (Nat.zero_le _)
    exact ⟨walk m d,stageZero h m.init⟩
  step := by
    intro n b w i v h e
    let m := s (n+1) b
    rcases descend h (i := val M i) (v := val M v) e m.init with ⟨z,u⟩|⟨z,u⟩
    · exact Or.inl ⟨val_eq.mp z,u⟩
    · exact Or.inr ⟨mt val_eq.mpr z,walk m d,u⟩

theorem interprets (s : ∀ n, n ≤ d → Interface M F n) :
    Board.Interprets M (Code.checkerCode F d) d :=
  ⟨_,laws M F d,⟨join s⟩⟩

theorem proved (s : ∀ (M : Henkin 3) n, n ≤ d → Nonempty (Interface M Code.transition n)) :
    ∃ q, Code.Proved d q :=
  Board.checked fun M => interprets fun n b => Classical.choice (s M n b)

theorem allWidths (s : ∀ (M : Henkin 3) n, Nonempty (Interface M Code.transition n)) :
    Code.EachProof :=
  Board.each fun _ M => interprets fun n _ => Classical.choice (s M n)

end
end Aperture.Names.Mixed.Numerics
