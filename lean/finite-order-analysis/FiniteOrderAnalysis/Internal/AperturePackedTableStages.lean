import FiniteOrderAnalysis.Internal.AperturePackedTableIteration

/-! The nonstandard table represented by the last column of the
trajectory. A row supplies an actual relation at every model time. -/
namespace Aperture.Names.Mixed.PackedTables
open Z3Source Z3Source.Diagram
variable {n : Nat} {M : Henkin (n+3)} {Y : Type} {a : Y → Assign.Map}

abbrev Table (n : Nat) := Vector n → NumTm → NumTm → Prop

def Known (M : Henkin (n+3)) (S : Table n) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {G : Y → Vector n} {h f : Y → NumTm},
    Rich a → Fields a (sorts n) G → Atom a .nat h → Atom a .nat f →
      Form M a (fun y => S (G y) (h y) (f y))

def View (M : Henkin (n+3)) (T : Slots (n+3)) (G : Vector n) (h f : NumTm) :=
  ∃ r, Row M (top n) (T (last n)) h r ∧ Hold M r G f

theorem shownView (M : Henkin (n+3)) (T : Slots (n+3)) : Known M (View M T) := by
  intro Y a G h f p w u z
  refine Form.some (s := codeTy n) (room n) (F := fun r y =>
    Row M (top n) (T (last n)) (h y) r ∧ Hold M r (G y) (f y)) ?_
  exact Form.conj (Form.row M (room n) (.old (p _ _)) u.old (.fresh _ _))
    (hasHold M (p.next _) (.fresh _ _) (w.pull (Lift.next _ _)) z.old)

theorem viewAt {T B : Slots (n+3)} {h : NumTm} (u : Read M T h B) (G : Vector n) (f : NumTm) :
    View M T G h f ↔ Hold M (B (last n)) G f := by
  constructor
  · rintro ⟨r,w,t⟩
    have q : Test M (codeTy n) (fun R => Hold M R G f) :=
      hasHold M (root.next _) (.fresh _ _) (Fields.fixed (root.next _) _ G) (.old (.fixed .nat f))
    exact q.subst (room n) (Row.unique (room n) w (u (last n))) t
  · exact fun t => ⟨_,u (last n),t⟩

theorem tabulate {P : Relation n} {F : Nat → Relation n}
    (v : Regular M P) (w : Family M F) :
    ∃ S : Table n, Known M S ∧
      (∀ G f, S G .zero f ↔ P G f) ∧
      ∀ h, ∃ r, (∀ G f, S G h f ↔ Hold M r G f) ∧ (∀ G f, S G h.succ f ↔ F r G f) := by
  obtain ⟨c,b⟩ := existsDefines (by omega) v
  let A : Slots (n+3) := fun _ => c
  have u : Rule M (Evolve M F) := fun p v t u => evolves (P:=F) w p v t u
  have g : 2 ≤ n+3 := by omega
  obtain ⟨T,t⟩ := trajectory M g u (advanceColumn w) (determined w) A
  refine ⟨View M T,shownView M T,?_,?_⟩
  · exact fun G f => (viewAt (Run.start g t) G f).trans (interpret (by omega) v b G f)
  · intro h
    obtain ⟨B,C,r,z,p⟩ := Run.transition g u t h
    exact ⟨B (last n),viewAt r,fun G f =>
      (viewAt z G f).trans (interpret (by omega) (regularAt w (B (last n))) p.1 G f)⟩

end Aperture.Names.Mixed.PackedTables
