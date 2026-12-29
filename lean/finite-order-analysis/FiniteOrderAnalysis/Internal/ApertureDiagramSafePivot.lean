import FiniteOrderAnalysis.Internal.ApertureDiagramReadings

/-! The actual impredicative pivot: materialize a set of safe boxes
and a class of safe-box sections indexed by the next real. The latter
must work uniformly in the incoming real, not just at the one currently
on the store. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram
variable {M : Henkin 3} {o : Ops} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store} {d h s t z : Nat} {i j u f l x : N} {r c : Bool} {m : Link}

def slot (X F : Nat) : Store := Bridge.cons X (fun _ => F)

theorem slotFields {X F : Y → Nat} (v : Atom a .real X) (w : Atom a .cls F) :
    Fields a (signature 3) (fun y => slot (X y) (F y)) := by
  intro i
  have p : i = 0 ∨ i = 1 := by
    apply Or.imp _ _ (show i.val = 0 ∨ i.val = 1 by omega)
    · exact fun h => Fin.ext h
    · exact fun h => Fin.ext h
  rcases p with rfl|rfl
  · exact v
  · exact w

def Section (M : Henkin 3) (o : Ops) (d : Nat) (G : Store) (F X : Nat) (u : N) :=
  ∃ H, Cons M G (slot X F) H ∧ Safe M o H d u

theorem sectionVisible (b : Visible M o) (d : Nat) (G : Store) (F : Nat) :
    Uniform M .real (Section M o d G F) := by
  intro Y a X u p x v
  refine Form.someSlots (F := fun H y =>
    Cons M G (slot (X y) F) H ∧ Safe M o H d (u y)) ?_
  intro Z s j e H w
  have r := e.rich p
  exact Form.conj
    (Form.extend M (Fields.fixed r _ G) (slotFields (e x) (r .cls F)) w)
    (visibleSafe b d r w (e v))

theorem sectionAt {F X : Nat} (h : Cons M G (slot X F) H) :
    Section M o d G F X u ↔ Safe M o H d u := by
  refine ⟨?_,fun z => ⟨H,h,z⟩⟩
  rintro ⟨T,t,v⟩
  rw [←(equivalentHead t h).safe o d]; exact v

def Pivot (M : Henkin 3) (o : Ops) (d : Nat) (G A : Store) :=
  (∀ u, Member M .nat u (A 0) ↔ Safe M o G d u) ∧
  ∃ F, (∀ X u, ¬Fiber M .real F X u) ∧
    ∀ X H, Cons M G (slot X F) H → ∀ u, Fiber M .real (A 1) X u ↔ Safe M o H d u

theorem emptyFamily (M : Henkin 3) : ∃ F, ∀ X u, ¬Fiber M .real F X u := by
  have e : Test M .real (fun t => ¬Same M .real t t) :=
    (Form.eq M (s := .real) (by decide) (.fresh _ _) (.fresh _ _)).neg
  obtain ⟨F,f⟩ := Test.comprehension (by decide) e
  refine ⟨F,?_⟩
  rintro _ _ ⟨t,_,w⟩
  exact ((f t).mp w) (Same.refl (by decide) t)

theorem pivot (b : Visible M o) (d : Nat) (G : Store) :
    ∃ A, Pivot M o d G A := by
  have v : Test M .nat (Safe M o G d) := visibleSafe b d (root.next .nat)
    (Fields.fixed (root.next .nat) _ G) (.fresh _ _)
  obtain ⟨X,x⟩ := Test.comprehension (by decide) v
  obtain ⟨F,f⟩ := emptyFamily M
  obtain ⟨B,l,_⟩ := Uniform.graph (sectionVisible b d G F) (by decide) (by decide)
  exact ⟨slot X B,x,F,f,fun Y _ h u => (l Y u).trans (sectionAt h)⟩

theorem atPivot (p : Pivot M o d G A) (e : Cons M G A H) :
    (∀ u, Selected M H false .zero u ↔ Safe M o G d u) ∧
    ∃ F, (∀ X u, ¬Fiber M .real F X u) ∧
      ∀ X T, Cons M G (slot X F) T → ∀ u, At M (H 1) .zero X u ↔ Safe M o T d u := by
  obtain ⟨x,F,t,v⟩ := p
  exact ⟨fun u => ((e.here 0) u).trans (x u),F,t,
    fun X T w u => ((e.here 1).atFamily (by decide) X u).trans (v X T w u)⟩

end Aperture.Names.Mixed.Board
