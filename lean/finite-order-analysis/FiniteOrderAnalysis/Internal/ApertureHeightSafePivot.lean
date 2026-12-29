import FiniteOrderAnalysis.Internal.ApertureHeightReadings

/-! One impredicative pivot at all grades. Component j+1 is the
family of safe payloads as *the entire variable of sort j+1* varies.
All other new slots may hold arbitrary fixed names: the pin will
preserve exactly component j of the new frame. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat} {M : Henkin (vmax+3)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store vmax} {d : Nat} {u : N} {j : Fin (vmax+1)}

def only (j : Fin (vmax+1)) (X : Nat) : Store vmax :=
  fun c => if c = j.castSucc then X else 0

theorem onlyHere (j : Fin (vmax+1)) (X : Nat) : only j X j.castSucc = X := by
  simp [only]

theorem onlyFields {X : Y → Nat} (h : Rich a) (v : Atom a (.set (axis j.val)) X) :
    Fields a (signature (vmax+3)) (fun y => only j (X y)) := by
  intro i
  by_cases e : i = j.castSucc
  · subst i
    simp only [onlyHere]
    exact v
  · simp only [only, ite_eq_right e]
    exact h _ _

def Section (M : Henkin (vmax+3)) (o : Ops vmax) (d : Nat) (G : Store vmax)
    (j : Fin (vmax+1)) (X : Nat) (u : N) :=
  ∃ H, Cons M G (only j X) H ∧ Safe M o H d u

theorem sectionVisible (b : Visible M o) (d : Nat) (G : Store vmax) (j : Fin (vmax+1)) :
    Uniform M (.set (axis j.val)) (Section M o d G j) := by
  intro Y a X u p x v
  refine Form.someSlots (F := fun H y =>
    Cons M G (only j (X y)) H ∧ Safe M o H d (u y)) ?_
  intro Z s t e H w
  have r := e.rich p
  exact Form.conj
    (Form.extend M (Fields.fixed r _ G) (onlyFields (j := j) r (e x)) w)
    (visibleSafe b d r w (e v))

theorem sectionAt {X : Nat} (h : Cons M G (only j X) H) :
    Section M o d G j X u ↔ Safe M o H d u := by
  refine ⟨?_,fun z => ⟨H,h,z⟩⟩
  rintro ⟨T,t,v⟩
  rw [←(equivalentHead t h).safe o d]; exact v

def Pivot (M : Henkin (vmax+3)) (o : Ops vmax) (d : Nat) (G A : Store vmax) :=
  (∀ u, Member M .nat u (A (0 : Hue vmax)) ↔ Safe M o G d u) ∧
    ∀ (j : Fin (vmax+1)) X H, Cons M G (only j X) H → ∀ u,
      Fiber M (.set (axis j.val)) (A j.succ) X u ↔ Safe M o H d u

theorem pivot (b : Visible M o) (d : Nat) (G : Store vmax) :
    ∃ A, Pivot M o d G A := by
  have v : Test M .nat (Safe M o G d) := visibleSafe b d (root.next .nat)
    (Fields.fixed (root.next .nat) _ G) (.fresh _ _)
  obtain ⟨X,x⟩ := Test.comprehension (by change 1 < vmax+3; omega) v
  obtain ⟨B,w⟩ := bundle (m := vmax+1)
    (R := fun j F => ∀ Y u, Fiber M (.set (axis j.val)) F Y u ↔ Section M o d G j Y u)
    (fun j => by
      obtain ⟨F,l,_⟩ := Uniform.graph (sectionVisible b d G j) (by omega)
        (fits (k := vmax+3) j.succ)
      exact ⟨F,l⟩)
  exact ⟨Bridge.cons X B,x,fun j Y _ h u => (w j Y u).trans (sectionAt h)⟩

end Aperture.Names.Mixed.Height
