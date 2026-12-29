import FiniteOrderAnalysis.Internal.ApertureHeightMachine

/-! Passage between representative terms and a local continuation on quotient numbers. The only ambient assumption is closure under concrete transitions. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop}

theorem congrU (h : Height.Binary M U) {x k y l : NumTm} (hx : val M x = val M y)
    (hk : val M k = val M l) (u : U x k) : U y l := by
  have a : Test M .nat (fun t => U t k) :=
    h (root.next _) (.fresh _ _) ((root.next _) .nat k)
  have b : Test M .nat (fun t => U y t) :=
    h (root.next _) ((root.next _) .nat y) (.fresh _ _)
  exact b.subst Height.numerals (val_eq.mp hk) (a.subst Height.numerals (val_eq.mp hx) u)

def testAt (M : Henkin (vmax+3)) (U : NumTm → NumTm → Prop) (x k : Q (model M)) :=
  U (raw x) (raw k)

theorem testVal (h : Height.Binary M U) (x k : NumTm) :
    testAt M U (val M x) (val M k) ↔ U x k :=
  ⟨congrU h (val_raw _) (val_raw _),
   congrU h (val_raw _).symm (val_raw _).symm⟩

theorem close {d : Nat} (h : Height.Binary M U)
    (t : Height.Front (next M d) U) : Closed (testAt M U) (vmax+1) d := by
  constructor
  intro x k a
  apply t
  intro y l e
  obtain ⟨i,p⟩ := e
  rw [val_raw,val_raw,transition] at p
  exact (testVal h _ _).mp (a i _ _ p)

theorem seenTest {Y : Type} {a : Y → Assign.Map} {f g : Y → Q (model M)}
    (h : Height.Binary M U) (p : Rich a) (u : Term a f) (v : Term a g) :
    Form M a (fun y => testAt M U (f y) (g y)) := by
  let F : NumTm → NumTm → Y → Prop := fun x k y =>
    (val M x=f y ∧ val M k=g y) ∧ U x k
  have e : Form M a (fun y => ∃ x k, F x k y) := by
    refine Form.some (s := .nat) (F := fun x y => ∃ k, F x k y) Height.numerals ?_
    refine Form.some (s := .nat) (F := fun k (z : NumTm × Y) => F z.1 k z.2) Height.numerals ?_
    let r := (p.next .nat).next .nat
    exact (((same (Term.prior _ _) u.old.old).conj
      (same (Term.here _ _) v.old.old)).conj (h r (.old (.fresh _ _)) (.fresh _ _)))
  refine e.iffOf fun y => ⟨?_,?_⟩
  · rintro ⟨x,k,⟨hx,hk⟩,a⟩
    rw [←hx,←hk,testVal h]
    exact a
  · intro u
    exact ⟨_,_,⟨val_raw _,val_raw _⟩,u⟩

end
end Aperture.Names.Mixed.Numerics.Colours.Machine
