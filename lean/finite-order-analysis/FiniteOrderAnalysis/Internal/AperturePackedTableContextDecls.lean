import FiniteOrderAnalysis.Internal.AperturePackedTableContexts

/-! Source-facing compatibility declaration template. It specializes the
checked indexed StorePlan at the two actual dimensions without sharing
any grade-specific Board/Ops/Visible declarations. Only the command's
unique name is a new parser token. -/
set_option hygiene false in
macro "declare_packed_context_operations " width:term:max ceiling:term:max : command => `(
theorem numerals : SortTy.nat.level < $ceiling :=
  by change 0 < $ceiling; omega

theorem fitEnv (j : Hue vmax) : (sig vmax j).level+1 < $ceiling :=
  (StorePlan.packed $width).fits j

def Read (M : Henkin ($ceiling)) (G : Store vmax) (i : NumTm) (A : Store vmax) :=
  (StorePlan.packed $width).Read M G i A

def Cons (M : Henkin ($ceiling)) (G A H : Store vmax) :=
  (StorePlan.packed $width).Cons M G A H

theorem reading (M : Henkin ($ceiling)) (G : Store vmax) (i : NumTm) : ∃ A, Read M G i A :=
  (StorePlan.packed $width).reading M G i

theorem Read.unique {G A B : Store vmax} {i : NumTm} (u : Read M G i A) (v : Read M G i B) :
    ∀ j, Same M (.set (sig vmax j)) (A j) (B j) :=
  (StorePlan.packed $width).readUnique u v

theorem fillAll (M : Henkin ($ceiling)) (g : 2 ≤ $ceiling) (A : Store vmax) : ∃ G, ∀ i, Read M G i A :=
  (StorePlan.packed $width).fillAll M g A

theorem extend (M : Henkin ($ceiling)) (g : 2 ≤ $ceiling) (G A : Store vmax) : ∃ H, Cons M G A H :=
  (StorePlan.packed $width).extend M g G A

theorem Cons.here {G A H : Store vmax} (h : Cons M G A H) : Read M H .zero A :=
  (StorePlan.packed $width).here h

theorem Cons.there {G A H : Store vmax} (h : Cons M G A H) (i : NumTm) (B : Store vmax) :
    Read M H i.succ B ↔ Read M G i B :=
  (StorePlan.packed $width).there h i B

theorem Form.readEnv (M : Henkin ($ceiling)) {G A : Y → Store vmax} {i : Y → NumTm}
    (u : Fields a (sig vmax) G) (v : Atom a .nat i) (w : Fields a (sig vmax) A) :
    Form M a (fun y => Read M (G y) (i y) (A y)) :=
  (StorePlan.packed $width).readEnv M u v w

theorem Form.extendEnv (M : Henkin ($ceiling)) {G A H : Y → Store vmax}
    (u : Fields a (sig vmax) G) (v : Fields a (sig vmax) A)
    (w : Fields a (sig vmax) H) : Form M a (fun y => Cons M (G y) (A y) (H y)) :=
  (StorePlan.packed $width).extendEnv M u v w

theorem Form.forEnvs {F : Store vmax → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b (sig vmax) f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∀ v, F v y) :=
  (StorePlan.packed $width).forEnvs p

theorem Form.someEnvs {F : Store vmax → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b (sig vmax) f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∃ v, F v y) :=
  (StorePlan.packed $width).someEnvs p
)
