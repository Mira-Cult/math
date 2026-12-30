import FiniteOrderAnalysis.Internal.ApertureDiagramRows

/-! Quantify over a finite heterogeneous tuple of set variables,
without a set of all tuples and without any tuple-valued term. -/
namespace Aperture.Names.Mixed
open Bridge Z3Source Z3Source.Diagram
variable {k m : Nat} {M : Henkin k} {s : SortTy} {i j : NumTm}
  {Y Z : Type} {a : Y → Assign.Map} {b : Z → Assign.Map}

def Lift (a : Y → Assign.Map) (b : Z → Assign.Map) (j : Z → Y) :=
  ∀ {s : SortTy} {x : Y → Ob s}, Atom a s x → Atom b s (fun z => x (j z))

theorem Lift.next (a : Y → Assign.Map) (s : SortTy) : Lift a (ext s a) Prod.snd :=
  fun h => h.old

theorem Lift.rich {j : Z → Y} (l : Lift a b j) (h : Rich a) : Rich b :=
  fun s t => l (h s t)

abbrev Vec (m : Nat) := Fin m → Nat
def Fields (a : Y → Assign.Map) (d : Fin m → SortTy) (f : Y → Vec m) :=
  ∀ j, Atom a (.set (d j)) (fun y => f y j)

theorem Fields.pull {d : Fin m → SortTy} {f : Y → Vec m} {j : Z → Y}
    (w : Fields a d f) (l : Lift a b j) : Fields b d (fun z => f (j z)) :=
  fun i => l (w i)

theorem Fields.fixed (h : Rich a) (d : Fin m → SortTy) (u : Vec m) :
    Fields a d (fun _ => u) := fun i => h (.set (d i)) (u i)

theorem Form.allVec (d : Fin m → SortTy) (r : ∀ i, (d i).level+1 < k)
    {F : Vec m → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b d f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∀ v, F v y) := by
  induction m generalizing Y with
  | zero =>
    let z : Vec 0 := Fin.elim0
    have e : Lift a a id := fun h => h
    have h : Fields a d (fun _ => z) := fun i => Fin.elim0 i
    exact (p e _ h).iffOf (fun y => ⟨fun u v => by
      have t : v = z := by funext i; exact Fin.elim0 i
      subst v; exact u,fun u => u z⟩)
  | succ n ih =>
    have v : Form M a (fun y => ∀ x : Nat, ∀ z : Vec n, F (cons x z) y) := by
      refine Form.every (s := .set (d 0)) (F := fun x y => ∀ z : Vec n, F (cons x z) y) (r 0) ?_
      refine ih (a := ext (.set (d 0)) a) (fun i => d i.succ) (fun i => r i.succ)
        (F := fun v y => F (cons y.1 v) y.2) ?_
      intro Z b j t z h
      have e : Lift a b (fun w => (j w).2) := fun u => t u.old
      apply p e (fun w => cons (j w).1 (z w))
      intro i
      cases i using Fin.cases with
      | zero => exact t (Atom.fresh _ _)
      | succ i => exact h i
    refine v.iffOf (fun y => ⟨?_,fun u _ _ => u _⟩)
    intro q w
    have e : cons (w 0) (fun i => w i.succ) = w := by
      funext i; cases i using Fin.cases <;> rfl
    exact e ▸ q (w 0) (fun i => w i.succ)

theorem Form.finite {F : Fin m → Y → Prop} (p : ∀ i, Form M a (F i)) :
    Form M a (fun y => ∀ i, F i y) := by
  induction m with
  | zero =>
    have nil : Form M a (fun _ => False) := by
      have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
      exact ⟨.bot,trivial,fun _ => ⟨fun h => (M.laws l).zero h,False.elim⟩⟩
    exact nil.neg.iffOf (fun _ => ⟨fun _ i => Fin.elim0 i,fun _ h => h⟩)
  | succ n ih =>
    have v := ih (F := fun i => F i.succ) (fun i => p i.succ)
    refine ((p 0).conj v).iffOf (fun y => ⟨?_,fun h => ⟨h 0,fun i => h i.succ⟩⟩)
    intro e j; cases j using Fin.cases with
    | zero => exact e.1
    | succ i => exact e.2 i

theorem bundle {R : Fin m → Nat → Prop} (p : ∀ i, ∃ x, R i x) :
    ∃ x : Vec m, ∀ i, R i (x i) := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,t⟩ := p 0
    obtain ⟨z,f⟩ := ih (R := fun i => R i.succ) (fun i => p i.succ)
    refine ⟨cons x z,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact t
    | succ j => exact f j

end Aperture.Names.Mixed

