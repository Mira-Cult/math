import FiniteOrderAnalysis.Internal.ApertureDiagramMixed

/-! T_s(x,n) codes the pair at the *same* sort as x.
At successor sort use a complete nonempty marker column instead of
choosing a particular distinguished empty lower object. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s : SortTy} {Y : Type} {a : Y → Assign.Map}

def Tag (M : Henkin k) : (s : SortTy) → Ob s → NumTm → Ob s → Prop
  | .nat, x, n, t => Equal M t (tag x n)
  | .set b, X, n, T => ∀ t, Member M b t T ↔
    (∃ x, Member M b x X ∧ Tag M b x .zero t) ∨ (∃ x, Tag M b x n.succ t)

theorem Atom.zero (a : Y → Assign.Map) : Atom a .nat (fun _ => NumTm.zero) :=
  ⟨.num .zero,rfl,fun _ => rfl⟩

theorem Atom.extract {f : Y → NumTm} (d : Atom a .nat f) :
    ∃ x, ∀ y, Assign.num (a y).nv x = f y := by
  obtain ⟨u,b,h⟩ := d
  cases u with
  | setVar => cases b
  | num x => exact ⟨x,fun y => Tm.num.inj (h y)⟩

theorem Atom.next {f : Y → NumTm} (d : Atom a .nat f) :
    Atom a .nat (fun y => (f y).succ) := by
  obtain ⟨x,h⟩ := d.extract
  refine ⟨.num x.succ,rfl,fun y => ?_⟩
  rw [Assign.tm,Assign.num,h]; rfl

theorem Atom.pair {f g : Y → NumTm} (d : Atom a .nat f) (e : Atom a .nat g) :
    Atom a .nat (fun y => tag (f y) (g y)) := by
  obtain ⟨x,h⟩ := d.extract
  obtain ⟨z,w⟩ := e.extract
  refine ⟨.num (tag x z),rfl,fun y => ?_⟩
  simp only [Assign.tm,tag,Assign.num,h,w,termOf]

theorem columns (M : Henkin k) (r : s.level+1 < k)
    (h : ∀ {Y : Type} {a : Y → Assign.Map} {x t : Y → Ob s} {n : Y → NumTm},
      Atom a s x → Atom a .nat n → Atom a s t →
      Form M a (fun y => Tag M s (x y) (n y) (t y)))
    {X : Y → Nat} {n : Y → NumTm} {t : Y → Ob s}
    (l : Atom a (.set s) X) (u : Atom a .nat n) (v : Atom a s t) :
    Form M a (fun y =>
      (∃ x, Member M s x (X y) ∧ Tag M s x .zero (t y)) ∨
      (∃ x, Tag M s x (n y).succ (t y))) := by
  refine Form.disj ?_ ?_
  · apply Form.some (Nat.lt_of_succ_lt r)
    exact Form.conj (Form.mem M r (.fresh s _) l.old) (h (.fresh s _) (.zero _) v.old)
  · apply Form.some (Nat.lt_of_succ_lt r)
    exact h (.fresh s _) u.next.old v.old

theorem Form.tag (M : Henkin k) (r : s.level < k)
    {x t : Y → Ob s} {n : Y → NumTm}
    (l : Atom a s x) (u : Atom a .nat n) (v : Atom a s t) :
    Form M a (fun y => Tag M s (x y) (n y) (t y)) := by
  induction s generalizing Y with
  | nat => exact Form.eq M r v (Atom.pair l u)
  | set b ih =>
    simp only [Tag]
    apply Form.every (s := b) (Nat.lt_of_succ_lt r)
    exact Form.iff (Form.mem M r (.fresh b _) v.old)
      (columns M r (ih (Nat.lt_of_succ_lt r)) l.old u.old (.fresh b _))

theorem tagExists (M : Henkin k) (g : 2 ≤ k) (r : s.level < k) (x : Ob s) (n : NumTm) :
    ∃ t, Tag M s x n t := by
  cases s with
  | nat => exact ⟨tag x n,Equal.refl g _⟩
  | set b =>
    exact Test.comprehension (s := b) (M := M)
      (P := fun t => (∃ a, Member M b a x ∧ Tag M b a .zero t) ∨
        (∃ a, Tag M b a n.succ t)) r
      (columns M r (Form.tag M (Nat.lt_of_succ_lt r))
        (.old (.fixed (.set b) x)) (.old (.fixed .nat n)) (.fresh b _))

end Aperture.Names.Mixed

