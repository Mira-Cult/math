import FiniteOrderAnalysis.Internal.ApertureDiagramTag

/-! Recover both coordinates, including nonstandard numerical
coordinates, modulo actual diagram equality. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s : SortTy} {x y t u : Ob s} {i j : NumTm}

theorem Tag.move (r : s.level < k) (a : Tag M s x i t) (e : Same M s t u) :
    Tag M s x i u :=
  Test.subst (P := fun z => Tag M s x i z) r
    (Form.tag M r (.old (.fixed s x)) (.old (.fixed .nat i)) (.fresh _ _)) e a

theorem Tag.unique (g : 2 ≤ k) (r : s.level < k)
    (a : Tag M s x i t) (b : Tag M s x i u) : Same M s t u := by
  cases s with
  | nat => exact Equal.trans g a (Equal.symm g b)
  | set b' => exact sameSets M r t u fun w => (a w).trans (b w).symm

def sample : (s : SortTy) → Ob s
  | .nat => .zero
  | .set _ => 0

theorem Tag.inj (g : 2 ≤ k) (r : s.level < k)
    (a : Tag M s x i t) (b : Tag M s y j t) : Same M s x y ∧ Equal M i j := by
  induction s generalizing i j with
  | nat =>
    exact tagInjective M g x i y j (Equal.trans g (Equal.symm g a) b)
  | set d ih =>
    have l := Nat.lt_of_succ_lt r
    have step {X Y T : Nat} {m n : NumTm}
        (p : Tag M (.set d) X m T) (q : Tag M (.set d) Y n T)
        {w : Ob d} (e : Member M d w X) : Member M d w Y := by
      obtain ⟨v,h⟩ := tagExists M g l w .zero
      have z := (q v).mp ((p v).mpr (.inl ⟨w,e,h⟩))
      rcases z with ⟨w',ok,k'⟩|⟨w',k'⟩
      · exact Member.change r (ih (i := .zero) (j := .zero) l k' h).1 ok
      · exact (notZero M g n (ih l k' h).2).elim
    refine ⟨sameSets M r x y (fun _ => ⟨step a b,step b a⟩),?_⟩
    obtain ⟨v,h⟩ := tagExists M g l (sample d) i.succ
    have z := (b v).mp ((a v).mpr (.inr ⟨_,h⟩))
    rcases z with ⟨w,_,f⟩|⟨w,f⟩
    · exact (notZero M g i (ih l h f).2).elim
    · exact Equal.before g (ih l h f).2

theorem Tag.decode (g : 2 ≤ k) (r : s.level < k)
    (a : Tag M s x i t) (b : Tag M s y j u) (e : Same M s t u) :
    Same M s x y ∧ Equal M i j :=
  Tag.inj g r (Tag.move r a e) b

theorem Tag.change (g : 2 ≤ k) (r : s.level < k)
    (a : Tag M s x i t) (b : Same M s x y) (e : Equal M i j) :
    Tag M s y j t := by
  have h : Tag M s y i t :=
    Test.subst (P := fun z => Tag M s z i t) r
      (Form.tag M r (.fresh _ _) (.old (.fixed .nat i)) (.old (.fixed s t))) b a
  have n : SortTy.nat.level < k := Nat.lt_of_lt_of_le (by decide : 0 < 2) g
  exact Test.subst (s := .nat) (P := fun z => Tag M s y z t) n
    (Form.tag M r (.old (.fixed s y)) (.fresh _ _) (.old (.fixed s t))) e h

end Aperture.Names.Mixed

