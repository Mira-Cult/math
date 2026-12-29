import FiniteOrderAnalysis.Internal.ApertureDiagramInductions

/-! Two stores can have different names and contain different junk
outside the tagging image. A program can use only their readings. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram
variable {M : Henkin 3} {o : Ops} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store} {d h s t z : Nat} {i j u f l x : N} {r c : Bool} {m : Link}

def Identical (M : Henkin 3) (G D : Store) :=
  ∀ j i B, Row M (signature 3 j) (G j) i B ↔ Row M (signature 3 j) (D j) i B

theorem Identical.refl (M : Henkin 3) (G : Store) : Identical M G G :=
  fun _ _ _ => Iff.rfl

theorem Identical.symm (h : Identical M G D) : Identical M D G :=
  fun j i B => (h j i B).symm

theorem equivalentHead {K : Store}
    (p : Cons M G A H) (q : Cons M G A K) : Identical M H K := by
  intro j i B
  let s := signature 3 j
  let P (n : N) := Row M s (H j) n B ↔ Row M s (K j) n B
  have seen : Test M .nat P := Form.iff
    (Form.row M (fits j) (.old (.fixed (.set s) (H j))) (.fresh _ _) (.old (.fixed (.set s) B)))
    (Form.row M (fits j) (.old (.fixed (.set s) (K j))) (.fresh _ _) (.old (.fixed (.set s) B)))
  apply Test.induct (by decide) seen _ _ i
  · constructor
    · intro h
      exact Row.retarget (fits j) (q j).1 (Row.unique (fits j) (p j).1 h)
    · intro h
      exact Row.retarget (fits j) (p j).1 (Row.unique (fits j) (q j).1 h)
  · intro n _
    exact ((p j).2 n B).trans ((q j).2 n B).symm

theorem Identical.cons (l : Identical M G D) (p : Cons M G A H) : Cons M D A H :=
  fun j => ⟨(p j).1, fun n B => ((p j).2 n B).trans (l j n B)⟩

theorem Identical.selected (l : Identical M G D) (c : Bool) (i u : N) :
    Selected M G c i u ↔ Selected M D c i u := by
  cases c
  · obtain ⟨A,e⟩ := reading M G i
    exact ((e 0) u).trans (((l 0 i _).mp (e 0) u).symm)
  · change Role M (G 0) (G 1) i u ↔ Role M (D 0) (D 1) i u
    exact exists_congr fun _ => and_congr (l 0 .zero _)
      (exists_congr fun _ => and_congr (l 1 i _) Iff.rfl)

theorem Identical.safe (l : Identical M G D) (o : Ops) (h : Nat) :
    Safe M o G h = Safe M o D h := by
  have eq : Atoms M o G = Atoms M o D := by
    funext f; apply propext
    exact forall_congr' fun c => forall_congr' fun i => forall_congr' fun u =>
      imp_congr_right fun _ => l.selected c i u
  induction h with
  | zero => exact eq
  | succ h ih =>
    funext f; apply propext
    rw [Safe,Safe,eq,ih]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact forall_congr' fun A => forall_congr' fun H =>
      imp_congr_left (⟨l.cons,l.symm.cons⟩ : Cons M G A H ↔ Cons M D A H)

theorem Safe.atom (w : Safe M o G h f) : Atoms M o G f := by
  cases h with
  | zero => exact w
  | succ => exact w.1

end Aperture.Names.Mixed.Board
