import FiniteOrderAnalysis.Internal.ApertureDiagramTrajectory

/-! The semantic update holds on every pair of actual readings.
No hidden choice of syntactic representatives is retained by a run. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {E : Step k} {A B C D G : Slots k} {n : NumTm}

def SlotTest (M : Henkin k) (P : Slots k → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {f : Y → Slots k}, Rich a →
    Fields a (signature k) f → Form M a (fun y => P (f y))

theorem SlotTest.change {P : Slots k → Prop} (p : SlotTest M P) (e : Agree M A B)
    (h : P A) : P B := by
  let mix (m : Nat) : Slots k := fun i => if i.val < m then B i else A i
  have b (m : Nat) (v : m ≤ k-1) : P (mix m) := by
    induction m with
    | zero => simpa [mix] using h
    | succ m ih =>
      let j : Keys k := ⟨m,v⟩
      let w (z : Nat) : Slots k := fun i => if i = j then z else mix m i
      have u : Test M (.set (signature k j)) (fun z => P (w z)) := by
        apply p (a := ext (.set (signature k j)) base) (f := fun y => w y.1) (root.next _)
        intro i
        by_cases t : i = j
        · subst i; simp only [w,ite_true]; exact .fresh _ _
        · simp only [w,ite_eq_right t]; exact .old (.fixed (.set (signature k i)) _)
      have l : w (A j) = mix m := by
        funext i
        by_cases t : i = j
        · subst i; simp [w,mix,j]
        · simp [w,t]
      have r : w (B j) = mix (m+1) := by
        funext i
        by_cases t : i = j
        · subst i; simp [w,mix,j]
        · have ne : i.val ≠ m := fun z => t (Fin.ext z)
          simp only [w,ite_eq_right t,mix,show i.val < m+1 ↔ i.val < m by omega]
      rw [←r]
      apply Test.subst (fits j) u (e j)
      rw [l]; exact ih (Nat.le_of_succ_le v)
  have endEq : mix (k-1) = B := by funext i; simp [mix]
  rw [←endEq]; exact b _ (Nat.le_refl _)

theorem Rule.change (r : Rule M E) (l : Agree M A B) (u : Agree M C D) (p : E n A C) :
    E n B D := by
  have left : SlotTest M (fun Z => E n Z C) :=
    fun b f => r b (b .nat n) f (Fields.fixed b _ C)
  have right : SlotTest M (E n B) :=
    fun b f => r b (b .nat n) (Fields.fixed b _ B) f
  exact right.change u (left.change l p)

theorem Run.effect (g : 2 ≤ k) (r : Rule M E) (h : Run M E A G)
    (p : Read M G n B) (q : Read M G n.succ C) : E n B C := by
  obtain ⟨X,Y,x,y,t⟩ := h.transition g r n
  exact Rule.change r (x.agree p) (y.agree q) t

theorem exactNext (g : 2 ≤ k) (r : Rule M E) :
    Reach M E A n.succ B ↔ ∃ C, Reach M E A n C ∧ E n C B := by
  refine ⟨?_,fun ⟨_,p,e⟩ => advance g r p e⟩
  intro q
  obtain ⟨C,D,u,w,h⟩ := (nextStage g r).mp q
  exact ⟨C,u,Rule.change r (fun j => Same.refl (fits j) _) h w⟩

end Aperture.Names.Mixed
