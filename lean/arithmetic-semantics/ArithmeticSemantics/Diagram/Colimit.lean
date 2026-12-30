import ArithmeticSemantics.Diagram.Schedule

namespace Z3Source.Diagram
open Ren
variable {k : Nat} {m : Model k} {c : Ctx} {s : SortTy} {x : Fm}

theorem Logic.localize {V W : Fm → Prop} (h : Logic c V)
    (a : ∀ x, Fm.wf c x = true → (W x ↔ V x)) : Logic c W := by
  refine ⟨(fun z => h.zero ((a .bot rfl).mp z)),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x g; rw [a (.neg x) g,a x g,h.neg g]
  · intro x y b f; rw [a (.and x y) (by simp [Fm.wf,b,f]),a x b,a y f,h.conj b f]
  · intro x y b f; rw [a (.or x y) (by simp [Fm.wf,b,f]),a x b,a y f,h.disj b f]
  · intro x y b f; rw [a (.imp x y) (by simp [Fm.wf,b,f]),a x b,a y f,h.arr b f]
  · intro s x u g b e
    rw [a (.all s x) (by simp [Fm.wf,g,b]),a _ (sub_fm b g e (Nat.zero_le _))]
    exact h.inst g b e
  · intro s x u g b e
    rw [a (.ex s x) (by simp [Fm.wf,g,b]),a _ (sub_fm b g e (Nat.zero_le _))]
    exact h.pack g b e
  · intro s u g e
    exact (a _ (by simp [Fm.wf,g,e])).mpr (h.eqR g e)
  · intro s x u v g e f b
    rw [a (.eq s u v) (by simp [Fm.wf,g,e,f]),a _ (sub_fm b g e (Nat.zero_le _)),
      a _ (sub_fm b g f (Nat.zero_le _))]
    exact h.change g e f b
  · intro s x g b
    exact (a _ (by simp only [compFormula,Fm.wf,Bool.and_eq_true]; exact ⟨g,specFits g b⟩)).mpr
      (h.comp g b)
  · intro s g; exact (a _ (extFits g)).mpr (h.ext g)
  · intro x g b; exact (a _ (indFits g b)).mpr (h.ind g b)
  · intro g z; exact (a _ (paFits g z)).mpr (h.pa g z)

namespace Stage

def limit (p : Stage m) (x : Fm) : Prop :=
  ∃ n, x.wf (p.run n).ctx = true ∧ (p.run n).read x

theorem atStage (p : Stage m) (n : Nat) (e : x.wf (p.run n).ctx = true) :
    p.limit x ↔ (p.run n).read x := by
  refine ⟨?_,fun h => ⟨n,e,h⟩⟩
  rintro ⟨j,g,f⟩
  exact ((p.moves (Nat.le_max_left n j)).same x e).mpr
    (((p.moves (Nat.le_max_right n j)).same x g).mp f)

theorem holds (p : Stage m) (l : c.length = k) : Logic c p.limit := by
  obtain ⟨n,h⟩ := covers p c l
  apply Logic.localize (pull (p.run n).logic h)
  intro x g
  have b := h.fmOK g
  rw [id_fm] at b ⊢
  exact p.atStage _ b

theorem responds (p : Stage m) (l : c.length = k) (e : x.wf c = true) :
    ∃ n, x.wf (p.run n).ctx = true ∧ Serves (p.run n) (p.run (n+1)) x := by
  obtain ⟨i,h⟩ := covers p c l
  let n := 2 * cp i (key x)
  have r : i ≤ n := by have := cp_left i (key x); unfold n; omega
  have b := h.fmOK e
  rw [id_fm] at b
  exact ⟨n,(p.moves r).fmOK b,(p.does n).2.1 i x rfl⟩

theorem commonRoom (p : Stage m) (l : c.length = k) (e : x.wf c = true)
    (b : s.level < k) {u : Tm} (g : u.ty = s) :
    ∃ n, x.wf (p.run n).ctx = true ∧ u.has (p.run n).ctx s = true := by
  obtain ⟨i,h⟩ := covers p c l
  obtain ⟨j,v⟩ := p.room b g
  have r := h.fmOK e
  rw [id_fm] at r
  exact ⟨max i j,(p.moves (Nat.le_max_left _ _)).fmOK r,(p.moves (Nat.le_max_right _ _)).tmOK v⟩

end Stage
end Z3Source.Diagram

