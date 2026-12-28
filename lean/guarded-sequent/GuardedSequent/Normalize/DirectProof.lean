import GuardedSequent.Normalize.DirectSubst
/-! Arithmetic operations are lifted through the continuation relation.
No comparison between arbitrary formulas or semantic values is used by
the evaluator. `put` compares only the signs in the input syntax. -/
namespace RichGentzen.Direct
open Signed
open Internal (paint repaint Sorted)
variable {k : Nat} {C B D : Br} {ρ : Env k} {h : Table} {m : Signed}
variable {p : CutTree} {x y a : E} {v : R}

def truth (ρ : Env k) (a : E) := (eval ρ (padded k) a).2

def atSign (ρ : Env k) : Signed → Br → R → Prop
  | pos a => (truth ρ a).P
  | neg a => (truth ρ a).N

def Holds (ρ : Env k) (h : Table) (C B : Br) := ∀ m ∈ C, atSign ρ m B (h m)
def Valid (k : Nat) (C : Br) (p : CutTree) := ∀ (ρ : Env k) (B : Br) (h : Table), Ready ρ →
  Holds ρ h C B → Pole k B (.exec p (visible ρ) h)

theorem Holds.mono (g : Holds ρ h C B) (u : B ⊆ D) : Holds ρ h C D := by
  intro a e
  cases a with
  | pos t => exact F.P.mono (X:=truth ρ t) (g _ e) u
  | neg t => exact F.N.mono (X:=truth ρ t) (g _ e) u

theorem Holds.cons (g : Holds ρ h C B) (u : atSign ρ m B v) : Holds ρ (put h m v) (m::C) B := by
  intro d z
  by_cases j : d = m
  · subst d; simpa [put] using u
  · simp only [put,j,↓reduceIte]; exact g _ (List.mem_of_ne_of_mem j z)

theorem Valid.conclude (q : Valid k (neg a::C) p) (r : Ready ρ) (g : Holds ρ h C B) :
    (truth ρ a).P B (.suspend p (visible ρ) h (neg a)) := by
  intro D e n u
  exact Pole.go rfl (q _ _ _ r ((g.mono e).cons u))

theorem ground (r : Ready ρ) (w : OK k [] (.eq x y) .fm) :
    truth ρ (.eq x y) = F.eq k (paint (visible ρ) x) (paint (visible ρ) y) := by
  cases w with
  | eq l b =>
    obtain ⟨v,e,_,j⟩ := value r (padded k) l
    obtain ⟨u,d,_,i⟩ := value r (padded k) b
    simp only [truth,eval,e,d,read_pack,j,i,prop,name]

theorem equation (w : Sorted k C) (r : Ready ρ) (g : Holds ρ h C B) {d : Line}
    (l : d.check k C = true) :
    (F.eq k (paint (visible ρ) d.ends.1) (paint (visible ρ) d.ends.2)).P B
      (arithmetic (visible ρ) h d) := by
  induction d <;> simp only [Line.check,Bool.and_eq_true,decide_eq_true_eq,kind_iff] at l <;>
    simp only [Line.ends,paint,arithmetic]
  case hyp x y =>
    rw [←ground r (w _ l)]; exact g _ l
  case refl x =>
    exact F.line (d:=.refl _) (decide_eq_true (repaint l r.typed).check) rfl
  case sym d ih =>
    exact F.unary _ (ih l) (by intro _ _ _ s t; simp [Line.check,Line.ends,s,t])
  case trans d e ih jh =>
    exact F.binary _ (ih l.1.1) (jh l.1.2)
      (by intro _ _ _ _ s t u v; simp [Line.check,Line.ends,s,t,u,v,l.2])
  case succ d ih =>
    exact F.unary _ (ih l) (by intro _ _ _ s t; simp [Line.check,Line.ends,s,t])
  case add d e ih jh =>
    exact F.binary _ (ih l.1) (jh l.2)
      (by intro _ _ _ _ s t u v; simp [Line.check,Line.ends,s,t,u,v])
  case mul d e ih jh =>
    exact F.binary _ (ih l.1) (jh l.2)
      (by intro _ _ _ _ s t u v; simp [Line.check,Line.ends,s,t,u,v])
  case inj x y d ih =>
    exact F.unary _ (ih l.1) (by intro _ _ _ s t; simp [Line.check,Line.ends,s,t,l.2,paint])
  case addZ =>
    exact F.line (d:=.addZ _) (decide_eq_true (repaint l r.typed).check) rfl
  case mulZ =>
    exact F.line (d:=.mulZ _) (decide_eq_true (repaint l r.typed).check) rfl
  case addS =>
    exact F.line (d:=.addS _ _) (by simp [Line.check,(repaint l.1 r.typed).check,(repaint l.2 r.typed).check]) rfl
  case mulS =>
    exact F.line (d:=.mulS _ _) (by simp [Line.check,(repaint l.1 r.typed).check,(repaint l.2 r.typed).check]) rfl

end RichGentzen.Direct
