import GuardedSequent.Normalize.DirectPole
/-! The arithmetic phase returns actual `Line` witnesses, including
transport under contraction of an equation cut. -/
namespace RichGentzen.Direct
open Signed
variable {k : Nat} {C D : Br} {x y u v a b : E} {p q : R}

theorem growLine {d : Line} (h : d.check k C = true) (i : C ⊆ D) : d.check k D = true := by
  induction d <;> simp only [Line.check,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case hyp => exact i h
  case sym ih => exact ih h
  case succ ih => exact ih h
  case trans ih jh => exact ⟨⟨ih h.1.1,jh h.1.2⟩,h.2⟩
  case inj ih => exact ⟨ih h.1,h.2⟩
  case add ih jh => exact ⟨ih h.1,jh h.2⟩
  case mul ih jh => exact ⟨ih h.1,jh h.2⟩
  all_goals exact h

namespace F

def eq (k : Nat) (x y : E) : F k where
  basis C w := ∃ d : Line, w = .line d ∧ d.check k C = true ∧ d.ends = (x,y)
  values := by rintro _ _ ⟨_,rfl,_⟩; exact .line _
  mono := by rintro _ _ _ ⟨d,rfl,h,r⟩ i; exact ⟨d,rfl,growLine h i,r⟩

theorem line {d : Line} (h : d.check k C = true) (j : d.ends = (x,y)) : (eq k x y).P C (.line d) :=
  (eq k x y).pos ⟨d,rfl,h,j⟩

theorem unary (f : Line → Line) (h : (eq k x y).P C p)
    (j : ∀ D d, C ⊆ D → Line.check k D d = true → d.ends = (x,y) →
      (f d).check k D = true ∧ (f d).ends = (a,b)) : (eq k a b).P C (.unary f p) := by
  intro D i n g
  refine Pole.go (b:=.app p (.put f n)) rfl (h D i _ ?_)
  rintro G l _ ⟨d,rfl,s,t⟩
  have m := j G d (i.trans l) s t
  exact Pole.go rfl ((line m.1 m.2).run (g.mono l))

theorem binary (f : Line → Line → Line)
    (h : (eq k x y).P C p) (z : (eq k u v).P C q)
    (j : ∀ D d e, C ⊆ D → Line.check k D d = true → d.ends = (x,y) →
      Line.check k D e = true → e.ends = (u,v) →
      (f d e).check k D = true ∧ (f d e).ends = (a,b)) : (eq k a b).P C (.binary f p q) := by
  intro D i n g
  refine Pole.go (b:=.app p (.both f q n)) rfl (h D i _ ?_)
  rintro G l _ ⟨d,rfl,s,t⟩
  refine Pole.go (b:=.app q (.put (f d) n)) rfl (z G (i.trans l) _ ?_)
  rintro H w _ ⟨e,rfl,s',t'⟩
  have m := j H d e ((i.trans l).trans w) (growLine s w) t s' t'
  exact Pole.go rfl ((line m.1 m.2).run (g.mono (l.trans w)))

theorem contradiction (x : E) : (eq k (.succ x) .zero).N C (.contra x) := by
  rintro D _ _ ⟨d,rfl,h,t⟩
  exact Pole.halt (t:=.impossible x d) rfl (by simp [Tree.check,h,t])
end F
end RichGentzen.Direct
