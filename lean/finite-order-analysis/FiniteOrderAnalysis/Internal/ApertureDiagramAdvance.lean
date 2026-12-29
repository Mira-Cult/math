import FiniteOrderAnalysis.Internal.ApertureDiagramLex

/-! Scan lemmas for the literal arbitrary transition code, including stuck, failed and blocked histories. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

theorem advance_pair (p : PR 2) (w s : Q B) :
    one (Code.advance p) (encode w s) =
      if w=0 then encode w s else if s=0 then encode w s else
      encode (tail w) (two p (one Code.pred s) (head w)) := by
  unfold one Code.advance
  simp only [choose,evPair,evHd,evTl,evOne,evTwo,evProj,slot0,viewF,viewS,
    first_pair,second_pair]
  rfl

theorem advance_short (B : Base) (p : PR 2) : Shortens B (Code.advance p) := by
  intro w s
  rcases word w with rfl|⟨i,v,rfl⟩
  · exact Or.inl (by simp [advance_pair])
  by_cases e : s=0
  · exact Or.inl (by simp [advance_pair,e])
  · exact Or.inr ⟨v,two p (one Code.pred s) i,tail_lt _ _,by simp [advance_pair,e]⟩

def finish (p : PR 2) (w s : Q B) := second (scan (Code.advance p) w s)

theorem Term.finish (p : PR 2) (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.finish p (f y) (g y)) :=
  (Term.scan (Code.advance p) u v).second

@[simp] theorem finish_zero (p : PR 2) (s : Q B) : finish p 0 s=s := by
  simp [finish,scan]

@[simp] theorem finish_failed (p : PR 2) (w : Q B) : finish p w 0=0 := by
  have e : one (Code.advance p) (encode w (0 : Q B)) = encode w 0 := by simp [advance_pair]
  rw [finish,scan,frozen e,second_pair]

theorem finish_push (p : PR 2) (i w s : Q B) :
    finish p (push i w) (S s) = finish p w (two p s i) := by
  have e : one (Code.advance p) (encode (push i w) (S s)) = encode w (two p s i) := by
    simp [advance_pair,S_ne_zero]
  exact congrArg second (scan_step (advance_short B p) e)

theorem finish_cat (p : PR 2) (w u s : Q B) :
    finish p (cat w u) s = finish p u (finish p w s) := by
  refine wordInd (P := fun w => ∀ s, finish p (cat w u) s = finish p u (finish p w s))
    ?_ ?_ ?_ w s
  · apply allQ; apply same
    · apply Term.finish <;> word_expr
    · apply Term.finish
      · word_expr
      · apply Term.finish <;> word_expr
  · simp
  · intro i t h r
    rcases split r with rfl|⟨a,rfl⟩
    · simp
    · rw [cat_push,finish_push,finish_push,h]

theorem live (x : Q B) : one Code.liveTest x = if second x=0 then 0 else S 0 := by
  rw [one,Code.liveTest,choose,evOne,evInc,evZero,evProj,slot0]; rfl

variable {d : Nat}

def start (B : Base) (t : Code.Transition d) := S (numeral B (t.state Aperture.start))

theorem legal (t : Code.Transition d) (w : Q B) :
    one (Code.legalCode t) w=0 ↔ finish t.code w (start B t)=0 := by
  rw [one,Code.legalCode,evOne,live,evTwo,evPair,evConst,evProj,slot0]
  change (if finish t.code w (start B t)=0 then 0 else S 0) = 0 ↔ _
  by_cases e : finish t.code w (start B t)=0 <;> simp [e,S_ne_zero]

end
end Aperture.Names.Mixed.Numerics
