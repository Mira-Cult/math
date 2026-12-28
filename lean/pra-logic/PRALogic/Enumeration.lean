import PRALogic.Syntax
import ArithmeticCoding.PRCode

/-! Object formula/term countability for metatheoretic saturation. -/
namespace Aperture.PRA.Object
open Bridge Batch

def Tm.code : Tm → Nat
  | .var i => encode 0 i
  | @Tm.op k f v => encode 1 (encode k (encode (prCode f) (arrayCode fun i => (v i).code)))

theorem Tm.codeInj {s t : Tm} (h : s.code = t.code) : s = t := by
  induction s generalizing t <;> cases t <;>
    simp (config := { decide := true }) only [code,encodeInj,false_and] at h
  all_goals try contradiction
  case var.var => exact congrArg Tm.var h.2
  case op.op =>
    obtain ⟨_,e,a,b⟩ := h
    subst_vars
    rename_i ih
    have hf := prInj a
    have := funext fun i => ih i (arrayInj b i)
    subst_vars; rfl

def Fm.code : Fm → Nat
  | .eq t u => encode 0 (encode t.code u.code)
  | .bot => encode 1 0
  | .imp p q => encode 2 (encode p.code q.code)

theorem Fm.codeInj {s t : Fm} (h : s.code = t.code) : s = t := by
  induction s generalizing t <;> cases t <;>
    simp (config := { decide := true }) only [code,encodeInj,false_and] at h
  all_goals try contradiction
  case bot.bot => rfl
  case eq.eq => rw [Tm.codeInj h.2.1,Tm.codeInj h.2.2]
  case imp.imp ih ih' _ _ => rw [ih h.2.1,ih' h.2.2]

def number (e : Fm × Tm) := encode e.1.code e.2.code

theorem numberInj {a b : Fm × Tm} (h : number a = number b) : a = b :=
  Prod.ext (Fm.codeInj (encodeInj.mp h).1) (Tm.codeInj (encodeInj.mp h).2)

noncomputable def enumerate (n : Nat) : Fm × Tm := by
  classical
  exact if h : ∃ e, number e = n then Classical.choose h else (.bot,.zero)

theorem enumerated (e : Fm × Tm) : enumerate (number e) = e := by
  unfold enumerate
  split
  · rename_i h; exact numberInj (Classical.choose_spec h)
  · rename_i h; exact False.elim (h ⟨e,rfl⟩)

end Aperture.PRA.Object
