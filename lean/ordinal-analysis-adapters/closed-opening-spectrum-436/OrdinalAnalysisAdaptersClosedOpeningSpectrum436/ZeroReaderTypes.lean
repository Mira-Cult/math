import ParameterFreeReadersCoding.SimpleReaderSource
import ParameterFreeReaders.ChronologicalLevel

namespace ParameterFreeReaders.Buchholz.ID.Candidates
set_option autoImplicit false

/-- Eliminate unused free type indices at level zero; the erased term is
unchanged. The all case is a total default, never reached at level zero. -/
def simpleOf : ParameterFreeReaders.Ty → SimpleTy
  | .nat | .var _ | .all _ => .nat
  | .arr a b => .arr (simpleOf a) (simpleOf b)

theorem levelZeroSimple {Γ t a} (h : LevelTyped 0 Γ t a) :
    Nonempty (SimpleTyped (Γ.map simpleOf) t (simpleOf a)) := by
  induction h with
  | var lookup pf =>
    exact ⟨.var (by rw [List.getElem?_map,lookup];rfl)⟩
  | num => exact ⟨.num _⟩
  | lam _ _ ih => obtain ⟨d⟩:=ih; exact ⟨.lam d⟩
  | app _ _ ihf ihx => obtain ⟨f⟩:=ihf; obtain ⟨x⟩:=ihx; exact ⟨.app f x⟩
  | gen _ hlevel _ _ => omega
  | spec _ _ ht _ =>
    have hh:=ht.atLevel.2
    simp [ParameterFreeReaders.Ty.level] at hh
  | draw => exact ⟨.draw⟩
  | recur _ _ _ ihn ihz ihs =>
    obtain ⟨n⟩:=ihn; obtain ⟨z⟩:=ihz; obtain ⟨s⟩:=ihs
    exact ⟨.recur n z s⟩
  | prim _ _ iht ihu =>
    obtain ⟨t⟩:=iht; obtain ⟨u⟩:=ihu
    exact ⟨.prim t u⟩

def SimpleTy.original : SimpleTy→ParameterFreeReaders.Ty
  | .nat=>.nat
  | .arr a b=>.arr a.original b.original

theorem SimpleTy.originalLevel (a : SimpleTy) : AtLevel 0 a.original := by
  induction a with
  | nat=>exact natAtLevel 0
  | arr a b ih jh=>exact arrowAtLevel ih jh

theorem SimpleTyped.originalLevel {Γ t a} (h : SimpleTyped Γ t a) :
    LevelTyped 0 (Γ.map SimpleTy.original) t a.original := by
  induction h with
  | var lookup=>exact .var (by rw [List.getElem?_map,lookup];rfl) (SimpleTy.originalLevel _)
  | num=>exact .num
  | draw=>exact .draw
  | prim _ _ ih jh=>exact .prim ih jh
  | recur _ _ _ ihn ihz ihs=>exact .recur ihn ihz ihs
  | lam _ ih=>exact .lam (SimpleTy.originalLevel _) ih
  | app _ _ ih jh=>exact .app ih jh

#print axioms levelZeroSimple
#print axioms SimpleTyped.originalLevel
end ParameterFreeReaders.Buchholz.ID.Candidates
