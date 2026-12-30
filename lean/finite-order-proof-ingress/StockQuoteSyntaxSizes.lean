import SourceProofTransport.Source.StockGroundTarget
import GuardedSequent.Semantics.Guards

/-! Explicit constructor-count majorants for exact instantiation and
guard formulas; all bounds are computed from source or frozen syntax,
not proof material or term evaluation. Numeric field bits are separate. -/
namespace StockQuoteSyntaxSizes
open Z3Source RichGentzen

def units : E → Nat
  | .slot _ | .p _ _ | .zero | .bot => 1
  | .succ a | .abs _ a | .neg a | .all _ a => 1+units a
  | .add a b | .mul a b | .eq a b | .ap a b | .conj a b => 1+units a+units b

theorem positive (a : E) : 0 < units a := by
  cases a <;> simp [units] <;> omega

theorem up (a : E) (i : Nat) : units (a.up i) = units a := by
  induction a generalizing i <;> simp [E.up,units, *] <;> split <;> rfl

theorem plug (a w : E) (i : Nat) : units (E.plug w i a) ≤ units a * units w := by
  have h : 1 ≤ units w := Nat.succ_le_of_lt (positive w)
  induction a generalizing i with
  | slot j =>
    simp only [E.plug,units,Nat.one_mul]
    split
    · exact Nat.le_refl _
    · exact h
  | p s j | zero | bot => simpa [E.plug,units] using h
  | succ a ih | abs _ a ih | neg a ih | all _ a ih =>
    simp only [E.plug,units,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add h (ih _)
  | add a b ih jh | mul a b ih jh | eq a b ih jh | ap a b ih jh | conj a b ih jh =>
    simp only [E.plug,units,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add h (ih _)) (jh _)

theorem number (a : E) : units a.number = 49+units a := by
  simp only [E.number,E.invariant,E.induct,E.up2,E.iff,E.arr,units,up]
  omega

theorem equality (s : SortTy) (a b : E) :
    units (E.equality s a b) = 101+24*s.level+2*(units a+units b) := by
  induction s generalizing a b with
  | nat => simp only [E.equality,number,SortTy.level,units]; omega
  | set t ih =>
    simp only [E.equality,SortTy.level,E.arr,E.iff,E.up2,units,up]
    rw [show units (E.equality t (.slot 1) (.slot 0)) = 101+24*t.level+2*(1+1) from ih _ _]
    omega

theorem guard (s : SortTy) (a : E) :
    units (E.guard s a) ≤ 101+24*s.level+4*units a := by
  cases s with
  | nat => simp only [E.guard,number,SortTy.level]; omega
  | set t => simp only [E.guard,equality]; omega

end StockQuoteSyntaxSizes
