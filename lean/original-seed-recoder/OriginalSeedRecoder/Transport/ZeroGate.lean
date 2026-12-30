import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroCvt
import OriginalSeedRecoder.Transport.OmegaQuoteRun

/-! Literal PR tests for equality conversion and typed context slots. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open BoolCode (both either test lt le)
variable {M : Type} [Ops M] [Model M]

def atSlot (j g x : M) := both (lt j (width g)) (BoolCode.test (slot j g) x)
def orientedN (g x y f j a b : M) :=
  let xy := fun p q => both (BoolCode.test a p) (BoolCode.test b q)
  let subst := fun p q => xy (opened f p) (opened f q)
  either (xy (eqt x x) token)
    (either (xy (eqt (sn x) (sn y)) (eqt x y))
    (either (xy (eqt (sn x) (number Z)) bot)
    (either (subst (sum x (number Z)) x)
    (either (subst (sum x (sn y)) (sn (sum x y)))
    (either (subst (times x (number Z)) (number Z))
    (either (subst (times x (sn y)) (sum (times x y) x))
      (both (atSlot j g (eqt x y)) (subst x y))))))))

def numericN (d x : M) := numericTR.go x d
def castN (d g a b u : M) :=
  let x := F u
  let y := F (G u)
  let f := F (G (G u))
  let j := G (G (G u))
  both (numericN d x) (both (numericN d y)
    (either (orientedN g x y f j a b) (orientedN g x y f j b a)))

theorem atSlot_iff {j g x : M} : atSlot j g x = O ↔ At j g x := by
  simp only [atSlot,BoolCode.both_iff,BoolCode.lt_iff,BoolCode.test_iff,At,inBounds]
theorem orientedN_iff {g x y f j a b : M} :
    orientedN g x y f j a b = O ↔ oriented g x y f j a b := by
  simp only [orientedN,BoolCode.both_iff,BoolCode.test_iff,BoolCode.either_iff,
    atSlot_iff,oriented]
omit [Model M] in
theorem numericN_iff {d x : M} : numericN d x = O ↔ Numeric d x := Iff.rfl
theorem castN_iff {d g a b u : M} : castN d g a b u = O ↔ Cast d g a b u := by
  simp only [castN,BoolCode.both_iff,BoolCode.either_iff,numericN_iff,orientedN_iff,Cast]

declare_model_quote qZrowWidth for width [a]

declare_model_quote qZrowSlot for slot [a, b]

declare_model_quote qZrowCheck for atSlot [a, b, c]

declare_model_quote qZnumExpr for number [a]

declare_model_quote qZmark for data [a]

declare_model_quote qZraiseN for machine.shift [a, b, c] unfolding [Printer.shift, Printer.act]

declare_model_quote qZplugN for machine.plug [a, b, c] unfolding [Printer.plug, Printer.act]

declare_model_quote qZnormalOpen for opened [a, b]

declare_model_quote qZweakValue for wk [a] unfolding [wk, Printer.weaken]

declare_model_quote qZrowSlots for slots [a, b, c]

declare_model_quote qZrowWeak for weak [a]

declare_model_quote qZsmart for machine.smart [a, b, c] unfolding [Printer.smart, Printer.evalLit]

declare_model_quote qZlitOp for op static [n] [a, b] unfolding [op]

declare_model_quote qZsum for sum [a, b]

declare_model_quote qZtimes for times [a, b]

declare_model_quote qZsn for sn [a]

declare_model_quote qZeqt for eqt [a, b]

declare_model_quote qZbot for bot []

declare_model_quote qZtoken for token []

declare_model_quote qZorient for orientedN [a, b, c, d, e, f, g]

declare_model_quote qZnum for numericN [a, b]

declare_model_quote qZcast for castN [a, b, c, d, e]

declare_model_quote qZcvt for cvt [a, b, c, d]

declare_model_quote qZcastPlug for castPlug [a, b, c]

#print axioms qZcast
end Aperture.PRA.Finite.Expr
