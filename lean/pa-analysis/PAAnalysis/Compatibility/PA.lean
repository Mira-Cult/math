import PALogic.Syntax
import PALogic.Hilbert
import PALogic.FormulaLists

/-! Compatibility namespace for the former standalone beeper calculus.
All source constructors and derivability now refer to PALogic's definitions. -/
set_option autoImplicit false
namespace BeeperPA.Spec
namespace PA

-- Compatibility names: the actual source calculus now has one owner.
export PALogic.Spec.PA (Term Env Form SafeSubst SentenceTrue inductionAx Derives)
namespace Term
export PALogic.Spec.PA.Term (var zero succ add mul num vars subst eval)
end Term
namespace Env
export PALogic.Spec.PA.Env (update)
end Env
namespace Form
export PALogic.Spec.PA.Form (eq lt imp neg all bot top or and iff ex le bAll bEx freeVars subst holds)
end Form
namespace Derives
export PALogic.Spec.PA.Derives (mp gen k1 k2 k3 allDist allVacuous allElim eqRefl eqSubst
  pa1 pa2 pa3 pa4 pa5 pa6 ltZero ltSucc ind)
end Derives

end PA

namespace TraceEncoding
export PALogic.Spec.TraceEncoding (conjList disjList)
end TraceEncoding
end BeeperPA.Spec
