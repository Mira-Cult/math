import PALogic.Syntax

/-! # First-order formula list connectives (legacy namespace) -/
set_option autoImplicit false

namespace PALogic.Spec.TraceEncoding
open PA
def disjList : List Form → Form
  | []      => .bot
  | [f]     => f
  | f :: fs => .or f (disjList fs)

def conjList : List Form → Form
  | []      => .top
  | [f]     => f
  | f :: fs => .and f (conjList fs)


end PALogic.Spec.TraceEncoding
