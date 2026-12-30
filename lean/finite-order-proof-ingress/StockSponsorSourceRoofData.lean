import SourceProofTransport.Sponsor.StockSponsorRoster
import SourceProofTransport.Sponsor.StockSponsorStaticRows

set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceRoofStep
open Z3Source RichGentzen StockSponsor.Static
abbrev State := Pf × Ctx × Scope × Nat


def sort : Pf → Option SortTy
  | .allR s _ _ _ | .exL s _ _ _ => some s
  | _ => none

def after (z : State) : Scope × Nat :=
  match sort z.1 with
  | none => z.2.2
  | some s =>
    let (l,n) := z.2.2
    (l.hold s (.p s.level n),n+1)


end StockSponsorSourceRoofStep





