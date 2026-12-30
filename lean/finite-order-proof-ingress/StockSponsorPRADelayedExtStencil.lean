import SourceProofTransport.Sponsor.StockSponsorExtRefl

/-! Source-only named decomposition of the very same compiled Ext program.
Retains both ordinal checker fresh implementations and the actual compiled
Relation.solve descriptor, not an executable replacement. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static.ExtStencil
open RichGentzen (E Tree Br)
open Z3Source (SortTy)
open Relate (D Need)
open Provider (ext)

variable {X : Type} {u : X → Nat}
variable {l : X → Scope} {t : X → SortTy} {C : X → Br}

def emit (scope : Rep u l) (elem : Rep u t) (roof : Rep u C) :
    Rep u (fun a => ext (l a) (t a) (C a)) := by
  let s := elem.sortSet
  let j := s.level
  let raw := ((scope.Scope_bind s).Scope_bind s).Scope_expression elem.StockBucketTheoryKits_extCore
  let guard := s.E_guard (Rep.K 0).E_slot
  let rawY := guard.E_arr raw
  let rawX := guard.E_arr (j.E_all rawY)
  let xn := roof.RichGentzen_bound
  let x := j.E_p xn
  let yy := x.E_plug (Rep.K 1) rawY
  let gx := s.E_guard x
  let v := j.E_all yy
  let D := gx.StockPALeavesSymbolicThree_rightF v ((gx.E_arr v).Signed_neg.cons roof)
  let yn := D.RichGentzen_bound
  let y := j.E_p yn
  let gy := s.E_guard y
  let dg := elem.StockSealedRelationTermSelf_diagonal x y
  let eq := s.E_equality x y
  let core := dg.E_arr eq
  let F := gy.StockPALeavesSymbolicThree_rightF core ((gy.E_arr core).Signed_neg.cons D)
  let both := dg.StockPALeavesSymbolicThree_rightF eq F
  let child := Rep.Bool_false.Relate_solve s ((x.D_diag y).Need_mk Rep.Bool_false both)
  exact j.Tree_fresh rawX xn (gx.StockPALeavesSymbolicThree_impF v
    (j.Tree_fresh yy yn (gy.StockPALeavesSymbolicThree_impF core
      (dg.StockPALeavesSymbolicThree_impF eq child))))

theorem samePR (scope : Rep u l) (elem : Rep u t) (roof : Rep u C) :
    (emit scope elem roof).out.pr = (Rep.Provider_ext scope elem roof).out.pr := rfl

#print axioms samePR
end StockSponsor.Static.ExtStencil
