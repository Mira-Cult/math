import SourceProofTransport.Source.StockSealedRelation

/-! Private unrun independent material leaf for actual Stock Ext.
The .nat instance uses the Nat Number-only pointwise guard. -/
namespace StockExtSymbolic
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF rightF)
open StockSealedRelation (Desc Request solve)

def body (elem : SortTy) : Fm :=
  .imp
    (.all elem (.iff (.mem elem (Tm.var0 elem) (.setVar elem 1))
                     (.mem elem (Tm.var0 elem) (.setVar elem 0))))
    (.eq (.set elem) (.setVar elem 1) (.setVar elem 0))

/-- At the exact inferred negative Ext root, first choose both guarded
eigen names, then seal the single higher-relation challenge (three named
local source apertures, no child Stock derivation). -/
def make (k : Nat) (elem : SortTy) (C : Br) : Option Tree := do
  let s := SortTy.set elem
  let j := s.level
  let raw := form (enter (enter names s) s) (body elem)
  let rawY := E.arr (E.guard s (.slot 0)) raw
  let bx := E.arr (E.guard s (.slot 0)) (.all j rawY)
  let xn := bound C
  let x := E.p j xn
  let yy := E.plug x 1 rawY
  let gx := E.guard s x
  let v := E.all j yy
  let D := rightF gx v (neg (E.arr gx v) :: C)
  let yn := bound D
  let y := E.p j yn
  let gy := E.guard s y
  let dg := StockSealedRelation.diagonal elem x y
  let e := E.equality s x y
  let ie := E.arr dg e
  let F := rightF gy ie (neg (E.arr gy ie) :: D)
  let F' := rightF dg e F
  let r : Request := ⟨s,.relation,.diagonal x y 10 1,F',0⟩
  let p ← solve k r
  let out := Tree.fresh j bx xn
    (impF gx v (.fresh j yy yn (impF gy ie (impF dg e p))))
  if out.audit k C then some out else none

namespace Smoke

def c : Ctx := Ctx.empty 2
def q : Seq := ⟨[],[extFormula .nat]⟩
def C : Br := translate c q
#guard infer c (.ext .nat) == some q
#guard (make c.length .nat C).isSome
#guard !(make c.length .nat []).isSome

end Smoke
end StockExtSymbolic
