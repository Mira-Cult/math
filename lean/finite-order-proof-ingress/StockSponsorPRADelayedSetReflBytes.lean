import StockSponsorPRARelateCode
import SourceProofTransport.Sponsor.StockSponsorReflProvider

/-! The genuine higher EqRefl numeric provider selects the historical
legacy READ on the exact translated source endpoint/roof. This lemma
leaves the actual nominal term renderer as the already-present field
of the provider, so it has no source/parser rerouting dependency. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.SetRefl
open Aperture.PRA
open StockSponsor.Static (Rep period tick)
open StockSponsor.PRA.RelateCodeModel (solve_eval rawAsk)
open Z3Source (Ctx SortTy Tm)
open RichGentzen (Br E)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def readNeed (x C : M) := pairN (node2M 0 x x) (pairN Z C)
def readKey (s x C : M) := rawAsk s O (readNeed x C)

theorem selected_higher {X : Type} {u : X → Nat}
    {f : X → List (SortTy × E)} {c : X → Ctx} {s : X → SortTy} {t : X → Tm} {C : X → Br}
    (a : Rep u f) (z : Rep u c) (g : Rep u s) (h : Rep u t) (D : Rep u C)
    (w r : M) (hs : at1 g.out.pr w = S r) :
    at1 (Rep.Provider_refl a z g h D).out.pr w =
      at1 (Rep.Provider_highRefl a g.Static_below h D).out.pr w := by
  let nat := Rep.sortNat (u:=u)
  let lo := a.Provider_lowRefl z h.Port_digit D
  let hi := a.Provider_highRefl g.Static_below h D
  change at1 (g.out.pick nat.out lo.out hi.out).pr w = at1 hi.out.pr w
  have nat0 : at1 nat.out.pr w = Z := by
    simp only [nat,Rep.sortNat,Calc_K_M,lit_zero]
  rw [Calc_pick_M,nat0,hs,ite_eq_right (Equations.nz _)]

theorem below_val {X : Type} {u : X → Nat} {s : X → SortTy}
    (g : Rep u s) (w r : M) (hs : at1 g.out.pr w = S r) :
    at1 g.Static_below.sortSet.out.pr w = S r := by
  unfold Rep.sortSet Rep.Static_below
  rw [Calc_succ_M,Calc_change_M,Calc_minus_M,Calc_K_M,lit_one,hs]
  change S (S r ⊖ₚ S Z) = S r
  rw [subSS,subZ]

theorem read_need_eval {X : Type} {u : X → Nat} {a : X → E} {C : X → Br}
    (h : Rep u a) (D : Rep u C) (w : M) :
    at1 ((h.D_read h).Need_mk (Rep.fixed false) D).out.pr w =
      readNeed (at1 h.out.pr w) (at1 D.out.pr w) := by
  unfold Rep.Need_mk Rep.D_read Rep.fixed readNeed
  rw [Rep_pair_M,Rep_pair_M,args2_M,Calc_K_M,show Static.code false = 0 from rfl,lit_zero]

theorem higher_value_rep {X : Type} {u : X → Nat}
    {f : X → List (SortTy × E)} {s : X → SortTy} {t : X → Tm} {C : X → Br}
    (a : Rep u f) (g : Rep u s) (h : Rep u t) (D : Rep u C)
    (w r : M) (hs : at1 g.out.pr w = S r) :
    let x := at1 (a.Scope_term h).out.pr w
    let F := at1 D.out.pr w
    let k := readKey (S r) x F
    let fuel := ReadLinear.askLimit (S r) (node2M 0 x x)
    at1 (Rep.Provider_highRefl a g.Static_below h D).out.pr w =
      G (run (tick Static.Relate.clauses.entry Static.Relate.clauses.turn)
        (at1 (period Static.Relate.clauses.bound) (S fuel))
        (launchM Static.Relate.clauses.entry k Z)) := by
  intro x C' k fuel
  let z := a.Scope_term h
  let need := (z.D_read z).Need_mk (Rep.fixed false) D
  let p := g.Static_below.sortSet
  change at1 ((Rep.fixed true).Relate_solve p need).out.pr w = _
  have hlevel : at1 p.out.pr w = S r := below_val g w r hs
  have hneed : at1 need.out.pr w = readNeed x C' := read_need_eval z D w
  rw [solve_eval,hlevel,hneed,Rep.fixed,Calc_K_M,show Static.code true = 1 from rfl,lit_one]
  change _ = _
  unfold k readKey fuel readNeed
  rw [fstPair]

#print axioms selected_higher
#print axioms below_val
#print axioms read_need_eval
#print axioms higher_value_rep
end StockSponsor.PRA.Delayed.SetRefl
