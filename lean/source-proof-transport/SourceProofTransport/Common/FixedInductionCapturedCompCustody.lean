import SourceProofTransport.Common.FixedInductionCapturedCompSigned

namespace Aperture.Tier.FixedInductionCapturedComp.Sponsor
open Aperture.Descent (Stream)

def roleIndex : Role → Nat
  | .openPkg => 0
  | .st => 1
  | .gdFirst => 2
  | .gdSecond => 3
  | .gdEq => 4
  | .cert => 5
  | .outPort => 6
  | .inCall => 7
  | .outCall => 8
  | .returned => 9

theorem roleIndex_right (j : Nat) (below : j < span) : roleIndex (which j) = j := by
  change j < 10 at below
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
    omega
  rcases casesJ with h | h | h | h | h | h | h | h | h | h <;> subst j <;> rfl

theorem determines_absolute_column (l q : Nat) :
    span * (atColumn l q).generation + roleIndex (atColumn l q).role = q := by
  unfold atColumn
  rw [roleIndex_right _ (Nat.mod_lt _ (by decide)),Nat.add_comm,Nat.mod_add_div]

theorem already_spent {g} {r : Ready g} {m} (a : Spent r m) :
    spend a.after m = none := by
  apply wrong_before_spend
  intro h
  have e : atColumn r.waiting.launch r.paid =
      atColumn a.after.waiting.launch a.after.paid := a.exact.symm.trans h
  have t := congrArg (fun k : RoleKey => span * k.generation + roleIndex k.role) e
  rw [determines_absolute_column,determines_absolute_column,a.increments] at t
  omega

theorem returned_view_needs_selection {g} {r : Ready g} {m}
    (a : Spent r m) (request : spend r m = some a) (role : m.role = .returned)
    (R : Source.PRel) (v : Source.Assignment) :
    View g R v m.generation ∧ spend a.after m = none := by
  have fromSelected : (spend r m).isSome = true := by rw [request]; rfl
  cases h : (spend r m).isSome with
  | false => simp [h] at fromSelected
  | true => exact ⟨(selected_signed_return a role R v).1,already_spent a⟩

def two : Option (List Nat × Nat × Bool × Bool × Bool) := do
  let g : Stream := fun _ => 2
  let q := book g 7
  let got ← receive q (key q)
  let f ← spend got.ready (next got.ready)
  let badRole := spend f.after {next f.after with role:=.cert}
  let badGen := spend f.after {next f.after with generation:=1}
  let (last, rows) ← drain 20 got.ready
  return (rows.filterMap (fun k => if k.role = .returned then some k.generation else none),
    last.rest,badRole.isNone,badGen.isNone,(spend f.after (next got.ready)).isNone)

theorem two_consumes_same_site_twice :
    two = some ([0,1],0,true,true,true) := by decide +kernel

#print axioms already_spent
#print axioms two_consumes_same_site_twice

end Aperture.Tier.FixedInductionCapturedComp.Sponsor
