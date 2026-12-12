import PACompare
/-! Evaluate a comparison without constructing any derivation or
formula. The arithmetic compiler and the direct scanner agree. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Powers
open Aperture.Bridge Coeff

def compiler : Nat → PR 2
  | 0 => Code.natLT
  | n+1 => Code.liftOrder (compiler n)

theorem compiled (n : Nat) : compiler n = program n := by
  induction n with
  | zero => rfl
  | succ _ l => exact congrArg Code.liftOrder l

def fast : Nat → Nat → Nat → Bool
  | 0, y, x => decide (y < x)
  | n+1, y, x =>
    (List.range x).any fun i =>
      atIndex y i < atIndex x i &&
      (List.range (x+y)).all fun j => !(fast n i j) || atIndex y j == atIndex x j

theorem fastOK (n y x : Nat) :
    fast n y x = true ↔ Code.Old (compiler n) y x := by
  induction n generalizing x y with
  | zero => exact decide_eq_true_iff.trans (Code.runNat y x).symm
  | succ n ih =>
    simp only [fast,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
    rw [compiler,Code.Old,Code.comparison]
    constructor
    · rintro ⟨i,_,d,l⟩
      refine ⟨i,d,fun j h => ?_⟩
      by_cases w : j<x+y
      · exact (l j w).resolve_left (by rw [(ih _ _).mpr h];decide)
      rw [Coeff.finite (by omega),Coeff.finite (by omega)]
    rintro ⟨i,d,l⟩
    refine ⟨i,?_,d,fun j _ => ?_⟩
    · by_cases p : i<x
      · exact p
      rw [Coeff.finite (Nat.le_of_not_lt p)] at d;omega
    cases v : fast n i j
    · exact .inl rfl
    · exact .inr (l j ((ih _ _).mp v))

theorem executed (n y x : Nat) :
    fast n y x = earlier n y x := by
  apply Bool.eq_iff_iff.mpr
  rw [fastOK,compiled,lookup]

theorem reads (n : Nat) (ρ : Env) :
    fast n (ρ 0) (ρ 1) = true ↔ (formula n).holds ρ := by
  rw [fastOK,compiled]; exact ((stage n).agree ρ).symm

-- At stage 1, code 3 is 2 while 2 is omega. At the next stage
-- singleton supports at those indices switch in turn.
theorem reversals :
    fast 0 2 3 = true ∧ fast 1 3 2 = true ∧
    fast 1 5 20 = true ∧ fast 2 20 5 = true := by decide +kernel

#eval (fast 0 2 3, fast 1 2 3, fast 1 5 20, fast 2 5 20)
#print axioms reads
#print axioms executed
#print axioms reversals
end Powers
end PALogic.Spec.PA.Unary.Fib
