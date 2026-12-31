import ParameterFreeReadersCoding.OracleTaskLocal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND

theorem envBindArithNoReplace (s : Nat) (b : Bool) (ts : List NTerm) (e : NTerm)
    (acc : List NTerm) (oracle : Nat) (W : Formula) :
    (envBind (.arith s) b ts e acc).replace oracle W=envBind (.arith s) b ts e acc := by
  induction ts generalizing e acc W with
  | nil=>rfl
  | cons t ts ih=>
    cases b <;> simp only [envBind,Bool.false_eq_true,↓reduceIte,Formula.replace,ih]
    <;> rfl

theorem envArithNoReplace (s : Nat) (ts : List NTerm) (b : Bool) (e : NTerm)
    (oracle : Nat) (W : Formula) :
    envEvalOracle (.arith s ts b) oracle W e=envEval (.arith s ts b) e :=
  envBindArithNoReplace s b ts e [] oracle W

theorem envRowNoReplace (i oracle : Nat) (h : i≠oracle) (W : Formula) (t e : NTerm) (b : Bool) :
    envEvalOracle (.row i t b) oracle W e=envEval (.row i t b) e := by
  cases b <;> simp only [envEvalOracle,envEval,envBind,Bool.false_eq_true,↓reduceIte,Formula.replace,
    EnvLiteral.form,h] <;> rfl

#print axioms envArithNoReplace
#print axioms envRowNoReplace
end ParameterFreeReaders.Buchholz.ID.ND
