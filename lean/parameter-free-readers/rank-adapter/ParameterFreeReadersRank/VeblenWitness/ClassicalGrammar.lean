import ParameterFreeReadersRank.VeblenWitness.OrdinalReadout

namespace ParameterFreeReaders.VeblenWitness.Classical
open Ordinal Aperture ParameterFreeReaders.Stream
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
open Aperture.Tree (ordinalRank)

/-- A closed finite source grammar, with three nested restrictions.
There are no proof codes, arbitrary programs or query histories in its syntax. -/
inductive Expression where
  | zero
  | succ (t : Expression)
  | add (t u : Expression)
  | omegaNat (n : Nat)
  | exp (t : Expression)
  | veblen (t u : Expression)
  deriving DecidableEq

/-- Intrinsic ordinary ordinal denotation, independent of the compiler. -/
def Expression.value : Expression→Ordinal.{0}
  | .zero=>0
  | .succ t=>t.value+1
  | .add t u=>t.value+u.value
  | .omegaNat n=>ω^(n:Ordinal)
  | .exp t=>ω^t.value
  | .veblen t u=>Ordinal.veblen t.value u.value

def natPowerTree : Nat → Expr [] O
  | 0=>Expr.app succTree zeroTree
  | n+1=>Expr.app timesOmegaTree (natPowerTree n)

def natPowerShape : Nat→OShape
  | 0=>.succ .zero
  | n+1=>timesShape (natPowerShape n)

def Expression.tree : Expression → Expr [] O
  | .zero=>zeroTree
  | .succ t=>Expr.app succTree t.tree
  | .add t u=>Expr.app (Expr.app addTree t.tree) u.tree
  | .omegaNat n=>natPowerTree n
  | .exp t=>Expr.app expTree t.tree
  | .veblen t u=>Expr.app (Expr.app veblenTree t.tree) u.tree

def Expression.shape : Expression→OShape
  | .zero=>.zero
  | .succ t=>.succ t.shape
  | .add t u=>addShape t.shape u.shape
  | .omegaNat n=>natPowerShape n
  | .exp t=>expShape t.shape
  | .veblen t u=>veblenShape t.shape u.shape

def Expression.program (t : Expression) : Expr [] N := Expr.app observeTree t.tree

theorem Expression.accessible (t : Expression) :
    Acc (Step recurringOp) (.eval t.program.term [] .done) :=
  closedReader_accessible t.program.typed.typed recurringOp

theorem natPowerRep (n : Nat) (e : List Value) :
    ∃ v, Quiet (natPowerTree n).term e v ∧ Represents (natPowerShape n) v := by
  induction n with
  | zero =>
    obtain ⟨u,hu,hur⟩ := succFn e .zero _ (zeroRep e)
    exact ⟨u,Quiet.app (succCtorEval e) (zeroEval e) hu,hur⟩
  | succ n ih =>
    obtain ⟨v,hv,hvr⟩ := ih
    obtain ⟨u,hu,hur⟩ := timesFn e _ v hvr
    exact ⟨u,Quiet.app (timesEval e) hv hu,hur⟩

theorem Expression.rep (t : Expression) (e : List Value) :
    ∃ v, Quiet t.tree.term e v ∧ Represents t.shape v := by
  induction t with
  | zero=> exact ⟨_,zeroEval e,zeroRep e⟩
  | succ t ih=>
    obtain ⟨v,hv,hvr⟩ := ih
    obtain ⟨u,hu,hur⟩ := succFn e _ v hvr
    exact ⟨u,Quiet.app (succCtorEval e) hv hu,hur⟩
  | add t u iht ihu=>
    obtain ⟨a,ha,har⟩ := iht
    obtain ⟨b,hb,hbr⟩ := ihu
    obtain ⟨f,hf,hfr⟩ := addFn e _ a har
    obtain ⟨w,hw,hwr⟩ := hfr _ b hbr
    exact ⟨w,Quiet.app (Quiet.app (addEval e) ha hf) hb hw,hwr⟩
  | omegaNat n=> exact natPowerRep n e
  | exp t ih=>
    obtain ⟨v,hv,hvr⟩ := ih
    obtain ⟨u,hu,hur⟩ := expFn e _ v hvr
    exact ⟨u,Quiet.app (expEval e) hv hu,hur⟩
  | veblen t u iht ihu=>
    obtain ⟨a,ha,har⟩ := iht
    obtain ⟨b,hb,hbr⟩ := ihu
    obtain ⟨f,hf,hfr⟩ := veblenFn e _ a har
    obtain ⟨w,hw,hwr⟩ := hfr _ b hbr
    exact ⟨w,Quiet.app (Quiet.app (veblenEval e) ha hf) hb hw,hwr⟩

theorem natPowerVal (n : Nat) : Val (natPowerShape n) (ω^(n:Ordinal)) := by
  induction n with
  | zero => rw [natPowerShape,Nat.cast_zero,opow_zero]; simpa using Val.succ Val.zero
  | succ n ih =>
    rw [Nat.cast_succ,opow_add_one]
    exact valTimes ih (opow_pos _ omega0_pos)

theorem Expression.val (t : Expression) : Val t.shape t.value := by
  induction t with
  | zero=>exact Val.zero
  | succ t ih=>exact Val.succ ih
  | add t u iht ihu=>exact valAdd iht ihu
  | omegaNat n=>exact natPowerVal n
  | exp t ih=>exact valExp ih
  | veblen t u iht ihu=>exact valVeblen iht _ _ ihu

theorem Expression.eval (t : Expression) (g : Nat→Nat) (q : Nat) :
    Eval recurringOp g t.program.term [] q (.num 0) (t.shape.endIndex g q) := by
  obtain ⟨v,hv,hvr⟩ := t.rep []
  exact Eval.app ((observeExact ▸ Quiet.lam _ _) g q) (hv g q) (observeApply hvr [] g q)

theorem Expression.actualTree (t : Expression) :
    actualQueryTree recurringOp t.accessible = t.shape.queryTree := by
  apply queryTreeExt
  intro g
  have h := Trace.queryTreeEnd (evalTrace (t.eval g 0) .done) t.accessible
  rw [queryTreeDone] at h
  change treeEnd (actualQueryTree recurringOp t.accessible) g 0 = t.shape.endIndex g 0 at h
  rw [←abstractEnd t.shape,treeEndCount,treeEndCount] at h
  simpa using h

/-- Exact actual execution rank for every finite term of the grammar. -/
theorem Expression.actualRank (t : Expression) :
    ordinalRank (actualQueryTree recurringOp t.accessible)=t.value := by
  rw [t.actualTree]
  exact valRank t.val

inductive Fragment where
  | ground | epsilon | gamma
  deriving DecidableEq

def Fragment.bound : Fragment→Ordinal.{0}
  | .ground=>ω^ω
  | .epsilon=>ε₀
  | .gamma=>Γ₀

inductive Admitted (m : Fragment) : Expression→Prop
  | zero : Admitted m .zero
  | succ {t} : Admitted m t → Admitted m (.succ t)
  | add {t u} : Admitted m t → Admitted m u → Admitted m (.add t u)
  | omegaNat (n : Nat) : Admitted m (.omegaNat n)
  | exp {t} : m≠.ground → Admitted m t → Admitted m (.exp t)
  | veblen {t u} : m=.gamma → Admitted m t → Admitted m u → Admitted m (.veblen t u)

theorem gammaFixed {a : Ordinal.{0}} (ha : a<Γ₀) : veblen a Γ₀=Γ₀ := by
  calc
    _ = veblen a (veblen Γ₀ 0) := by rw [veblen_gamma_zero]
    _ = veblen Γ₀ 0 := veblen_veblen_of_lt ha _
    _ = _ := veblen_gamma_zero 0

theorem gammaPow : ω^(Γ₀:Ordinal.{0})=Γ₀ := by
  simpa only [veblen_zero_apply] using gammaFixed (a:=0) gamma_pos

theorem groundBoundLtEpsilon : ω^ω<ε₀ := by
  have h := (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)
  rwa [omega0_opow_epsilon] at h

theorem groundBoundLE (m : Fragment) : ω^ω≤m.bound := by
  cases m with
  | ground=>exact le_rfl
  | epsilon=>exact groundBoundLtEpsilon.le
  | gamma=>exact groundBoundLtEpsilon.le.trans (epsilon_zero_lt_gamma 0).le

theorem boundOne (m : Fragment) : 1<m.bound := by
  have h : (1:Ordinal.{0})<ω^ω := by
    have := (isNormal_opow one_lt_omega0).strictMono
      (show (0:Ordinal.{0})<ω from omega0_pos)
    rwa [opow_zero] at this
  exact h.trans_le (groundBoundLE m)

theorem boundAdd (m : Fragment) : IsPrincipal (·+·) m.bound := by
  cases m with
  | ground=>exact isPrincipal_add_omega0_opow ω
  | epsilon=>
    change IsPrincipal (·+·) ε₀
    simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow ε₀
  | gamma=>
    change IsPrincipal (·+·) Γ₀
    have h := isPrincipal_add_omega0_opow (Γ₀:Ordinal.{0})
    rwa [gammaPow] at h

theorem Admitted.upper {m : Fragment} {t : Expression} (h : Admitted m t) :
    t.value<m.bound := by
  induction h with
  | zero=>exact zero_lt_one.trans (boundOne m)
  | succ ht ih=> exact boundAdd m ih (boundOne m)
  | add ht hu it iu=> exact boundAdd m it iu
  | omegaNat n=>
    exact ((isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 n)).trans_le (groundBoundLE m)
  | exp hm ht ih=>
    cases m with
    | ground=> contradiction
    | epsilon=>
      have he := (isNormal_opow one_lt_omega0).strictMono ih
      change _ < ω^ε₀ at he
      simpa [Expression.value,Fragment.bound,omega0_opow_epsilon] using he
    | gamma=>
      have he := (isNormal_opow one_lt_omega0).strictMono ih
      change _ < ω^Γ₀ at he
      simpa [Expression.value,Fragment.bound,gammaPow] using he
  | @veblen t u hm ht hu it iu=>
    subst m
    change Ordinal.veblen t.value u.value < (Γ₀:Ordinal.{0})
    have he := (isNormal_veblen t.value).strictMono iu
    change Ordinal.veblen t.value u.value < Ordinal.veblen t.value (Γ₀:Ordinal.{0}) at he
    rwa [gammaFixed it] at he

def epsilonTerm : Nat→Expression
  | 0=>.zero
  | n+1=>.exp (epsilonTerm n)
def gammaTerm : Nat→Expression
  | 0=>.zero
  | n+1=>.veblen (gammaTerm n) .zero

theorem epsilonTermAdmitted (n : Nat) : Admitted .epsilon (epsilonTerm n) := by
  induction n with
  | zero=>exact .zero
  | succ n ih=>exact .exp (by decide) ih
theorem gammaTermAdmitted (n : Nat) : Admitted .gamma (gammaTerm n) := by
  induction n with
  | zero=>exact .zero
  | succ n ih=>exact .veblen rfl ih .zero

theorem epsilonTermValue (n : Nat) :
    (epsilonTerm n).value = (fun a => ω^a)^[n] (0:Ordinal.{0}) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ω^(epsilonTerm n).value = _
    rw [ih]

theorem gammaTermValue (n : Nat) :
    (gammaTerm n).value = (fun a => veblen a 0)^[n] (0:Ordinal.{0}) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change veblen (gammaTerm n).value 0 = _
    rw [ih]

/-- The explicit cofinal words, with no source proof or ordinal query. -/
def benchmark (m : Fragment) (n : Nat) : Expression :=
  match m with
  | .ground => .omegaNat n
  | .epsilon => epsilonTerm n
  | .gamma => gammaTerm n

theorem benchmarkAdmitted (m : Fragment) (n : Nat) : Admitted m (benchmark m n) := by
  cases m with
  | ground=>exact .omegaNat n
  | epsilon=>exact epsilonTermAdmitted n
  | gamma=>exact gammaTermAdmitted n

theorem benchmarkSup (m : Fragment) :
    (⨆ n, (benchmark m n).value)=m.bound := by
  cases m with
  | ground=>
    change (⨆ n : Nat, ω^(n:Ordinal))=ω ^ ω
    calc
      _ = ω^(⨆ n : Nat,(n:Ordinal.{0})) := (continuousNat (isNormal_opow one_lt_omega0) _).symm
      _ = _ := by rw [iSup_natCast]
  | epsilon=>
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact (benchmarkAdmitted .epsilon n).upper.le
    · by_contra! h
      obtain ⟨n,hn⟩ := lt_epsilon_zero.mp h
      have he := Ordinal.le_iSup (fun n=>(benchmark .epsilon n).value) n
      rw [show (benchmark .epsilon n).value=(epsilonTerm n).value from rfl,
        epsilonTermValue] at he
      exact (not_lt_of_ge he) hn
  | gamma=>
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact (benchmarkAdmitted .gamma n).upper.le
    · by_contra! h
      obtain ⟨n,hn⟩ := lt_gamma_zero.mp h
      have he := Ordinal.le_iSup (fun n=>(benchmark .gamma n).value) n
      rw [show (benchmark .gamma n).value=(gammaTerm n).value from rfl,
        gammaTermValue] at he
      exact (not_lt_of_ge he) hn

/-- All three classical benchmarks calibrate the exact actual query ranks
of their finite closed source sublanguage. This is not an upper bound on
the full typed reader grammar or all physical board histories. -/
theorem exactBenchmark (m : Fragment) :
    (⨆ t : {t : Expression // Admitted m t},
      ordinalRank (actualQueryTree recurringOp t.val.accessible)) = m.bound := by
  simp only [Expression.actualRank]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro t
    exact t.property.upper.le
  · rw [← benchmarkSup m]
    apply Ordinal.iSup_le
    intro n
    exact Ordinal.le_iSup (fun t : {t : Expression // Admitted m t} => t.val.value)
      ⟨benchmark m n,benchmarkAdmitted m n⟩

#print axioms Expression.actualRank
#print axioms Admitted.upper
#print axioms exactBenchmark
end
end ParameterFreeReaders.VeblenWitness.Classical
