import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRelation
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPrenex
import ParameterFreeReadersCoding.EnvEvalOracleQuantifiers
import PRALogic.ModelAutomation.PackedRows

/-! Exact readback of the actual packed-environment formula translation
in the ordinary ID term model, including an arbitrary interpretation of
one distinguished row. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows UniformHenkin
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressPackedEnv : Ops M := modelOps parity s
local instance instModelOpenProgressPackedEnv : Aperture.PRA.Model M := modelPRA parity s

/-- Exact semantic environment of the existing PR lookup code. -/
def decodedEnv (w : M) : Nat→M := fun i=>slot (lit i) w

theorem decodeGraph (w : M) (i : Nat) :
    at2 ND.pathLookupPR w (lit i)=decodedEnv parity s w i := by
  unfold at2 ND.pathLookupPR decodedEnv slot drop Packed.run
  simp only [headE,twoE,Equations.proj,push,Fin.cases_zero]
  rfl

theorem packedCons (a w : M) : at2 Candidates.envConsPR a w=consN a w := by
  unfold at2 Candidates.envConsPR
  rw [incE,pairE,Equations.proj,Equations.proj]
  rfl

theorem decodedCons (a w : M) :
    decodedEnv parity s (at2 Candidates.envConsPR a w)=
      Seed.bindEnv a (decodedEnv parity s w) := by
  funext i
  rw [packedCons]
  cases i with
  | zero => exact slotZ a w
  | succ n => exact slotS (lit n) a w

theorem graphSuccessor (x : M) : S x=s.successor ES HE x :=
  modelSucc parity s (push x Fin.elim0)

theorem numeralTerm (n : Nat) : (lit n : M)=s.termValue ES HE (.num n) (fun _=>s.zero ES HE) := by
  induction n with
  | zero => exact modelZero parity s Fin.elim0
  | succ n ih =>
    unfold lit
    rw [ih,graphSuccessor]
    exact (s.termValueSucc ES HE (fun _=>s.zero ES HE) (.num n)).symm

theorem numeralTermAny (n : Nat) (ρ : Nat→M) :
    (lit n : M)=s.termValue ES HE (.num n) ρ := by
  rw [s.termValueNum]
  exact (numeralTerm parity s n).trans (s.termValueNum ES HE (fun _=>s.zero ES HE) n)

def bumpValue (x : M) : Nat→M
  | 0 => x
  | k+1 => S (bumpValue x k)

theorem bumpPRA (k : Nat) (p : PR 1) (w : M) :
    at1 (ND.bumpPR k p) w=bumpValue parity s (at1 p w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change at1 (inc (ND.bumpPR k p)) w=_
    unfold at1 at *
    rw [incE,ih]
    rfl

theorem termValueAdd (t : NTerm) (k : Nat) (ρ : Nat→M) :
    s.termValue ES HE (t.add k) ρ=bumpValue parity s (s.termValue ES HE t ρ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : t.add (k+1)=(t.add k).succ := by rw [NTerm.succ,NTerm.add_assoc]
    rw [e,s.termValueSucc,ih,←graphSuccessor parity s]
    rfl

theorem envTermVar (i : Nat) (w : M) :
    at1 (ND.envTermPR (.var i)) w=s.termValue ES HE (.var i) (decodedEnv parity s w) := by
  unfold ND.envTermPR at1
  rw [twoE,Equations.proj,constE]
  change at2 ND.pathLookupPR w (lit i)=_
  rw [decodeGraph,s.termValueVar]

/-- Read the original literal numerical term, not a host replacement
for the packed runtime. -/
theorem envTermValue (t : NTerm) (w : M) :
    at1 (ND.envTermPR t) w=s.termValue ES HE t (decodedEnv parity s w) := by
  cases t with
  | num n =>
    unfold at1 ND.envTermPR
    rw [constE]
    exact numeralTermAny parity s n _
  | var i => exact envTermVar parity s i w
  | shifted i k =>
    change at1 (ND.bumpPR (k+1) (ND.envTermPR (.var i))) w=
      s.termValue ES HE ((NTerm.var i).add (k+1)) (decodedEnv parity s w)
    rw [bumpPRA,envTermVar,termValueAdd]

theorem shiftTermValue (t : NTerm) (x : M) (ρ : Nat→M) :
    s.termValue ES HE (t.rename Nat.succ) (Seed.bindEnv x ρ)=s.termValue ES HE t ρ := by
  rw [s.termValueRename]
  rfl

def interpretedLiteral (i : Nat) (X : M→Prop) (l : ND.EnvLiteral) (b : Bool) (vs : List M) : Prop :=
  match l with
  | .arith sym => if b then s.arithRel ES HE sym vs else ¬s.arithRel ES HE sym vs
  | .row j => let P := if j=i then X else s.rowRel ES HE j
              if b then P (vs.headD (s.zero ES HE)) else ¬P (vs.headD (s.zero ES HE))

theorem literalTermRead (i : Nat) (X : M→Prop) (l : ND.EnvLiteral) (b : Bool)
    (args : List NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (l.form b args) ρ ↔ interpretedLiteral parity s i X l b
      (args.map (fun t=>s.termValue ES HE t ρ)) := by
  cases l with
  | arith => rfl
  | row j =>
    cases args with
    | nil =>
      simp only [ND.EnvLiteral.form,Seed.evalWith,interpretedLiteral,List.map_nil,List.headD_nil,s.termValueNum]
      rfl
    | cons => rfl

theorem envBindRead (i : Nat) (X : M→Prop) (l : ND.EnvLiteral) (b : Bool)
    (ts : List NTerm) (e : NTerm) (acc : List NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (ND.envBind l b ts e acc) ρ ↔ interpretedLiteral parity s i X l b
      (acc.map (fun t=>s.termValue ES HE t ρ) ++
       ts.map (fun t=>s.termValue ES HE t (decodedEnv parity s (s.termValue ES HE e ρ)))) := by
  induction ts generalizing e acc ρ with
  | nil =>
    simpa only [ND.envBind,List.map_nil,List.append_nil] using literalTermRead parity s i X l b acc ρ
  | cons t ts ih =>
    let w : M := s.termValue ES HE e ρ
    let z : M := s.termValue ES HE t (decodedEnv parity s w)
    let vs := acc.map (fun t=>s.termValue ES HE t ρ)
    let ws := ts.map (fun t=>s.termValue ES HE t (decodedEnv parity s w))
    have hg (y : M) : s.evalWith ES HE i X (graphBody (ND.envTermPR t) [e]) (Seed.bindEnv y ρ) ↔ y=z := by
      unfold graphBody
      have hv : ([e].map (NTerm.rename Nat.succ)).map (fun t=>s.termValue ES HE t (Seed.bindEnv y ρ)) =
          List.ofFn (push w Fin.elim0) := by
        simp only [List.map_cons,List.map_nil,shiftTermValue parity s,List.ofFn_succ,List.ofFn_zero, push,Fin.cases_zero]
        rfl
      rw [evalWithGraph parity s i X _ _ _ _ _ hv,s.termValueVar]
      change y=at1 (ND.envTermPR t) w ↔ y=z
      rw [envTermValue parity s]
    have hn (y : M) : s.evalWith ES HE i X (graphBody (ND.envTermPR t) [e]).neg (Seed.bindEnv y ρ) ↔ y≠z := by
      change ¬s.evalWith ES HE i X (graphBody (ND.envTermPR t) [e]) (Seed.bindEnv y ρ) ↔ _
      exact not_congr (hg y)
    have hr (y : M) : s.evalWith ES HE i X (ND.envBind l b ts (e.rename Nat.succ)
          (acc.map (NTerm.rename Nat.succ)++[.var 0])) (Seed.bindEnv y ρ) ↔
        interpretedLiteral parity s i X l b (vs++y::ws) := by
      rw [ih,shiftTermValue parity s]
      simp only [List.map_append,List.map_map,Function.comp_def,shiftTermValue parity s,
        List.map_cons,List.map_nil,s.termValueVar,List.append_assoc]
      rfl
    cases b with
    | true =>
      change (∃ y, s.evalWith ES HE i X (graphBody (ND.envTermPR t) [e]) (Seed.bindEnv y ρ) ∧
        s.evalWith ES HE i X (ND.envBind l true ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0])) (Seed.bindEnv y ρ)) ↔
        interpretedLiteral parity s i X l true (vs++z::ws)
      constructor
      · rintro ⟨y,hy,h⟩
        rw [(hg y).mp hy] at *
        exact (hr z).mp h
      · intro h
        exact ⟨z,(hg z).mpr rfl,(hr z).mpr h⟩
    | false =>
      change (∀ y, s.evalWith ES HE i X (graphBody (ND.envTermPR t) [e]).neg (Seed.bindEnv y ρ) ∨
        s.evalWith ES HE i X (ND.envBind l false ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0])) (Seed.bindEnv y ρ)) ↔
        interpretedLiteral parity s i X l false (vs++z::ws)
      constructor
      · intro h
        rcases h z with h|h
        · exact False.elim ((hn z).mp h rfl)
        · exact (hr z).mp h
      · intro h y
        by_cases he : y=z
        · subst y
          exact Or.inr ((hr z).mpr h)
        · exact Or.inl ((hn y).mpr he)

theorem envExtensionGraph (i : Nat) (X : M→Prop) (e : NTerm) (ρ : Nat→M) (x y : M) :
    s.evalWith ES HE i X (graphAtom Candidates.envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0))
      (Seed.bindEnv y (Seed.bindEnv x ρ)) ↔ y=at2 Candidates.envConsPR x (s.termValue ES HE e ρ : M) := by
  have hv : ([NTerm.var 1,(e.rename Nat.succ).rename Nat.succ]).map
      (fun t=>s.termValue ES HE t (Seed.bindEnv y (Seed.bindEnv x ρ))) =
      List.ofFn (push x (push (s.termValue ES HE e ρ : M) Fin.elim0)) := by
    simp only [List.map_cons,List.map_nil,s.termValueVar,shiftTermValue parity s,
      List.ofFn_succ,List.ofFn_zero,push,Fin.cases_zero,Fin.cases_succ]
    rfl
  rw [evalWithGraph parity s i X _ _ _ _ _ hv,s.termValueVar]
  rfl

theorem envEvalWithRead (i : Nat) (X : M→Prop) (a : Formula) (e : NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (ND.envEval a e) ρ ↔
      s.evalWith ES HE i X a (decodedEnv parity s (s.termValue ES HE e ρ)) := by
  induction a generalizing e ρ with
  | arith sym args b =>
    rw [ND.envEval,envBindRead parity s]
    exact (literalTermRead parity s i X (.arith sym) b args _).symm
  | row j t b =>
    rw [ND.envEval,envBindRead parity s]
    exact (literalTermRead parity s i X (.row j) b [t] _).symm
  | conj a b ia ib => simp only [ND.envEval,Seed.evalWith,ia,ib]
  | disj a b ia ib => simp only [ND.envEval,Seed.evalWith,ia,ib]
  | all a ih =>
    let w : M := s.termValue ES HE e ρ
    change (∀ x y, s.evalWith ES HE i X
      (graphAtom Candidates.envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)).neg
        (Seed.bindEnv y (Seed.bindEnv x ρ)) ∨
      s.evalWith ES HE i X (ND.envEval a (.var 0)) (Seed.bindEnv y (Seed.bindEnv x ρ))) ↔
      (∀ x,s.evalWith ES HE i X a (Seed.bindEnv x (decodedEnv parity s w)))
    have hp (x y : M) : s.evalWith ES HE i X
      (graphAtom Candidates.envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)).neg
      (Seed.bindEnv y (Seed.bindEnv x ρ)) ↔ y≠at2 Candidates.envConsPR x w := by
      rw [evalWithNeg parity s]
      exact not_congr (envExtensionGraph parity s i X e ρ x y)
    have hr (x y : M) : s.evalWith ES HE i X (ND.envEval a (.var 0))
        (Seed.bindEnv y (Seed.bindEnv x ρ)) ↔ s.evalWith ES HE i X a (decodedEnv parity s y) := by
      rw [ih,s.termValueVar]
      rfl
    constructor
    · intro h x
      let y : M := at2 Candidates.envConsPR x w
      rw [←decodedCons parity s x w]
      rcases h x y with h|h
      · exact False.elim ((hp x y).mp h rfl)
      · exact (hr x y).mp h
    · intro h x y
      let z : M := at2 Candidates.envConsPR x w
      by_cases he : y=z
      · apply Or.inr
        apply (hr x y).mpr
        rw [he]
        change s.evalWith ES HE i X a (decodedEnv parity s (at2 Candidates.envConsPR x w))
        rw [decodedCons parity s]
        exact h x
      · exact Or.inl ((hp x y).mpr he)
  | ex a ih =>
    let w : M := s.termValue ES HE e ρ
    change (∃ x y, s.evalWith ES HE i X
      (graphAtom Candidates.envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0))
        (Seed.bindEnv y (Seed.bindEnv x ρ)) ∧
      s.evalWith ES HE i X (ND.envEval a (.var 0)) (Seed.bindEnv y (Seed.bindEnv x ρ))) ↔
      (∃ x,s.evalWith ES HE i X a (Seed.bindEnv x (decodedEnv parity s w)))
    have hr (x y : M) : s.evalWith ES HE i X (ND.envEval a (.var 0))
        (Seed.bindEnv y (Seed.bindEnv x ρ)) ↔ s.evalWith ES HE i X a (decodedEnv parity s y) := by
      rw [ih,s.termValueVar]
      rfl
    constructor
    · rintro ⟨x,y,hg,h⟩
      have hy := (envExtensionGraph parity s i X e ρ x y).mp hg
      refine ⟨x,?_⟩
      rw [←decodedCons parity s x w,←hy]
      exact (hr x y).mp h
    · rintro ⟨x,h⟩
      let y : M := at2 Candidates.envConsPR x w
      refine ⟨x,y,(envExtensionGraph parity s i X e ρ x y).mpr rfl,(hr x y).mpr ?_⟩
      rw [decodedCons parity s]
      exact h

theorem termValueSubstitution (t : NTerm) (σ : Nat→NTerm) (ρ : Nat→M) :
    s.termValue ES HE (t.subst σ) ρ=s.termValue ES HE t (fun j=>s.termValue ES HE (σ j) ρ) := by
  cases t with
  | var j => rw [NTerm.subst,s.termValueVar]
  | num n => simp only [NTerm.subst,s.termValueNum]
  | shifted j k =>
    change s.termValue ES HE ((σ j).add (k+1)) ρ =
      s.termValue ES HE ((NTerm.var j).add (k+1)) (fun j=>s.termValue ES HE (σ j) ρ)
    rw [termValueAdd parity s,termValueAdd parity s,s.termValueVar]

theorem evalWithSubstitution (i : Nat) (X : M→Prop) (a : Formula) (σ : Nat→NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (a.subst σ) ρ ↔
      s.evalWith ES HE i X a (fun j=>s.termValue ES HE (σ j) ρ) := by
  induction a generalizing σ ρ with
  | arith sym args b =>
    simp only [Formula.subst,Seed.evalWith,List.map_map,Function.comp_def,termValueSubstitution parity s]
  | row j t b =>
    simp only [Formula.subst,Seed.evalWith,termValueSubstitution parity s]
  | conj a b ia ib | disj a b ia ib => simp only [Formula.subst,Seed.evalWith,ia,ib]
  | all a ih =>
    rw [Formula.subst,Seed.evalWith,Seed.evalWith]
    apply forall_congr'
    intro x
    rw [ih]
    have he : (fun j=>s.termValue ES HE (subLift σ j) (Seed.bindEnv x ρ)) =
        Seed.bindEnv x (fun j=>s.termValue ES HE (σ j) ρ) := by
      funext j
      cases j with
      | zero => exact s.termValueVar ES HE _ _
      | succ j => exact shiftTermValue parity s _ _ _
    rw [he]
  | ex a ih =>
    rw [Formula.subst,Seed.evalWith,Seed.evalWith]
    apply exists_congr
    intro x
    rw [ih]
    have he : (fun j=>s.termValue ES HE (subLift σ j) (Seed.bindEnv x ρ)) =
        Seed.bindEnv x (fun j=>s.termValue ES HE (σ j) ρ) := by
      funext j
      cases j with
      | zero => exact s.termValueVar ES HE _ _
      | succ j => exact shiftTermValue parity s _ _ _
    rw [he]

theorem evalWithAt (i : Nat) (X : M→Prop) (a : Formula) (t : NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (a.at t) ρ ↔ s.evalWith ES HE i X a (Seed.bindEnv (s.termValue ES HE t ρ) ρ) := by
  rw [Formula.at,evalWithSubstitution parity s]
  have he : (fun j=>s.termValue ES HE (argSub t j) ρ)=Seed.bindEnv (s.termValue ES HE t ρ) ρ := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact s.termValueVar ES HE _ _
  rw [he]

theorem evalWithShiftParams (i : Nat) (X : M→Prop) (a : Formula) (ρ : Nat→M) (x y : M) :
    s.evalWith ES HE i X a.shiftParams (Seed.bindEnv y (Seed.bindEnv x ρ)) ↔
      s.evalWith ES HE i X a (Seed.bindEnv y ρ) := by
  unfold Formula.shiftParams
  rw [Formula.rename_as_subst,evalWithSubstitution parity s]
  have he : (fun j=>s.termValue ES HE ((NTerm.var ∘ renLift Nat.succ) j) (Seed.bindEnv y (Seed.bindEnv x ρ)))=
      Seed.bindEnv y ρ := by
    funext j
    simp only [Function.comp_apply,s.termValueVar]
    cases j <;> rfl
  rw [he]

theorem evalWithReplaceSame (i : Nat) (X : M→Prop) (a W : Formula) (ρ : Nat→M) :
    s.evalWith ES HE i X (a.replace i W) ρ ↔
      s.evalWith ES HE i (fun x=>s.evalWith ES HE i X W (Seed.bindEnv x ρ)) a ρ := by
  induction a generalizing W ρ with
  | arith sym args b => rfl
  | row j t b =>
    by_cases h : j=i
    · subst j
      cases b <;> simp [Formula.replace,Seed.evalWith,evalWithAt parity s,evalWithNeg parity s]
    · cases b <;> simp [Formula.replace,Seed.evalWith,h]
  | conj a b ia ib => rw [Formula.replace,Seed.evalWith,Seed.evalWith,ia,ib]
  | disj a b ia ib => rw [Formula.replace,Seed.evalWith,Seed.evalWith,ia,ib]
  | all a ih =>
    rw [Formula.replace,Seed.evalWith,Seed.evalWith]
    apply forall_congr'
    intro x
    refine (ih W.shiftParams _).trans ?_
    exact s.evalWithCongr ES HE i _ _ (fun y=>evalWithShiftParams parity s i X W ρ x y) _ _
  | ex a ih =>
    rw [Formula.replace,Seed.evalWith,Seed.evalWith]
    apply exists_congr
    intro x
    refine (ih W.shiftParams _).trans ?_
    exact s.evalWithCongr ES HE i _ _ (fun y=>evalWithShiftParams parity s i X W ρ x y) _ _

theorem envEvalOracleRead (i : Nat) (X : M→Prop) (a W : Formula) (e : NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (ND.envEvalOracle a i W e) ρ ↔
      s.evalWith ES HE i (fun x=>s.evalWith ES HE i X W (Seed.bindEnv x ρ)) a
        (decodedEnv parity s (s.termValue ES HE e ρ)) := by
  unfold ND.envEvalOracle
  rw [evalWithReplaceSame parity s,envEvalWithRead parity s]

#print axioms envEvalOracleRead
#print axioms envEvalWithRead
#print axioms envBindRead
#print axioms decodedCons
#print axioms envTermValue
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
