import OrdinalAnalysisAdaptersGroundReader436.TupleMinimum
import OrdinalAnalysisAdaptersGroundReader436.RestrictedBeta
import L2Logic.BetaCRTInvariant
import OrdinalAnalysisAdaptersGroundReader436.TupleRanks

/-!
# Reading the first comparison and splitting the recursive tuple test

Search terms · RCA₀ | Gödel beta | truncated subtraction | ltIf |
one-dimensional tuple | literal Hilbert graph elimination | eqIf | lexicographic edge

The auxiliary formulae below spell out the actual binder allocation of
PRRepresentation.compile on predicate 0. Each abbreviation is checked
by definitional equality. No new predicate symbol is introduced in RCA₀.
-/
set_option autoImplicit false

namespace Ground.Tuple
open L2Logic.L2 L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context (betaL2)
open PALogic.Spec.PA (Term)
open Aperture.Code Aperture.Bridge

namespace Edge

abbrev v := Term.var
abbrev slot (B : Nat) (i u : Term) := betaL2 (v B) (v (B+1)) i u

def beginAt (B : Nat) (init : Form) :=
  Form.ex0 (B+3) (.and (slot B .zero (v (B+3))) init)

def advance (B : Nat) (n : Term) (step : Form) :=
  Form.all0 (B+2) (.imp (.lt (v (B+2)) n)
    (.ex0 (B+3) (.ex0 (B+4) (.and (slot B (v (B+2)) (v (B+3)))
      (.and (slot B (.succ (v (B+2))) (v (B+4))) step)))))

def finish (B : Nat) (n out : Term) :=
  Form.ex0 (B+2) (.ex0 (B+3) (.and (.eq (v (B+2)) n)
    (.and (slot B (v (B+2)) (v (B+3))) (.eq (v (B+3)) out))))

def block (B : Nat) (n out : Term) (init step : Form) :=
  Form.ex0 B (.ex0 (B+1) (.and (beginAt B init)
    (.and (advance B n step) (finish B n out))))

def predecessor := block 21 (v 20) (v 19) (.eq .zero (v 24)) (.eq (v 23) (v 25))
def decrement := Form.ex0 20 (.and (.eq (v 18) (v 20)) predecessor)
def subtract := block 15 (v 13) (v 12) (.eq (v 14) (v 18)) decrement
def difference := Form.ex0 13 (.ex0 14
  (.and (.and (.eq (v 2) (v 13)) (.eq (v 1) (v 14))) subtract))

def choose := block 15 (v 12) (.num 1) (.eq (v 13) (v 18)) (.eq (v 14) (v 19))

def increment := Form.ex0 15 (.and (.eq .zero (v 15)) (.eq (.succ (v 15)) (v 14)))

def comparison := Form.ex0 12 (.ex0 13 (.ex0 14
  (.and (.and difference (.and (.eq .zero (v 13)) increment)) choose)))

theorem comparison_eq : rel (predicate 0) (v 2) (v 1) = comparison := rfl


open L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (betaSafe betaSubst)
open PALogic.PAControls (term_subst_of_not_mem)
variable {Γ : List Form}

private theorem obtainEx {p q : Form} {x : Nat} (d : D Γ (.ex0 x p))
    (fresh : x ∉ Γ.flatMap Form.freeNumVars) (hq : x∉q.freeNumVars)
    (branch : D (Γ ++ [p]) p → D (Γ ++ [p]) q) : D Γ q :=
  ex0Elim d (branch (hyp (by simp)))
    (fun f hf e => fresh (List.mem_flatMap.mpr ⟨f,hf,e⟩)) hq

private theorem assumeF {p q : Form} (branch : D (Γ++[p]) p → D (Γ++[p]) q) :
    D Γ (.imp p q) := introImp (branch (hyp (by simp)))

private theorem replace {a b : Term} (e : D Γ (.eq a b)) (f : Form)
    (ha : SafeSubst0 99 a f) (hb : SafeSubst0 99 b f)
    (d : D Γ (f.subst0 99 a)) : D Γ (f.subst0 99 b) :=
  mp (mp (lift (.ax (.eqSubst 99 a b f) ⟨ha,hb⟩ trivial)) e) d

private theorem lastSlot {B : Nat} {n y : Term} (h : D Γ (finish B n y))
    (fresh : ∀ j ∈ [B+2,B+3], j∉Γ.flatMap Form.freeNumVars)
    (clean : ∀ j ∈ [B+2,B+3], j∉(slot B n y).freeNumVars)
    (good : B > 11 ∧ B < 30 ∧ 11∉n.vars ∧ 99∉n.vars ∧ 11∉y.vars) :
    D Γ (slot B n y) := by
  obtain ⟨l,u,hn,hn',hy⟩ := good
  apply obtainEx h (fresh _ (by simp)) (clean _ (by simp))
  intro d
  apply obtainEx d _ (clean _ (by simp))
  · intro e
    have hi := left e
    have hv := right (right e)
    have has := left (right e)
    have js : 11 ∉ (v (B+2)).vars := by simp [Term.vars]; omega
    have ks : 11 ∉ (v (B+3)).vars := by simp [Term.vars]; omega
    have b : B ≠ 99 := by omega
    have c : B+1 ≠ 99 := by omega
    have k : B+3 ≠ 99 := by omega
    have first := replace hi (slot B (v 99) (v (B+3)))
      (betaSafe _ _ _ _ _ _ js) (betaSafe _ _ _ _ _ _ hn)
      (by simpa only [slot, v, betaSubst _ _ _ _ 99 _ (by decide), Term.subst,
        ite_eq_right b,ite_eq_right c,ite_eq_right k,ite_true] using has)
    simp only [slot, v, betaSubst _ _ _ _ 99 _ (by decide), Term.subst,
      ite_eq_right b,ite_eq_right c,ite_eq_right k,ite_true] at first
    have last := replace hv (slot B n (v 99))
      (betaSafe _ _ _ _ _ _ ks) (betaSafe _ _ _ _ _ _ hy)
      (by simpa only [slot, v, betaSubst _ _ _ _ 99 _ (by decide),
        term_subst_of_not_mem n 99 _ hn', Term.subst, ite_eq_right b,ite_eq_right c,ite_true] using first)
    simpa only [slot, v, betaSubst _ _ _ _ 99 _ (by decide), term_subst_of_not_mem n 99 _ hn',
      Term.subst, ite_eq_right b,ite_eq_right c,ite_true] using last
  · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, not_or]
    exact ⟨fresh _ (by simp), by simp [Form.ex0,Form.freeNumVars]⟩


private theorem safeBy {x : Nat} {t : Term} {f : Form} (h : L2Logic.ACA0.safe0 x t f = true) :
    SafeSubst0 x t f := (L2Logic.ACA0.safe0_exact _ _ _).mp h

private theorem unique {B : Nat} {i x y : Term}
    (d : D Γ (slot B i x)) (e : D Γ (slot B i y))
    (clean : 11∉(v B).vars ∧ 11∉(v (B+1)).vars ∧ 11∉i.vars ∧ 11∉x.vars ∧ 11∉y.vars) :
    D Γ (.eq x y) :=
  mp (mp (lift (betaUnique _ _ _ _ _ clean.1 clean.2.1 clean.2.2.1
    clean.2.2.2.1 clean.2.2.2.2)) d) e

private theorem byCases {t : Term} {q : Form} (z : Nat)
    (fresh : z ∉ t.vars ∧ z ∉ Γ.flatMap Form.freeNumVars ∧ z ∉ q.freeNumVars)
    (base : D (Γ ++ [.eq t .zero]) (.eq t .zero) → D (Γ ++ [.eq t .zero]) q)
    (step : D (Γ ++ [.eq t (.succ (v z))]) (.eq t (.succ (v z))) →
      D (Γ ++ [.eq t (.succ (v z))]) q) : D Γ q := by
  have es : D Γ (.imp (.eq t (.succ (v z))) q) := assumeF step
  refine mp ((under Γ).or_elim (assumeF base) (assumeF ?_)) (lift (natCases t z fresh.1))
  intro d
  apply obtainEx d _ fresh.2.2
  · exact fun h => mp (more _ (more _ es)) h
  · simp [Form.ex0,Form.freeNumVars,fresh.2.1]

private theorem absurdity {p q : Form} (h : D Γ (.neg p)) (e : D Γ p) : D Γ q :=
  mp (mp ((under Γ).ex_falso _ _) h) e

/-- A positive predecessor forces a successor input. Only the initial
slot or the last move of this trace has to be inspected. -/
private theorem predLaw :
    D [] (.imp predecessor (.imp (.neg (.eq (v 19) .zero)) (.eq (v 20) (.succ (v 19))))) := by
  apply assumeF
  intro d
  apply assumeF
  intro nz
  apply obtainEx (more (.neg (.eq (v 19) .zero)) d) (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro body
  have last : D _ (slot 21 (v 20) (v 19)) :=
    lastSlot (right (right body)) (by decide) (by decide) (by decide)
  apply byCases (t:=v 20) 3 (by decide)
  · intro e
    have hit : D _ (slot 21 .zero (v 19)) := replace e (slot 21 (v 99) (v 19))
      (safeBy rfl) (safeBy rfl) (more _ last)
    apply obtainEx (more (.eq (v 20) .zero) (left body)) (by decide) (by decide)
    intro initial
    have bad := unique (more _ hit) (left initial) (by decide)
    exact absurdity (more _ (more _ (more _ (more _ nz)))) (eqTrans bad (eqSymm (right initial)))
  · intro h
    have hit : D _ (slot 21 (.succ (v 3)) (v 19)) := replace h (slot 21 (v 99) (v 19))
      (safeBy rfl) (safeBy rfl) (more _ last)
    have step := all0Elim (more (.eq (v 20) (.succ (v 3))) (left (right body))) (v 3)
      (safeBy rfl)
    have less := mp (ltRwRight (v 3) (eqSymm h)) (ltSuccFromEq (eqRefl _))
    apply obtainEx (mp step less) (by decide) (by decide)
    intro ex'
    apply obtainEx ex' (by decide) (by decide)
    intro pair'
    have eq := unique (left (right pair')) (more _ (more _ hit)) (by decide)
    exact eqTrans (more _ (more _ h)) (congrSucc (eqTrans (right (right pair')) eq))

private theorem decLaw :
    D [] (.imp decrement (.imp (.neg (.eq (v 19) .zero)) (.eq (v 18) (.succ (v 19))))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro e
  apply assumeF
  intro nz
  exact eqTrans (more _ (left e)) (mp (mp (lift predLaw) (more _ (right e))) nz)


/-- The two bounded universal quantifiers range over a remainder
and its quotient. The guarded invariant only reads positions through
the requested input and only constrains a positive stored value. -/
private def modulus (i : Term) := Term.add (.num 1) (.mul (.add i (.num 1)) (v 16))
private def residue (i u q : Term) := Form.eq (v 15) (.add (.mul q (modulus i)) u)
private def inside (i : Term) := Form.lt i (.succ (v 13))
private def correct (i u : Term) := Form.imp (.neg (.eq u .zero)) (.eq (v 14) (.add i u))

private def invariant (i : Term) :=
  Form.all0 6 (.imp (.lt (v 6) (modulus i))
    (.all0 7 (.imp (.lt (v 7) (.succ (v 15)))
      (.imp (residue i (v 6) (v 7)) (.imp (inside i) (correct i (v 6)))))))

private theorem slotIntro (i : Term) (clean : i = .zero ∨ i = .succ (v 4))
    (lt : D Γ (.lt (v 6) (modulus i)))
    (bd : D Γ (.lt (v 7) (.succ (v 15))))
    (eq : D Γ (residue i (v 6) (v 7))) : D Γ (slot 15 i (v 6)) := by
  rcases clean with rfl | rfl
  all_goals
    apply pair lt
    exact ex0Intro (s:=v 7) (safeBy rfl) (pair bd eq)

private def readsAt (i u : Term) := Form.imp (invariant i)
  (.imp (slot 15 i u) (.imp (inside i) (correct i u)))

private theorem read : D [] (readsAt (v 4) (v 18)) := by
  apply assumeF
  intro d
  apply assumeF
  intro b
  have inst := all0Elim d (v 18) (safeBy rfl)
  have g := mp (more _ inst) (left b)
  apply obtainEx (right b) (by decide) (by decide)
  intro h
  exact mp (mp (more _ (all0Elim g (v 11) (safeBy rfl))) (left h)) (right h)

private theorem readFinal : D [] (readsAt (v 13) (v 12)) := by
  have closed := Derives.gen0 4 (Derives.gen0 18 (p:=readsAt (v 4) (v 18)) read)
  exact all0Elim (all0Elim (lift closed) (v 13) (safeBy rfl)) (v 12) (safeBy rfl)

private def first := beginAt 15 (.eq (v 14) (v 18))
private def steps := advance 15 (v 13) decrement

private theorem start : D [] (.imp first (invariant .zero)) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro e
  refine gen0 (assumeF ?_) (by decide)
  intro lt
  refine gen0 (assumeF ?_) (by decide)
  intro bd
  apply assumeF
  intro eq
  have hit := slotIntro .zero (.inl rfl) (more _ (more _ lt)) (more _ bd) eq
  have val := unique (more _ (more _ (more _ (left e)))) hit (by decide)
  have done := eqTrans (more _ (more _ (more _ (right e)))) val
  apply assumeF
  intro _
  apply assumeF
  intro _
  exact eqTrans (more _ (more _ done)) (eqSymm (lift (zero_add _)))


private theorem strongStep
    (dec : D Γ decrement) (current : D Γ (correct (v 4) (v 18)))
    (tr : D Γ (slot 15 (.succ (v 4)) (v 19)))
    (next : D Γ (slot 15 (.succ (v 4)) (v 6)))
    (nz : D Γ (.neg (.eq (v 6) .zero))) :
    D Γ (.eq (v 14) (.add (.succ (v 4)) (v 6))) := by
  have same := unique tr next (by decide)
  have positive : D Γ (.neg (.eq (v 19) .zero)) :=
    replace (eqSymm same) (.neg (.eq (v 99) .zero)) (safeBy rfl) (safeBy rfl) nz
  have e := mp (mp (lift decLaw) dec) positive
  have trans := eqTrans e (congrSucc same)
  have pos : D Γ (.neg (.eq (v 18) .zero)) :=
    replace (eqSymm trans) (.neg (.eq (v 99) .zero)) (safeBy rfl) (safeBy rfl)
      (lift (.ax (.pa1 (v 6)) trivial trivial))
  exact eqTrans (mp current pos)
    (eqTrans (congrAddRight (v 4) trans) (eqTrans (lift (.ax (.pa4 (v 4) (v 6)) trivial trivial))
      (eqSymm (lift (succ_add (v 4) (v 6))))))

private theorem transition :
    D [] (.imp steps (.imp (invariant (v 4)) (invariant (.succ (v 4))))) := by
  apply assumeF
  intro mov
  apply assumeF
  intro ih
  refine gen0 (assumeF ?_) (by decide)
  intro lt
  refine gen0 (assumeF ?_) (by decide)
  intro bd
  apply assumeF
  intro eq
  have hit := slotIntro (.succ (v 4)) (.inr rfl) (more _ (more _ lt)) (more _ bd) eq
  apply assumeF
  intro guard
  have less := mp ((under _).iff_mp (lift (succLtSucc (v 4) (v 13)))) guard
  have step := mp (more _ (more _ (more _ (more _ (more _ (all0Elim mov (v 4) (safeBy rfl))))))) less
  apply obtainEx step (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro row
  have inst := mp (mp (lift read) (more _ (more _ (more _ (more _ (more _ (more _ ih))))))) (left row)
  have current := mp inst (more _ (more _ (ltSuccRight less)))
  apply assumeF
  intro nz
  exact strongStep (more _ (right (right row))) (more _ current)
    (more _ (left (right row))) (more _ (more _ (more _ (more _ hit)))) nz

/-- The judgment uses the bounded invariant itself as the checked
induction formula. No unrestricted arithmetical induction is used. -/
private theorem inductionLaw :
    D [] (.imp first (.imp steps (invariant (v 13)))) := by
  apply assumeF
  intro init
  apply assumeF
  intro mov
  have res := ind (p:=invariant (v 4)) (x:=4) ((sigmaExact _).mp rfl)
    (safeBy rfl) (safeBy rfl) (more steps (mp (lift start) init))
    (mp (more _ (mp (lift transition) mov)) (hyp (by simp)))
    (by decide)
  exact all0Elim res (v 13) (safeBy rfl)


private theorem orderOfSum :
    D [] (.imp (correct (v 13) (v 12)) (.imp (.neg (.eq (v 12) .zero))
      (.lt (v 13) (v 14)))) := by
  apply assumeF
  intro h
  apply assumeF
  intro nz
  have eq := mp (more _ h) nz
  apply byCases (t:=v 12) 3 (by decide)
  · intro bad
    exact absurdity (more _ nz) bad
  · intro succ
    have sum := eqTrans (more _ eq) (congrAddRight (v 13) succ)
    have e := eqTrans sum (lift (.ax (.pa4 (v 13) (v 3)) trivial trivial))
    exact mp (ltRwRight (v 13) (eqSymm e)) (lift (ltAddSucc _ _))

private theorem subtractionLaw :
    D [] (.imp subtract (.imp (.neg (.eq (v 12) .zero)) (.lt (v 13) (v 14)))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro h
  have endSlot : D _ (slot 15 (v 13) (v 12)) :=
    lastSlot (right (right h)) (by decide) (by decide) (by decide)
  have valid := mp (mp (lift inductionLaw) (left h)) (left (right h))
  have readOut := mp (mp (lift readFinal) valid) endSlot
  exact mp (lift orderOfSum) (mp readOut (ltSuccFromEq (eqRefl _)))

private theorem differenceLaw :
    D [] (.imp difference (.imp (.neg (.eq (v 12) .zero)) (.lt (v 2) (v 1)))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro h
  have lt := mp (lift subtractionLaw) (right h)
  have st := ltRwLeft (v 14) (eqSymm (left (left h)))
  have en := ltRwRight (v 2) (eqSymm (right (left h)))
  exact (under _).imp_syl lt ((under _).imp_syl st en)

/-- At zero, the first alternative computes the requested output exactly. -/
private theorem choiceZero :
    D [] (.imp choose (.imp (.eq (v 12) .zero) (.eq (v 13) (.num 1)))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro h
  have last : D _ (slot 15 (v 12) (.num 1)) :=
    lastSlot (right (right h)) (by decide) (by decide) (by decide)
  apply obtainEx (left h) (by decide) (by decide)
  intro init
  apply assumeF
  intro z
  have hit : D _ (slot 15 .zero (.num 1)) :=
    replace z (slot 15 (v 99) (.num 1)) (safeBy rfl) (safeBy rfl)
      (more _ (more _ last))
  exact eqTrans (more _ (right init)) (unique (more _ (left init)) hit (by decide))

private theorem choiceLaw :
    D [] (.imp choose (.imp (.eq .zero (v 13)) (.neg (.eq (v 12) .zero)))) := by
  apply assumeF
  intro d
  apply assumeF
  intro z
  refine mp ((under _).contrapos (p:=Form.eq (v 12) .zero) (q:=Form.eq (.num 1) .zero)
    (assumeF ?_)) (lift (.ax (.pa1 .zero) trivial trivial))
  intro e
  exact eqSymm (eqTrans (more _ z) (mp (mp (lift choiceZero) (more _ (more _ d))) e))

open L2Logic.ACA0.Context (graph graphFreeFresh compileScope)

def value (p : PR 2) (k : Nat) := graph p (pairTerms (v 2) (v 1)) (v k)
def strict (a b : PR 2) :=
  Form.ex0 13 (.ex0 14 (.and (.and (value a 13) (value b 14)) (.lt (v 13) (v 14))))
def returns (p : PR 2) (k : Nat) (t : Term) :=
  Form.ex0 k (.and (value p k) (.eq (v k) t))
def returnsOne (p : PR 2) := returns p 13 (.num 1)

private theorem freshValue (p : PR 2) {k x : Nat} (high : 2<x) (different : x≠k) :
    x ∉ (value p k).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) i
    · change x ∉ (v 2).vars
      simp [Term.vars]
      omega
    · change x ∉ (v 1).vars
      simp [Term.vars]
      omega
  · simp [Term.vars,different]


private theorem strictDifference (a b : PR 2) :
    D [] (.imp (value (sub b a) 12) (.imp (.neg (.eq (v 12) .zero)) (strict a b))) := by
  change D [] (.imp (.ex0 13 (.ex0 14 (.and (.and (value a 13) (value b 14)) subtract)))
    (.imp (.neg (.eq (v 12) .zero)) (strict a b)))
  apply assumeF
  intro d
  apply obtainEx d _ _
  · intro e
    apply obtainEx e _ _
    · intro h
      apply assumeF
      intro nz
      have lt := mp (mp (lift subtractionLaw) (more _ (right h))) nz
      exact ex0Self 13 (ex0Self 14 (pair (more _ (left h)) lt))
    · simp [Form.ex0, Form.freeNumVars]
    · simp [strict,Form.ex0,Form.freeNumVars,v,Term.vars]
  · simp [Form.ex0,Form.freeNumVars]
  · simp [strict,Form.ex0,Form.freeNumVars,v,Term.vars]

private theorem freshSplit (a b no : PR 2) (j : Nat) (high : 2 < j) :
    j∉(Form.or (strict a b) (returnsOne no)).freeNumVars := by
  by_cases e : j=13
  · subst j
    simp [Form.or,strict,returnsOne,returns,Form.ex0,Form.freeNumVars]
  have leftFresh : j∉(strict a b).freeNumVars := by
    by_cases f : j=14
    · subst j
      simp [strict,Form.ex0,Form.freeNumVars]
    simp [strict,Form.ex0,Form.and,Form.freeNumVars,freshValue a high e,freshValue b high f,
      Term.vars,v,e,f]
  simp [Form.or,returnsOne,returns,Form.ex0,Form.and,Form.freeNumVars,leftFresh,freshValue no high e,
    Term.vars,v,e,Term.num]

/-- Eliminate the outer comparison of a literal PR ltIf graph. The
fallback code is still represented at its original allocated variable.
No change of generated graph binders or assumption on either arm is used. -/
theorem ltIfSplit (a b yes no : PR 2) :
    Derives false (.imp (rel (ltIf a b yes no) (v 2) (v 1))
      (.or (strict a b) (returnsOne no))) := by
  change D [] (.imp (.ex0 12 (.ex0 13 (.ex0 14
    (.and (.and (value (sub b a) 12) (.and (value no 13) (value yes 14))) choose))))
    (.or (strict a b) (returnsOne no)))
  apply assumeF
  intro d
  apply obtainEx d _ (freshSplit _ _ _ _ (by decide))
  · intro e
    apply obtainEx e _ (freshSplit _ _ _ _ (by decide))
    · intro f
      apply obtainEx f _ (freshSplit _ _ _ _ (by decide))
      · intro k
        have less := mp (lift (strictDifference a b)) (left (left k))
        apply assumeF
        intro n
        have z := mp ((under _).dne _) (mp ((under _).contrapos (more _ less)) n)
        exact ex0Self 13 (pair (more _ (left (right (left k))))
          (mp (mp (lift choiceZero) (more _ (right k))) z))
      · simp [Form.ex0,Form.freeNumVars]
    · simp [Form.ex0,Form.freeNumVars]
  · simp [Form.ex0,Form.freeNumVars]

private def eqSelector := block 17 (v 14) (v 13) (.eq (v 15) (v 20)) (.eq (v 16) (v 21))

private theorem eqSelectorLaw :
    D [] (.imp eqSelector (.imp (.eq .zero (v 16)) (.imp (.eq (v 13) (.num 1))
      (.and (.eq (v 14) .zero) (.eq (v 15) (.num 1)))))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro body
  have last : D _ (slot 17 (v 14) (v 13)) :=
    lastSlot (right (right body)) (by decide) (by decide) (by decide)
  apply byCases (t:=v 14) 3 (by decide)
  · intro z
    have hit : D _ (slot 17 .zero (v 13)) :=
      replace z (slot 17 (v 99) (v 13)) (safeBy rfl) (safeBy rfl) (more _ last)
    apply obtainEx (more (.eq (v 14) .zero) (left body)) (by decide) (by decide)
    intro init
    have eq := eqTrans (right init) (unique (left init) (more _ hit) (by decide))
    apply assumeF
    intro _
    apply assumeF
    intro yes
    exact pair (more _ (more _ (more _ z))) (eqTrans (more _ (more _ eq)) yes)
  · intro e
    have hit : D _ (slot 17 (.succ (v 3)) (v 13)) :=
      replace e (slot 17 (v 99) (v 13)) (safeBy rfl) (safeBy rfl) (more _ last)
    have step := all0Elim (more (.eq (v 14) (.succ (v 3))) (left (right body))) (v 3) (safeBy rfl)
    have less := mp (ltRwRight (v 3) (eqSymm e)) (ltSuccFromEq (eqRefl _))
    apply obtainEx (mp step less) (by decide) (by decide)
    intro ex'
    apply obtainEx ex' (by decide) (by decide)
    intro row
    have same := unique (left (right row)) (more _ (more _ hit)) (by decide)
    have eq := eqTrans (right (right row)) same
    apply assumeF
    intro z
    apply assumeF
    intro yes
    have bad := eqTrans (more _ z) (eqTrans (more _ (more _ eq)) yes)
    exact absurdity (lift (.ax (.pa1 .zero) trivial trivial)) (eqSymm bad)

def distance (a b : PR 2) := add (sub a b) (sub b a)

/-- The eqIf test inside the lexicographic comparison. Both the zero
distance and the successful continuation occur in the literal graph. -/
theorem eqIfSplit (a b yes : PR 2) :
    Derives false (.imp (returnsOne (eqIf a b yes .zero))
      (.and (returns (distance a b) 14 .zero) (returns yes 15 (.num 1)))) := by
  let check := value (distance a b) 14
  let proceed := value yes 15
  let arm := Form.and (.and check (.and proceed (.eq .zero (v 16)))) eqSelector
  let body := Form.ex0 14 (.ex0 15 (.ex0 16 arm))
  let result := Form.and (returns (distance a b) 14 .zero) (returns yes 15 (.num 1))
  have fresh (j : Nat) (high : 2 < j) : j ∉ result.freeNumVars := by
    have f (p : PR 2) (k : Nat) (n : Nat) : j∉(returns p k (.num n)).freeNumVars := by
      by_cases e : j=k
      · simp [returns,Form.ex0,Form.freeNumVars,e]
      have num : j∉(Term.num n).vars := by induction n <;> simp_all [Term.vars,Term.num]
      simp [returns,Form.ex0,Form.and,Form.freeNumVars,freshValue p high e,v,Term.vars,e,num]
    change j ∉ (Form.and (returns (distance a b) 14 (.num 0)) (returns yes 15 (.num 1))).freeNumVars
    simp [Form.and,Form.freeNumVars,f]
  change D [] (.imp (.ex0 13 (.and body (.eq (v 13) (.num 1)))) result)
  apply assumeF
  intro d
  apply obtainEx d _ (fresh _ (by decide))
  · intro e
    apply obtainEx (left e) _ (fresh _ (by decide))
    · intro a'
      apply obtainEx a' _ (fresh _ (by decide))
      · intro b'
        apply obtainEx b' _ (fresh _ (by decide))
        · intro row
          have ok := mp (mp (mp (lift eqSelectorLaw) (right row)) (right (right (left row))))
            (more _ (more _ (more _ (right e))))
          exact pair (ex0Self 14 (pair (left (left row)) (left ok)))
            (ex0Self 15 (pair (left (right (left row))) (right ok)))
        · simp [body,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,Term.num]
      · simp [body,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,Term.num]
    · simp [body,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,Term.num]
  · simp [Form.ex0,Form.freeNumVars]

abbrev leadY := one Aperture.Code.first (.proj 0 : PR 2)
abbrev leadX := one Aperture.Code.first (.proj 1 : PR 2)
abbrev tails (p : PR 2) := two p (one second (.proj 0 : PR 2)) (one second (.proj 1))

def branches (p : PR 2) := Form.or (strict leadY leadX)
  (.and (returns (distance leadY leadX) 14 .zero) (returns (tails p) 15 (.num 1)))

/-- The same syntactic elimination works at every successor dimension.
The first-coordinate arithmetic and tail graphs are left exposed. -/
theorem lexSplit (p : PR 2) :
    Derives false (.imp (rel (lex p) (v 2) (v 1)) (branches p)) := by
  have outer := ltIfSplit leadY leadX (inc .zero) (eqIf leadY leadX (tails p) .zero)
  have tie := eqIfSplit leadY leadX (tails p)
  change D [] _
  apply assumeF
  intro original
  have h := mp (lift outer) original
  apply assumeF
  intro notStrict
  exact mp (lift tie) (mp (more _ h) notStrict)

/-- Both guards accept the conditional statement at every dimension. -/
theorem lexSplitCheck (p : PR 2) :
    ∃ c, ∀ wkl, check wkl c (.imp (rel (lex p) (v 2) (v 1)) (branches p)) = true :=
  L2Logic.RCA0.Least.sharedCertificate (lexSplit p)

open L2Logic.CodedOmega (pairFormula)
open L2Logic.RCA0.Least.Pair (drop smaller)

abbrev oldPair := pairFormula (v 6) (v 7) (v 1)
abbrev lastY := one second (.proj 0 : PR 2)
abbrev lastX := one second (.proj 1 : PR 2)
def tailStrict := Form.ex0 16 (.ex0 17
  (.and (.and (value lastY 16) (value lastX 17)) (.lt (v 16) (v 17))))

/-- The remaining restricted arithmetic implications at the actual output
variables. None of the fields assumes a well-order sentence. -/
structure PairReads : Prop where
  firstY : Derives false (.imp (value leadY 13) (.ex0 10 (pairFormula (v 13) (v 10) (v 2))))
  firstX : Derives false (.imp oldPair (.imp (value leadX 14) (.eq (v 14) (v 6))))
  secondX : Derives false (.imp oldPair (.imp (value lastX 17) (.eq (v 17) (v 7))))
  tie : Derives false (.imp oldPair (.imp (returns (distance leadY leadX) 14 .zero)
    (.imp (value lastY 16) (pairFormula (v 6) (v 16) (v 2)))))
  continuation : Derives false (.imp (returns (tails (predicate 0)) 15 (.num 1)) tailStrict)

private theorem headDrop (d : PairReads) :
    D [] (.imp oldPair (.imp (strict leadY leadX) (smaller (v 2)))) := by
  apply assumeF
  intro current
  apply assumeF
  intro head
  apply obtainEx head _ (by decide)
  · intro e
    apply obtainEx e _ (by decide)
    · intro h
      have prev := mp (mp (lift d.firstX) (more _ (more _ (more _ current)))) (right (left h))
      have lt := mp (ltRwRight _ prev) (right h)
      apply ex0Intro (s:=v 13) (safeBy rfl)
      exact (under _).or_inl (pair lt (mp (lift d.firstY) (left (left h))))
    · simp [strict,Form.ex0,Form.freeNumVars]
      decide
  · simp [strict,Form.ex0,Form.freeNumVars]
    decide

private theorem tailDrop (d : PairReads) :
    D [] (.imp oldPair (.imp (.and (returns (distance leadY leadX) 14 .zero)
      (returns (tails (predicate 0)) 15 (.num 1))) (smaller (v 2)))) := by
  apply assumeF
  intro current
  apply assumeF
  intro tie
  have t := mp (lift d.continuation) (right tie)
  have f (k : Nat) (big : 15<k) : k ∉ (Form.and (returns (distance leadY leadX) 14 .zero)
      (returns (tails (predicate 0)) 15 (.num 1))).freeNumVars := by
    simp [Form.and,returns,Form.ex0,Form.freeNumVars,Term.vars,Term.num,v,
      freshValue (distance leadY leadX) (x:=k) (k:=14) (by omega) (by omega),
      freshValue (tails (predicate 0)) (x:=k) (k:=15) (by omega) (by omega),
      show k ≠ 14 by omega,show k ≠ 15 by omega]
  apply obtainEx t _ (by decide)
  · intro e
    apply obtainEx e _ (by decide)
    · intro h
      have prev := mp (mp (lift d.secondX) (more _ (more _ (more _ current)))) (right (left h))
      have lt := mp (ltRwRight _ prev) (right h)
      apply ex0Intro (s:=v 16) (safeBy rfl)
      exact (under _).or_inr (pair lt (mp (mp (mp (lift d.tie)
        (more _ (more _ (more _ current)))) (more _ (more _ (left tie)))) (left (left h))))
    · simp only [List.nil_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.mem_append,not_or]
      exact ⟨⟨by decide,f 17 (by decide)⟩,by simp [Form.ex0,Form.freeNumVars]⟩
  · simp only [List.nil_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_append,not_or]
    exact ⟨by decide,f 16 (by decide)⟩

theorem readPair (d : PairReads) :
    Derives false (.imp (rel (predicate 1) (v 2) (v 1)) (drop (v 2) (v 1))) := by
  change D [] _
  apply assumeF
  intro relEdge
  apply gen0 _ (by intro p hp; obtain rfl := List.mem_singleton.mp hp; decide)
  apply gen0 _ (by intro p hp; obtain rfl := List.mem_singleton.mp hp; decide)
  apply assumeF
  intro current
  have cases := mp (lift (lexSplit (predicate 0))) (more oldPair relEdge)
  exact mp ((under _).or_elim (mp (lift (headDrop d)) current)
    (mp (lift (tailDrop d)) current)) cases

theorem pairCheck (d : PairReads) :
    ∃ c, Ground.Source.check false (predicate 1,c) = true ∧
      Ground.Source.check true (predicate 1,c) = true :=
  L2Logic.RCA0.Least.Pair.graphCheck _ (readPair d)

theorem comparisonLaw : D [] (.imp comparison (.lt (v 2) (v 1))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro ex'
  apply obtainEx ex' (by decide) (by decide)
  intro body
  have positive := mp (mp (lift choiceLaw) (right body)) (left (right (left body)))
  exact mp (mp (lift differenceLaw) (left (left body))) positive

end Edge

/-- The represented binary test can succeed only on a strict decrease. -/
theorem edgeLt : L2Logic.RCA0.Derives false
    (.imp (rel (predicate 0) (.var 2) (.var 1)) (.lt (.var 2) (.var 1))) := by
  rw [Edge.comparison_eq]
  exact Edge.comparisonLaw

/-- The same certificate is accepted for both descent readers at the
first dimension. No claim is made about a uniform certificate producer. -/
theorem oneDimensional : ∃ c, Ground.Source.check false (predicate 0,c) = true ∧
    Ground.Source.check true (predicate 0,c) = true :=
  Ground.TupleProofs.graphCheck (predicate 0) edgeLt


/-- The measure recognizer requires explicit unary composition nodes.
Their graph formulas contain extra existential witnesses even when the
measure itself is the identity. -/
def identityTest := Small.below (.proj 0)

namespace Edge
open L2Logic.RCA0 L2Logic.RCA0.Context

private def through (x z y : Nat) :=
  Form.ex0 z (.and (.eq (v x) (v z)) (.eq (v z) (v y)))

private theorem throughEq (x z y : Nat) (fresh : z ≠ x ∧ z ≠ y) :
    D [] (.imp (through x z y) (.eq (v x) (v y))) := by
  apply assumeF
  intro d
  apply obtainEx d
  · simp [through,Form.ex0,Form.freeNumVars]
  · simp [Form.freeNumVars,Term.vars,fresh.1,fresh.2]
  · intro e
    exact eqTrans (left e) (right e)

private def identityDifference := Form.ex0 13 (.ex0 14
  (.and (.and (through 2 14 13) (through 1 15 14)) subtract))

private theorem eraseIdentity : D [] (.imp identityDifference difference) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro row
  have x := mp (lift (throughEq 2 14 13 (by decide))) (left (left row))
  have y := mp (lift (throughEq 1 15 14 (by decide))) (right (left row))
  exact ex0Self 13 (ex0Self 14 (pair (pair x y) (right row)))

theorem identityLaw : D [] (.imp (rel identityTest (v 2) (v 1)) (.lt (v 2) (v 1))) := by
  change D [] (.imp (.ex0 12 (.ex0 13 (.ex0 14
    (.and (.and identityDifference (.and (.eq .zero (v 13)) increment)) choose))))
    (.lt (v 2) (v 1)))
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro ex'
  apply obtainEx ex' (by decide) (by decide)
  intro body
  have positive := mp (mp (lift choiceLaw) (right body)) (left (right (left body)))
  have diff := mp (lift eraseIdentity) (left (left body))
  exact mp (mp (lift differenceLaw) diff) positive

end Edge

/-- A concrete nonempty branch of the partial compilation theorem.
The same accepted proof works under either guard. Each compiled program
executes correctly for every stream and every finite startup delay. -/
theorem identityReader : ∃ proof, ∀ wkl,
    Source.check wkl (identityTest,proof) = true ∧
    ∃ out, Source.compile wkl Source.Measure.pass (identityTest,proof) = some out ∧
      ∀ f startup, Scheduled.Executes identityTest out.2 f startup := by
  obtain ⟨proof,h,k⟩ := Ground.TupleProofs.graphCheck identityTest Edge.identityLaw
  refine ⟨proof, fun wkl => ?_⟩
  have checked : Source.check wkl (identityTest, proof) = true := by
    cases wkl
    · exact h
    · exact k
  exact ⟨checked, Source.Measure.total (p:=(identityTest, proof)) (wkl:=wkl)
    ⟨(Source.exact _ _).mp checked, .proj 0, rfl⟩⟩


theorem identityAgrees : test identityTest = test (predicate 0) := by
  funext y x
  rw [identityTest, Small.below, test_zero, test, runLt, runOne, runOne]
  rfl

/-- The bare projections and their explicit identity compositions
compute the same relation. Only the latter shape passes the syntactic
measure recognizer. The failed input has a real derivation. -/
theorem measureMisses (wkl : Bool) : ¬ Source.Covers wkl Source.Measure.pass := by
  obtain ⟨proof,h,k⟩ := oneDimensional
  have ok : Source.check wkl (predicate 0, proof) = true := by
    cases wkl
    · exact h
    · exact k
  intro covers
  obtain ⟨m,e⟩ := (Source.Measure.passExact (predicate 0, proof)).mp
    (covers (predicate 0, proof) ((Source.exact _ _).mp ok))
  have recover := (congrArg Source.Measure.hint e).trans (Source.Measure.recover m)
  change (PR.zero : PR 1) = m at recover
  subst m
  exact Nat.one_ne_zero (congrArg (fun p => test p 0 1) e)

open scoped Ordinal

/-- Query rank for every successful compilation of the identity measure.
This concerns chronological replies, not all the internal countdown steps. -/
theorem identityRank {wkl : Bool} {proof : L2Logic.ACA0.Certificate} {out : Source.Program}
    (built : Source.compile wkl Source.Measure.pass (identityTest,proof) = some out) :
    ∃ ok : Cache.Total (test (predicate 0)) out.2, outputRank 0 out.2 ok = ω := by
  obtain ⟨_,eq,ok⟩ := Source.output _ _ _ _ built
  change out.1 = identityTest at eq
  rw [eq,identityAgrees] at ok
  refine ⟨ok,?_⟩
  rw [outputRank_eq,rank]
  simp

end Ground.Tuple
