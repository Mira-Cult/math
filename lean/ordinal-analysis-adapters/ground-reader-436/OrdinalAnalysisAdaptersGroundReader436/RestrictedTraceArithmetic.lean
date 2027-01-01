import OrdinalAnalysisAdaptersGroundReader436.TupleComparison
/-! A literal restricted source proof of the original PR addition
graph, using the bounded arithmetic trace invariant. No graph totality
or unrestricted induction is used. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Tuple.Edge.TraceArithmetic
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph betaSafe betaSubst)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Code
open PALogic.Spec.PA (Term)
open PALogic.PAControls (term_subst_of_not_mem)
variable {Γ : List Form}

theorem safe {x : Nat} {t : Term} {p : Form}
    (h : L2Logic.ACA0.safe0 x t p=true) : SafeSubst0 x t p :=
  (L2Logic.ACA0.safe0_exact _ _ _).mp h

theorem obtainEx {p q : Form} {x : Nat} (d : D Γ (.ex0 x p))
    (fresh : x∉Γ.flatMap Form.freeNumVars) (hq : x∉q.freeNumVars)
    (branch : D (Γ++[p]) p → D (Γ++[p]) q) : D Γ q :=
  ex0Elim d (branch (hyp (by simp)))
    (fun f hf e => fresh (List.mem_flatMap.mpr ⟨f,hf,e⟩)) hq

theorem assumeF {p q : Form} (b : D (Γ++[p]) p → D (Γ++[p]) q) :
    D Γ (.imp p q) := introImp (b (hyp (by simp)))

theorem replace {a b : Term} (e : D Γ (.eq a b)) (p : Form)
    (h : SafeSubst0 99 a p) (j : SafeSubst0 99 b p) (d : D Γ (p.subst0 99 a)) :
    D Γ (p.subst0 99 b) :=
  mp (mp (lift (.ax (.eqSubst 99 a b p) ⟨h,j⟩ trivial)) e) d

theorem unique {i x y : Term} (d : D Γ (slot 15 i x)) (e : D Γ (slot 15 i y))
    (clean : 11∉i.vars ∧ 11∉x.vars ∧ 11∉y.vars) : D Γ (.eq x y) :=
  mp (mp (lift (betaUnique _ _ _ _ _ (by decide) (by decide)
    clean.1 clean.2.1 clean.2.2)) d) e

theorem lastSlotGeneral {B : Nat} {n y : Term} (h : D Γ (finish B n y))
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


theorem uniqueGeneral {B : Nat} {i x y : Term}
    (d : D Γ (slot B i x)) (e : D Γ (slot B i y))
    (clean : 11∉(v B).vars ∧ 11∉(v (B+1)).vars ∧ 11∉i.vars ∧ 11∉x.vars ∧ 11∉y.vars) :
    D Γ (.eq x y) :=
  mp (mp (lift (betaUnique _ _ _ _ _ clean.1 clean.2.1 clean.2.2.1
    clean.2.2.2.1 clean.2.2.2.2)) d) e

theorem natSplit {t : Term} {q : Form} (z : Nat)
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

theorem absurd {p q : Form} (h : D Γ (.neg p)) (e : D Γ p) : D Γ q :=
  mp (mp ((under Γ).ex_falso _ _) h) e


/-- Exact original graph of the successor-of-current-value step. -/
def plusStep := Form.ex0 20 (.and (.eq (v 18) (v 20)) (.eq (.succ (v 20)) (v 19)))
def plusInitial := beginAt 15 (.eq (v 14) (v 18))
def plusMoves := advance 15 (v 13) plusStep
def plusBlock := block 15 (v 13) (v 12) (.eq (v 14) (v 18)) plusStep

private theorem successorStep : D [] (.imp plusStep (.eq (.succ (v 18)) (v 19))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro e
  exact eqTrans (congrSucc (left e)) (right e)

def modulus (i : Term) := Term.add (.num 1) (.mul (.add i (.num 1)) (v 16))
def residue (i u q : Term) := Form.eq (v 15) (.add (.mul q (modulus i)) u)
private def inside (i : Term) := Form.lt i (.succ (v 13))
private def correct (i u : Term) := Form.eq u (.add (v 14) i)

private def invariant (i : Term) :=
  Form.all0 6 (.imp (.lt (v 6) (modulus i))
    (.all0 7 (.imp (.lt (v 7) (.succ (v 15)))
      (.imp (residue i (v 6) (v 7)) (.imp (inside i) (correct i (v 6)))))))

theorem slotIntro (i : Term) (ci : i = .zero ∨ i = .succ (v 4))
    (lt : D Γ (.lt (v 6) (modulus i)))
    (bd : D Γ (.lt (v 7) (.succ (v 15))))
    (eq : D Γ (residue i (v 6) (v 7))) : D Γ (slot 15 i (v 6)) := by
  rcases ci with rfl|rfl
  all_goals
    apply pair lt
    exact ex0Intro (s:=v 7) (safe rfl) (pair bd eq)

private def readsAt (i u : Term) := Form.imp (invariant i)
  (.imp (slot 15 i u) (.imp (inside i) (correct i u)))

private theorem read : D [] (readsAt (v 4) (v 18)) := by
  apply assumeF
  intro d
  apply assumeF
  intro b
  have inst := all0Elim d (v 18) (safe rfl)
  have g := mp (more _ inst) (left b)
  apply obtainEx (right b) (by decide) (by decide)
  intro h
  exact mp (mp (more _ (all0Elim g (v 11) (safe rfl))) (left h)) (right h)

private theorem readFinal : D [] (readsAt (v 13) (v 12)) := by
  have closed := Derives.gen0 4 (Derives.gen0 18 (p:=readsAt (v 4) (v 18)) read)
  exact all0Elim (all0Elim (lift closed) (v 13) (safe rfl)) (v 12) (safe rfl)

private theorem start : D [] (.imp plusInitial (invariant .zero)) := by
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
  exact eqTrans (eqSymm (more _ done)) (eqSymm (lift (.ax (.pa3 (v 14)) trivial trivial)))

private theorem strongStep
    (step : D Γ plusStep) (current : D Γ (correct (v 4) (v 18)))
    (tr : D Γ (slot 15 (.succ (v 4)) (v 19)))
    (next : D Γ (slot 15 (.succ (v 4)) (v 6))) :
    D Γ (correct (.succ (v 4)) (v 6)) := by
  have same := unique tr next (by decide)
  have e := mp (lift successorStep) step
  exact eqTrans (eqSymm (eqTrans e same))
    (eqTrans (congrSucc current) (eqSymm (lift (.ax (.pa4 (v 14) (v 4)) trivial trivial))))

private theorem transition : D [] (.imp plusMoves (.imp (invariant (v 4)) (invariant (.succ (v 4))))) := by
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
  have step := mp (more _ (more _ (more _ (more _ (more _ (all0Elim mov (v 4) (safe rfl))))))) less
  apply obtainEx step (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro row
  have inst := mp (mp (lift read) (more _ (more _ (more _ (more _ (more _ (more _ ih))))))) (left row)
  have current := mp inst (more _ (more _ (ltSuccRight less)))
  exact strongStep (right (right row)) current (left (right row))
    (more _ (more _ (more _ hit)))

private theorem inductionLaw : D [] (.imp plusInitial (.imp plusMoves (invariant (v 13)))) := by
  apply assumeF
  intro init
  apply assumeF
  intro mov
  have res := ind (p:=invariant (v 4)) (x:=4) ((sigmaExact _).mp rfl)
    (safe rfl) (safe rfl) (more plusMoves (mp (lift start) init))
    (mp (more _ (mp (lift transition) mov)) (hyp (by simp))) (by decide)
  exact all0Elim res (v 13) (safe rfl)

/-- Read the last actual beta slot in either of the two fixed arithmetic
compiler frames used by addition and triangle graphs. -/
theorem lastSlotAt {Γ : List Form} {n : Term} (hn : n=v 13 ∨ n=v 14)
    (h : D Γ (finish 15 n (v 12)))
    (fresh : 17∉Γ.flatMap Form.freeNumVars ∧ 18∉Γ.flatMap Form.freeNumVars) :
    D Γ (slot 15 n (v 12)) := by
  rcases hn with rfl|rfl
  all_goals
    apply obtainEx h fresh.1 (by decide)
    intro d
    apply obtainEx d _ (by decide)
    · intro e
      have hi := left e
      have hv := right (right e)
      have has := left (right e)
      first
      | have first : D _ (slot 15 (v 13) (v 18)) :=
          replace hi (slot 15 (v 99) (v 18)) (safe rfl) (safe rfl) has
        exact replace hv (slot 15 (v 13) (v 99)) (safe rfl) (safe rfl) first
      | have first : D _ (slot 15 (v 14) (v 18)) :=
          replace hi (slot 15 (v 99) (v 18)) (safe rfl) (safe rfl) has
        exact replace hv (slot 15 (v 14) (v 99)) (safe rfl) (safe rfl) first
    · simp [Form.ex0,Form.freeNumVars,fresh.2]

theorem plusBlockLaw :
    D [] (.imp plusBlock (.eq (v 12) (.add (v 14) (v 13)))) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro ex
  apply obtainEx ex (by decide) (by decide)
  intro h
  have last := lastSlotAt (.inl rfl) (right (right h)) (by decide)
  have valid := mp (mp (lift inductionLaw) (left h)) (left (right h))
  have readOut := mp (mp (lift readFinal) valid) last
  exact mp readOut (ltSuccFromEq (eqRefl _))

/-- Literal arithmetic graph of the original binary addition program. -/
theorem actualPlusLaw : Derives false
    (.imp (graph plus (pairTerms (v 13) (v 14)) (v 12)) (.eq (v 12) (.add (v 14) (v 13)))) :=
  plusBlockLaw

#print axioms actualPlusLaw
end Ground.Tuple.Edge.TraceArithmetic
