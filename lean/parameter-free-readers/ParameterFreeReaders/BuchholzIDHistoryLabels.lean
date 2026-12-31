import ParameterFreeReaders.BuchholzIDHistoryTraversal

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

/-- Reusing a source path in a longer finite history preserves every
already selected numerical proof step, including retained old marks. -/
theorem PlanPath.appendHistory {B truth r xs m k} {s t : LegalNormalizedState B truth}
    {ns : List Nat} (h : PlanPath B truth xs s ns t)
    (ss : HistoryState B truth r xs m k) (he : ss.source=s)
    (hB : B.scoped) (hOp : B.operator 0=accessibilityOperator r)
    (hx : HistoryValid truth r xs) (ys : List Nat) :
    PlanPath B truth (xs++ys) s ns t := by
  induction h generalizing ss with
  | same s => exact .same s
  | @step s n c ns t hp hs rest ih =>
    have hplan : ss.plan=some n := by simpa [HistoryState.plan,he] using hp
    have hm := ss.principalMarked hB
    rw [he] at hm
    have hnew := historyPlanSomeAppend truth r xs ys _ _ hp hm
    let next := ss.follow hB hOp hx n hplan
    have hsrc : next.next.source=c.next := by
      -- compare actual step outcomes rather than logical witness data
      have hw : (ss.source.step n).map LegalChild.next = some next.next.source := by
        rw [next.stepEq,next.sourceEq]; rfl
      rw [he,hs] at hw
      exact (Option.some.inj hw).symm
    exact .step hnew hs (ih next.next hsrc)

/-- Deterministic completed plan paths extend any finite prefix of
the same plan. A prefix need not already be a suspended state. -/
theorem PlanPath.completedExtends {B truth xs} {s t u : LegalNormalizedState B truth}
    {ns ms : List Nat} (h : PlanPath B truth xs s ns t)
    (g : PlanPath B truth xs s ms u)
    (hu : historyPlan truth xs (u.raw.proof.expose B truth)=none) :
    ∃ tail,ms=ns++tail ∧ PlanPath B truth xs t tail u := by
  induction h generalizing ms u with
  | same s => exact ⟨ms,rfl,g⟩
  | step hp hs rest ih =>
    cases g with
    | same s => rw [hp] at hu; cases hu
    | step hp' hs' rest' =>
      have hn := Option.some.inj (hp.symm.trans hp')
      subst hn
      have hc := Option.some.inj (hs.symm.trans hs')
      subst hc
      obtain ⟨tail,ht,htail⟩ := ih rest' hu
      exact ⟨tail,by rw [ht]; rfl,htail⟩

theorem PlanPath.strictNonempty {B truth xs} {s t : LegalNormalizedState B truth}
    {ns : List Nat} (h : PlanPath B truth xs s ns t) (hn : ns≠[]) :
    LT t.raw.term s.raw.term := by
  cases h with
  | same => contradiction
  | step hp hs rest =>
    rcases rest.bound with he|hlt
    · rw [he]
      exact LegalChild.strict _
    · exact trans hlt (LegalChild.strict _)

/-- The final state after an extension has strictly smaller term than
the suspended state of the old path. The proof uses deterministic
prefix coherence and at least one resumed actual numerical step. -/
theorem HistoryResult.strictAppend {B truth r xs m k}
    {s : HistoryState B truth r xs m k} (o : HistoryResult s)
    {s' : HistoryState B truth r (xs++[y]) m k} (o' : HistoryResult s')
    (he : s'.source=s.source)
    (hB : B.scoped) (hOp : B.operator 0=accessibilityOperator r)
    (hx : HistoryValid truth r xs) :
    LT o'.final.source.raw.term o.final.source.raw.term := by
  have hprefix := o.traversed.appendHistory s rfl hB hOp hx [y]
  have hnew := o'.traversed
  rw [he] at hnew
  obtain ⟨tail,ht,htail⟩ := hprefix.completedExtends hnew o'.stopped
  apply htail.strictNonempty
  intro hn
  subst tail
  have heq : o.final.source=o'.final.source := by have he := htail.walk; exact Option.some.inj he
  have hresume := (o.suspended hB hOp hx).resume truth y
  have hstop := o'.stopped
  change historyPlan truth (xs++[y]) (o'.final.source.raw.proof.expose B truth)=none at hstop
  rw [←heq] at hstop
  rw [hresume] at hstop
  cases hstop

theorem pointSequentClosed (x : Nat) : ∀ p∈[pointAtom x],p.free=[] := by
  intro p hp
  have he := List.mem_singleton.mp hp
  subst p
  rfl

theorem pointSequentPositive (x : Nat) : Sequent.positive [pointAtom x] 0 := by
  intro p hp
  have he := List.mem_singleton.mp hp
  subst p
  exact Or.inr ⟨rfl,rfl⟩

theorem Bank.accessibilityNonempty (B : Bank) (r : Nat) (hOp : B.operator 0=accessibilityOperator r) :
    0<B.operators.length := by
  cases B with
  | mk ops h =>
    cases ops with
    | nil => cases hOp
    | cons => simp

/-- Compile the given ordinary finite proof of P(x0) once. Changing
the finite supplied path changes only the marked traversal context,
not the normalized proof or root label. -/
def initialHistoryState (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r x0 : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom x0]) (xs : List Nat)
    (hx : x0∈xs) :
    HistoryState B truth r xs B.operators.length (3+d.compileClosed.degree) :=
  let h := d.compileClosedCorrect hB (pointSequentClosed x0)
  let s := compileLegal B truth B.operators.length (B.accessibilityNonempty r hOp) d.compileClosed h.1 h.2.2.2.2
  ⟨s,normalizedIndex B truth d.compileClosed h.2.2.1 h.2.1
      (Sequent.positive_sub (pointSequentPositive x0) h.2.2.2.1),
    by
      have hp : MarkedSequent truth r xs [pointAtom x0] := MarkedSequent.single (.point x0 hx)
      change MarkedSequent truth r xs ((EIter d.compileClosed.degree d.compileClosed).sequent B)
      rw [EIterSequent]
      exact hp.sub h.2.2.2.1,
    by
      have hb := compileRawRootBound B truth B.operators.length (B.accessibilityNonempty r hOp)
        d.compileClosed h.1 h.2.2.2.2
      change LT s.raw.term (D 0 (wrapIter B.operators.length d.compileClosed.degree
        (Buchholz.B B.operators.length 3))) at hb
      rw [wrapIterB] at hb
      exact hb⟩

def historyLabel (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r x0 : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom x0]) (xs : List Nat)
    (hx : x0∈xs) (hpath : HistoryValid truth r xs) : Term :=
  ((initialHistoryState B hB truth r x0 hOp d xs hx).run (B.accessibilityNonempty r hOp) hB hOp hpath).final.source.raw.term

theorem historyLabelLegal (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r x0 : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom x0]) (xs : List Nat)
    (hx : x0∈xs) (hpath : HistoryValid truth r xs) :
    Legal (historyLabel B hB truth r x0 hOp d xs hx hpath) ∧
      LT (historyLabel B hB truth r x0 hOp d xs hx hpath) (D 1 .zero) ∧
      LT (historyLabel B hB truth r x0 hOp d xs hx hpath)
        (D 0 (Buchholz.B B.operators.length (3+d.compileClosed.degree))) :=
  let o := (initialHistoryState B hB truth r x0 hOp d xs hx).run (B.accessibilityNonempty r hOp) hB hOp hpath
  ⟨o.final.source.legal,o.final.source.countable,o.final.bound⟩

/-- Actual finite-ID proof to conventional recursive descending labels
on all supplied paths of its accessibility relation. In particular the
label is independent of the future reply. No inference-tree fairness
or proof-certification search is assumed. -/
theorem historyLabelStrict (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (r x0 : Nat) (hOp : B.operator 0=accessibilityOperator r)
    (d : StandardProof B truth [pointAtom x0]) (xs : List Nat) (y : Nat)
    (hx : x0∈xs) (hpath : HistoryValid truth r xs)
    (hpath' : HistoryValid truth r (xs++[y])) :
    LT (historyLabel B hB truth r x0 hOp d (xs++[y]) (List.mem_append.mpr (Or.inl hx)) hpath')
      (historyLabel B hB truth r x0 hOp d xs hx hpath) := by
  unfold historyLabel
  exact HistoryResult.strictAppend _ _ rfl hB hOp hpath

#print axioms historyLabelLegal
#print axioms historyLabelStrict

end ParameterFreeReaders.Buchholz.ID
