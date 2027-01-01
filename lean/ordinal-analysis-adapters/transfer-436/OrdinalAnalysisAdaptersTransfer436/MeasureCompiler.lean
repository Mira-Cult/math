import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.TupleComparison

/-!
# Static compilation on certified comparisons of unary PR measures

Search terms · RCA₀ | WKL₀ | bounded-loop compiler | unary measure |
checked source domain | compiler output | small sequent | scope exclusion

The input is a binary PR expression and its literal restricted Hilbert
certificate. The constructor tree of the expression must be the designated
comparison of two applications of the same unary measure. This check is
intensional. The certificate is checked against that expression, while the
small induction is reconstructed from the recovered measure. No arbitrary
Hilbert tree normalization is assumed.
-/
set_option autoImplicit false

namespace Ground.MeasureCompiler
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates (presentation theoryName)
open Aperture.Bridge
open Source (Input Program compile)
open Source.Measure (pass admitted)

/-- The output contains exactly the bounded register program extracted
from the induction on the recovered measure, with its original test. -/
def model (p : Input) (c : Program) : Prop :=
  ∃ m : PR 1, p.1 = Small.below m ∧ c = Source.emit (Small.below m) (Small.descent m)

theorem passOn (m : PR 1) (d : L2Logic.ACA0.Certificate) :
    pass (Small.below m, d) = some (Small.descent m) := by
  unfold Source.Measure.pass
  simp [Source.Measure.recover]

theorem builds {wkl : Bool} {p : Input} (h : Source.accepted wkl p)
    {m : PR 1} (e : p.1 = Small.below m) :
    compile wkl pass p = some (Source.emit (Small.below m) (Small.descent m)) := by
  obtain ⟨q,d⟩ := p
  change q = _ at e
  subst q
  rw [compile, ite_eq_left ((Source.exact _ _).mpr h), passOn]
  rfl

theorem emitted {wkl : Bool} {p : Input} {c : Program}
    (h : compile wkl pass p = some c) : model p c := by
  obtain ⟨ok,m,e⟩ := (Source.Measure.domain wkl p).mp (by rw [h]; rfl)
  exact ⟨m,e,Option.some.inj (h.symm.trans (builds ok e))⟩

theorem ordinary (wkl : Bool) : ∃ p, admitted wkl p := by
  obtain ⟨d,h⟩ := Tuple.identityReader
  exact ⟨(Tuple.identityTest,d),(Source.exact _ _).mp (h wkl).1,.proj 0,rfl⟩

def key (wkl : Bool) : Adapters.AdapterKey :=
  ⟨theoryName wkl, "checked descent by a syntactically recognized unary PR measure", none⟩

abbrev StaticScope := Scope (Input → Option Program) (Input → Prop) Unmeasured

def scope (wkl : Bool) : StaticScope :=
  ⟨.component (presentation wkl), compile wkl pass, admitted wkl, .unmeasured, .host, none⟩

abbrev Exact (s : StaticScope) :=
  Capability.Reduction.CompilerExactDomain s.admitted s.presentation

def valid (s : StaticScope) (p : Input) (c : Program) : Prop :=
  s.admitted p ∧ model p c ∧ Cache.Total (test p.1) c.2 ∧
  ∀ f startup, Scheduled.Executes p.1 c.2 f startup

abbrev Sound (s : StaticScope) :=
  Capability.Reduction.CompilerOutputSound (valid s) s.presentation

instance exactDomain (wkl : Bool) : At (scope wkl) (key wkl) (Fixed (scope wkl) Exact) :=
  install _ _ _ (Source.Measure.domain wkl)

instance soundOutput (wkl : Bool) : At (scope wkl) (key wkl) (Fixed (scope wkl) Sound) :=
  install _ _ _ (by
    intro p c h
    change compile wkl pass p = some c at h
    obtain ⟨_,same,total⟩ := Source.Measure.correct wkl p c h
    rw [same] at total
    exact ⟨(Source.Measure.domain wkl p).mp (by rw [h]; rfl),
      emitted h,total,Source.executes h⟩)

theorem domain (wkl : Bool) :
    Capability.Reduction.CompilerExactDomain (admitted wkl) (compile wkl pass) :=
  Scoped.read (scope wkl) (key wkl) Exact

theorem output (wkl : Bool) :
    Capability.Reduction.CompilerOutputSound (valid (scope wkl)) (compile wkl pass) :=
  Scoped.read (scope wkl) (key wkl) Sound

/-- A real certificate witnesses the restriction, even at order type ω.
The bare comparison and the identity-wrapped comparison agree on all
numerical inputs by Tuple.identityAgrees. -/
theorem restricted (wkl : Bool) :
    ¬ Capability.Reduction.CompilerExactDomain (Source.accepted wkl) (compile wkl pass) :=
  fun d => Tuple.measureMisses wkl ((Source.domain_iff wkl pass).mp d)

/-- Changing a discovery key cannot widen the source family. -/
theorem noWiden (wkl : Bool) (k : Adapters.AdapterKey) :
    ¬ Nonempty (At { scope wkl with admitted := Source.accepted wkl }
      k (Fixed (scope wkl) Exact)) := by
  apply no_relabel
  intro e
  have same : admitted wkl = Source.accepted wkl := congrArg Scope.admitted e
  exact restricted wkl (same ▸ domain wkl)


/-! ## The actual query ceiling of this restricted family

Once a first value has been read, each passing comparison strictly
decreases its unary measure. At most one additional answer can fail.
The quantity here is the rank of the tree of *fresh replies* observed
in completed runs. It ignores private steps and countdown delays.
-/
noncomputable section
open scoped Ordinal
open OrdinalAnalysis.Chronological
open OrdinalAnalysisMathlib.ReadingRanks (rankRecursion)

/-- A numerical decrease suffices even if the function has repeated
values or its range omits arbitrarily many numbers. -/
theorem chronologicalBound (r : Nat → Nat → Prop) [DecidableRel r] (wf : WellFounded r)
    (μ : Nat → Nat) (down : ∀ y x, r y x → μ y < μ x) :
    let : WellFounded ((problem r).step (strategy r)) :=
      ReadingAdversary.correct_wf (correct r wf)
    WellFounded.rank ((problem r).step (strategy r)) [] ≤ ω := by
  let : WellFounded ((problem r).step (strategy r)) :=
    ReadingAdversary.correct_wf (correct r wf)
  have cut := rankRecursion ((problem r).step (strategy r))
  have suffix (x : Nat) : ∀ t, Last t x →
      WellFounded.rank ((problem r).step (strategy r)) t ≤ (↑(μ x + 1) : Ordinal) := by
    induction x using wf.induction with
    | h x ih =>
      intro t last
      apply (cut.exact t _).mpr
      rintro _ ⟨f,q,_,req,rfl⟩
      have eq := request_index r t req
      subst q
      let y := f t.length
      let u := t ++ [(one t.length,[y])]
      change Order.succ (WellFounded.rank _ u) ≤ _
      rw [Order.succ_le_iff]
      by_cases pass : r y x
      · apply lt_of_le_of_lt (ih y pass u (append_last t y))
        exact Nat.cast_lt.mpr (Nat.succ_lt_succ (down y x pass))
      · have done : strategy r u = .answer (t.length+1-2) := by
          simpa [u,pass] using after_reply r last y
        apply lt_of_le_of_lt (terminal_zero cut (fun _ => zero_le) done).forward
        simpa only [Nat.cast_zero] using (show (↑(0 : Nat) : Ordinal.{0}) < ↑(μ x + 1) from Nat.cast_lt.mpr (Nat.succ_pos _))
  apply (cut.exact [] ω).mpr
  rintro _ ⟨f,q,_,req,rfl⟩
  have eq := request_index r [] req
  subst q
  rw [Order.succ_le_iff]
  exact lt_of_le_of_lt (suffix (f 0) [(one 0,[f 0])] ⟨one 0,[],rfl⟩)
    (Ordinal.natCast_lt_omega0 _)

/-- In particular the input type of the measured rank contains an
actual successful compilation of a literal source certificate. -/
structure Success (wkl : Bool) where
  source : Input
  program : Program
  built : compile wkl pass source = some program

variable {wkl : Bool}

def Success.moves (s : Success wkl) :=
  Cache.queryStep (test s.source.1) s.program.2

theorem Success.observed (s : Success wkl) :
    s.moves = (problem (Cache.edge (test s.source.1))).step
      (strategy (Cache.edge (test s.source.1))) :=
  Cache.queryStep_eq (output wkl _ _ s.built).2.2.1

theorem Success.accepted (s : Success wkl) : Source.accepted wkl s.source :=
  (Source.Measure.correct wkl _ _ s.built).1

instance Success.wf (s : Success wkl) : WellFounded s.moves := by
  rw [s.observed]
  exact ReadingAdversary.correct_wf (correct _ (Source.wellFounded s.accepted))

def Success.rank (s : Success wkl) : Ordinal.{0} :=
  WellFounded.rank s.moves []

private theorem sameRank {r t : Cache.History → Cache.History → Prop}
    [WellFounded r] [WellFounded t] (e : r = t) :
    WellFounded.rank r [] = WellFounded.rank t [] := by
  cases e
  rfl

theorem Success.upper (s : Success wkl) : s.rank ≤ ω := by
  obtain ⟨m,e,_⟩ := emitted s.built
  let r := Cache.edge (test s.source.1)
  have wf : WellFounded r := Source.wellFounded s.accepted
  let : WellFounded ((problem r).step (strategy r)) :=
    ReadingAdversary.correct_wf (correct r wf)
  apply le_trans (le_of_eq (sameRank s.observed))
  apply chronologicalBound r wf (Aperture.Code.unary m)
  intro y x h
  change test s.source.1 y x = 1 at h
  rw [e] at h
  exact (Small.below_iff m y x).mp h

theorem attained (wkl : Bool) : ∃ s : Success wkl, s.rank = ω := by
  obtain ⟨d,h⟩ := Tuple.identityReader
  obtain ⟨c,built,_⟩ := (h wkl).2
  obtain ⟨ok,e⟩ := Tuple.identityRank built
  let s : Success wkl := ⟨(Tuple.identityTest,d),c,built⟩
  let : WellFounded (Cache.queryStep (test (Tuple.predicate 0)) c.2) := Tuple.output_wf _ _ ok
  have same : s.moves = Cache.queryStep (test (Tuple.predicate 0)) c.2 :=
    congrArg (fun p => Cache.queryStep p c.2) Tuple.identityAgrees
  exact ⟨s,(sameRank same).trans e⟩

def queries (wkl : Bool) :=
  Scope.measured (.component (presentation wkl)) (compile wkl pass,Cache.queryStep)
    ⟨(· ≤ ·),Success.rank (wkl := wkl),ω⟩ .host none

instance calibrated (wkl : Bool) : At (queries wkl) (key wkl) (Fixed (queries wkl) Supremum) :=
  install _ _ _ (by
    constructor
    intro a
    constructor
    · intro h s
      exact le_trans s.upper h
    · intro h
      obtain ⟨s,e⟩ := attained wkl
      exact le_trans (le_of_eq e.symm) (h s))

theorem supremum (wkl : Bool) :
    Capability.Calibration.SupremumCalibration (· ≤ ·) (Success.rank (wkl := wkl)) ω :=
  Scoped.read (queries wkl) (key wkl) Supremum

instance queryUpper (wkl : Bool) : At (queries wkl) (key wkl) (Fixed (queries wkl) Upper) :=
  Scoped.upper _ _ (show (ω : Ordinal.{0}) ≤ ω from le_rfl)

instance queryLeast (wkl : Bool) : At (queries wkl) (key wkl) (Fixed (queries wkl) Least) :=
  Scoped.least _ _

theorem upper (wkl : Bool) :
    Capability.Calibration.SupremumUpperBound (· ≤ ·) (Success.rank (wkl := wkl)) ω :=
  Scoped.read (queries wkl) (key wkl) Upper

theorem least (wkl : Bool) :
    Capability.Calibration.SupremumLeast (· ≤ ·) (Success.rank (wkl := wkl)) ω :=
  Scoped.read (queries wkl) (key wkl) Least

theorem notOmegaOmega (wkl : Bool) :
    ¬ Capability.Calibration.SupremumCalibration (· ≤ ·)
      (Success.rank (wkl := wkl)) (ω ^ ω) := by
  intro h
  have le := (h.exact ω).mpr (fun s => s.upper)
  have gt : (ω : Ordinal.{0}) < ω ^ ω := by
    simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
      (show (1 : Ordinal.{0}) < ω from Ordinal.one_lt_omega0)
  exact (not_le_of_gt gt) le

end
end Ground.MeasureCompiler
