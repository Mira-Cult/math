import ArithmeticCoding.SmallExtraction
import OrdinalAnalysisAdaptersGroundReader436.DescentSource
import OrdinalAnalysisMathlib.CacheService
import Mathlib.SetTheory.Ordinal.Principal
import ArithmeticCoding.PrimitiveOps
import Mathlib.SetTheory.Ordinal.Exponential
import OrdinalAnalysisMathlib.ReadingRanks

/-!
Search terms · finite tuple comparison | chronological query rank | first failed
edge | bounded loop sharpness | Cantor pairing | finite delay countdown.

The ground-script compiler, §4. Parameter n counts *additional* coordinates
after the first. The strategy here is the actual chronological one, with
every reply available. Rank concerns the tree of these queries. Proving
that each of these predicates has a certificate in an object theory is a
separate obligation.
-/
set_option autoImplicit false

namespace Ground.Tuple
open Aperture Aperture.Bridge Aperture.Code
open OrdinalAnalysis OrdinalAnalysisMathlib.ReadingRanks
open Ordinal
open scoped Ordinal

/-- Insert a leading coordinate using the arithmetic language's own
diagonal pairing. Domain and range are the full set of naturals. -/
def lex (p : PR 2) : PR 2 :=
  let y := one first (.proj 0 : PR 2)
  let x := one first (.proj 1 : PR 2)
  ltIf y x (inc .zero)
    (eqIf y x (two p (one second (.proj 0)) (one second (.proj 1))) .zero)

def predicate : Nat → PR 2
  | 0 => ltIf (.proj 0) (.proj 1) (inc .zero) .zero
  | n+1 => lex (predicate n)

def before (n y x : Nat) : Prop := test (predicate n) y x = 1

instance dec (n : Nat) : DecidableRel (before n) :=
  fun y x => inferInstanceAs (Decidable (test (predicate n) y x = 1))

theorem test_zero (y x : Nat) : test (predicate 0) y x = if y < x then 1 else 0 := by
  rw [predicate, test, runLt]
  rfl

theorem test_succ (n y x : Nat) :
    test (predicate (n+1)) y x =
      if (Batch.decode y).1 < (Batch.decode x).1 then 1
      else if (Batch.decode y).1 = (Batch.decode x).1
        then test (predicate n) (Batch.decode y).2 (Batch.decode x).2 else 0 := by
  rw [predicate, lex, test]
  rw [runLt, runEq, runOne, runOne, runFirst, runFirst, runTwo, runOne, runOne,
      runSecond, runSecond]
  rfl

theorem bit (n y x : Nat) :
    test (predicate n) y x = 0 ∨ test (predicate n) y x = 1 := by
  induction n generalizing y x with
  | zero => rw [test_zero]; split <;> simp
  | succ n ih =>
    rw [test_succ]
    split
    · exact .inr rfl
    split
    · exact ih _ _
    · exact .inl rfl

theorem before_zero : before 0 = ((· < ·) : Nat → Nat → Prop) := by
  funext y x
  simp [before, test_zero]

theorem before_succ (n y x : Nat) :
    before (n+1) y x ↔
      Prod.Lex (· < ·) (before n) (Batch.decode y) (Batch.decode x) := by
  rw [Prod.lex_def, before, test_succ]
  split
  · exact iff_of_true rfl (.inl ‹_›)
  next h =>
    rw [or_iff_right h]
    split
    · exact ⟨fun h' => ⟨‹_›,h'⟩, And.right⟩
    next h' => simp [h']

/-- The same product argument as ReadingOrders.productIso, now for the
specific pair operation used by the binary proof-language predicate. -/
def productIso (n : Nat) : before (n+1) ≃r Prod.Lex ((· < ·) : Nat → Nat → Prop) (before n) where
  toEquiv := ⟨Batch.decode, fun a => Batch.encode a.1 a.2, Batch.encoded,
    fun ⟨a,b⟩ => Batch.decoded a b⟩
  map_rel_iff' := (before_succ n _ _).symm

instance ordered (n : Nat) : IsWellOrder Nat (before n) := by
  induction n with
  | zero => rw [before_zero]; infer_instance
  | succ n ih =>
    let := ih
    exact (productIso n).toRelEmbedding.isWellOrder

theorem orderType (n : Nat) :
    Ordinal.type (before n) = ω ^ ((n+1 : Nat) : Ordinal.{0}) := by
  induction n with
  | zero =>
    have hz : Ordinal.type (before 0) = ω := by
      exact (show before 0 ≃r ((· < ·) : Nat → Nat → Prop) from
        ⟨Equiv.refl _, by simp [before_zero]⟩).ordinalType_congr.trans type_nat_lt
    simpa using hz
  | succ n ih =>
    rw [(productIso n).ordinalType_congr, type_prod_lex, type_nat_lt, ih,
      Nat.cast_succ (n+1), opow_add_one]

abbrev Transcript (n : Nat) := (Chronological.problem (before n)).Transcript
abbrev query (n : Nat) := (Chronological.problem (before n)).step
  (Chronological.strategy (before n))

instance queryWF (n : Nat) : WellFounded (query n) :=
  ReadingAdversary.correct_wf (Chronological.correct (before n) IsWellOrder.wf)

theorem rank (n : Nat) :
    WellFounded.rank (query n) [] = ω ^ ((n+1 : Nat) : Ordinal.{0}) := by
  refine (chronological (before n) ?_).trans (orderType n)
  rw [orderType]
  conv_lhs => rw [← opow_one ω]
  exact opow_le_opow_right omega0_pos (by exact_mod_cast Nat.succ_pos n)

theorem below (n : Nat) : WellFounded.rank (query n) [] < ω ^ ω := by
  rw [rank]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)

theorem cofinal (a : Ordinal.{0}) (h : a < ω ^ ω) :
    ∃ n, a < WellFounded.rank (query n) [] := by
  obtain ⟨c,hc,ac⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp hc
  refine ⟨n, ?_⟩
  rw [rank]
  exact ac.trans_le (opow_le_opow_right omega0_pos (by exact_mod_cast Nat.le_succ n))

theorem supremum : (⨆ n, WellFounded.rank (query n) []) = ω ^ ω := by
  apply le_antisymm (Ordinal.iSup_le (fun n => (below n).le))
  by_contra! h
  obtain ⟨n,hn⟩ := cofinal _ h
  exact hn.not_ge (Ordinal.le_iSup _ n)

/-- Arbitrary finite forced work after each reply and at startup preserves
the supremum over the dimensions. No bound independent of the reply is
assumed for the duration of a forced stretch. -/
abbrev Delays (n : Nat) := Transcript n → Transcript n → Nat

noncomputable def delayed (n : Nat) (delay : Delays n) (startup : Nat) : Ordinal.{0} :=
  let : WellFounded (PrivateWork.Step (query n) delay) := PrivateWork.wf (queryWF n) delay
  WellFounded.rank (PrivateWork.Step (query n) delay) ([],startup)

theorem delayed_bounds (n : Nat) (delay : Delays n) (startup : Nat) :
    WellFounded.rank (query n) [] ≤ delayed n delay startup ∧
    delayed n delay startup < ω ^ ω := by
  let : WellFounded (PrivateWork.Step (query n) delay) := PrivateWork.wf (queryWF n) delay
  have b := privateBounds (query n) delay []
  constructor
  · unfold delayed
    rw [privateDelay]
    exact b.1.trans le_self_add
  · apply (b.2 startup).trans_lt
    apply isPrincipal_add_omega0_opow
    · rw [rank, ← opow_one_add]
      apply (opow_lt_opow_iff_right one_lt_omega0).mpr
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact natCast_lt_omega0 _
    · exact (natCast_lt_omega0 startup).trans_le (by
        conv_lhs => rw [← opow_one ω]
        exact opow_le_opow_right omega0_pos one_lt_omega0.le)

theorem delayed_supremum (delay : ∀ n, Delays n) (startup : Nat → Nat) :
    (⨆ n, delayed n (delay n) (startup n)) = ω ^ ω := by
  apply le_antisymm (Ordinal.iSup_le (fun n => (delayed_bounds n _ _).2.le))
  rw [← supremum]
  exact Ordinal.iSup_le (fun n => (delayed_bounds n (delay n) (startup n)).1.trans
    (Ordinal.le_iSup (fun k => delayed k (delay k) (startup k)) n))

/-- Finite block endpoints of §4. The next coordinate is the head and
the remaining coordinates are decoded together in the tail. -/
def head (f : Nat → Nat) (i : Nat) := (Batch.decode (f i)).1
def tail (f : Nat → Nat) (i : Nat) := (Batch.decode (f i)).2

def endpoint : Nat → (Nat → Nat) → Nat → Nat
  | 0, f, i => i + f i + 1
  | n+1, f, i => (endpoint n (tail f))^[head f i + 1] i

def passing (n : Nat) (f : Nat → Nat) (i j : Nat) : Prop :=
  ∀ l, i ≤ l → l < j → before n (f (l+1)) (f l)

theorem drops {n : Nat} {f : Nat → Nat} {i j : Nat}
    (pass : passing (n+1) f i j) (bad : ¬ passing n (tail f) i j) : head f j < head f i := by
  have down (l : Nat) (il : i ≤ l) (lj : l < j) :
      head f (l+1) < head f l ∨
        head f (l+1) = head f l ∧ before n (tail f (l+1)) (tail f l) :=
    Prod.lex_def.mp ((before_succ n _ _).mp (pass l il lj))
  have mono (u v : Nat) (iu : i ≤ u) (uv : u ≤ v) (vj : v ≤ j) : head f v ≤ head f u := by
    induction v, uv using Nat.le_induction with
    | base => exact le_rfl
    | succ v uv ih =>
      have := ih (by omega)
      rcases down v (by omega) (by omega) with h | h
      · exact h.le.trans this
      · exact h.1.le.trans this
  by_contra! non
  apply bad
  intro l il lj
  rcases down l il lj with h | h
  · have := mono i l le_rfl il (by omega)
    have := mono (l+1) j (by omega) lj le_rfl
    omega
  · exact h.2

theorem endpoint_spec (n : Nat) (f : Nat → Nat) (i : Nat) :
    i < endpoint n f i ∧ ¬ passing n f i (endpoint n f i) := by
  induction n generalizing i f with
  | zero =>
    rw [endpoint]
    refine ⟨by omega,fun h => ?_⟩
    have bound (k : Nat) (hk : k ≤ f i + 1) : f (i+k) + k ≤ f i := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h' := h (i+k) (by omega) (by omega)
        rw [before_zero] at h'
        rw [← Nat.add_assoc i k 1]
        have := ih (by omega)
        omega
    have := bound _ le_rfl
    omega
  | succ n ih =>
    let block (k : Nat) := (endpoint n (tail f))^[k] i
    have ext (k : Nat) : block (k+1) = endpoint n (tail f) (block k) :=
      Function.iterate_succ_apply' _ _ _
    have inc : StrictMono block :=
      strictMono_nat_of_lt_succ fun k => (ih (tail f) (block k)).1.trans_eq (ext k).symm
    let count := head f i + 1
    rw [endpoint]
    refine ⟨inc (show 0 < count from Nat.succ_pos _),fun h => ?_⟩
    have down (k : Nat) (hk : k < count) : head f (block (k+1)) < head f (block k) := by
      apply drops (n := n)
      · exact fun l hl lh => h l ((inc.monotone (Nat.zero_le k)).trans hl)
          (lh.trans_le (inc.monotone hk))
      · rw [ext]; exact (ih _ _).2
    have bound (k : Nat) (hk : k ≤ count) : head f (block k) + k ≤ head f i := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have := ih (by omega)
        have := down k hk
        omega
    have := bound count le_rfl
    unfold count at this
    omega

/- Construct the endpoints by relative primitive recursion. In particular
the bound comes from finite syntax before a stream is supplied. -/
open Small.Op

def projectTail {m} : RPR m → RPR m
  | .zero => .zero
  | .succ => .succ
  | .proj i => .proj i
  | .ask => right .ask
  | .comp a b => .comp (projectTail a) (fun i => projectTail (b i))
  | .recN a b => .recN (projectTail a) (projectTail b)

theorem eval_projectTail {m} (p : RPR m) (f : Nat → Nat) (v : Fin m → Nat) :
    (projectTail p).eval f v = p.eval (tail f) v := by
  induction p with
  | zero | succ | proj => rfl
  | ask => rw [projectTail, evRight]; rfl
  | comp g args ih ihs => simp only [projectTail, RPR.eval, ih, ihs]
  | recN b s ihb ihs => simp only [projectTail, RPR.eval, ihb, ihs]

def iteration (w : RPR 1) : RPR 2 := .recN (.proj 0) (app w (.proj 0))

theorem eval_iteration (w : RPR 1) (f : Nat → Nat) (k i : Nat) :
    run (iteration w) f k i = (val w f)^[k] i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (app w (.proj 0 : RPR 3)).eval f
        (cons (run (iteration w) f k i) (cons k (cons i Fin.elim0))) = _
    rw [evApp,Function.iterate_succ_apply',← ih]
    rfl

def endpointTerm : Nat → RPR 1
  | 0 => app .succ (app₂ (.embed plus) .ask (.proj 0))
  | n+1 => app₂ (iteration (projectTail (endpointTerm n))) (app .succ (left .ask)) (.proj 0)

theorem eval_endpoint (n : Nat) (f : Nat → Nat) :
    val (endpointTerm n) f = endpoint n f := by
  induction n generalizing f with
  | zero =>
    funext i
    rw [endpoint, endpointTerm, val, evApp, evApp₂, run, RPR.embed_eval]
    exact congrArg Nat.succ (runPlus (f i) i)
  | succ n ih =>
    funext i
    rw [endpoint, endpointTerm, val, evApp₂, eval_iteration, evApp, evLeft]
    have eq : val (projectTail (endpointTerm n)) f = endpoint n (tail f) := by
      funext k
      rw [val,eval_projectTail]
      exact congrFun (ih (tail f)) k
    rw [eq]
    rfl

def witness (n : Nat) : RPR 0 := app (endpointTerm n) .zero
def reader (n : Nat) := (witness n).compile

theorem total (n : Nat) : Cache.Total (test (predicate n)) (reader n) := by
  intro f
  apply Cache.through
  rw [reader, RPR.compile_eval, witness, evApp, eval_endpoint]
  have h := (endpoint_spec n f 0).2
  unfold passing at h
  push Not at h
  obtain ⟨l,_,lt,bad⟩ := h
  exact ⟨l,lt.le,bad⟩

theorem observed (n : Nat) : Cache.queryStep (test (predicate n)) (reader n) = query n :=
  Cache.queryStep_eq (total n)

/-- A different bounded implementation with the same exact first-failure
behavior induces precisely the same observed query tree. -/
theorem output_wf (n : Nat) (c : Ground.Code 0) (h : Cache.Total (test (predicate n)) c) :
    WellFounded (Cache.queryStep (test (predicate n)) c) := by
  rw [Cache.queryStep_eq h]
  exact queryWF n

noncomputable def outputRank (n : Nat) (c : Ground.Code 0)
    (h : Cache.Total (test (predicate n)) c) : Ordinal.{0} :=
  let : WellFounded (Cache.queryStep (test (predicate n)) c) := output_wf n c h
  WellFounded.rank (Cache.queryStep (test (predicate n)) c) []

private theorem rank_eq_of_eq {r s : Cache.History → Cache.History → Prop}
    [WellFounded r] [WellFounded s] (h : r = s) :
    WellFounded.rank r [] = WellFounded.rank s [] := by
  cases h
  rfl

theorem outputRank_eq (n : Nat) (c : Ground.Code 0)
    (h : Cache.Total (test (predicate n)) c) :
    outputRank n c h = WellFounded.rank (query n) [] := by
  let : WellFounded (Cache.queryStep (test (predicate n)) c) := output_wf n c h
  exact rank_eq_of_eq (r := Cache.queryStep (test (predicate n)) c) (s := query n)
    (Cache.queryStep_eq h)

noncomputable def recordedRank (n : Nat) := outputRank n (reader n) (total n)

theorem recordedRank_eq (n : Nat) : recordedRank n = ω ^ ((n+1 : Nat) : Ordinal.{0}) :=
  (outputRank_eq n _ (total n)).trans (rank n)

/-- The measured family consists of concrete compiled bounded readers.
No premise on the supply of derivations is needed at this scope. -/
theorem calibrated : Capability.Calibration.SupremumCalibration (· ≤ ·) recordedRank (ω ^ ω) where
  exact a := by
    rw [← supremum, Ordinal.iSup_le_iff]
    simp only [recordedRank, outputRank_eq]

/-- Transfer to the full compiler's image requires two distinct inputs:
certificates in the actual restricted calculus at every dimension, and
coverage of the syntactic pass. The register program need not coincide
with the independently written endpoint program above. -/
theorem checked_cofinal (wkl : Bool)
    (supply : ∀ n, ∃ pf, Source.check wkl (predicate n, pf) = true)
    (pass : Source.Pass) (coverage : Source.Covers wkl pass)
    (a : Ordinal.{0}) (h : a < ω ^ ω) :
    ∃ n pf c, ∃ ok : Cache.Total (test (predicate n)) c,
      Source.check wkl (predicate n,pf) = true ∧
      Source.compile wkl pass (predicate n,pf) = some (predicate n,c) ∧
      a < outputRank n c ok := by
  obtain ⟨n,hn⟩ := cofinal a h
  obtain ⟨pf,hp⟩ := supply n
  have accepted := (Source.exact _ _).mp hp
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (coverage _ accepted)
  refine ⟨n,pf,_,Source.emitted (predicate n) d,hp,?_,?_⟩
  · rw [Source.compile,ite_eq_left hp,hd]
    rfl
  · rw [outputRank_eq]
    exact hn

end Ground.Tuple
