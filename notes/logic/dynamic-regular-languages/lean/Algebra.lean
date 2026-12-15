module

public import Regular
public import Algebra.Recognition
public import Algebra.Separator

/-!
# The upper inclusion in BTVZ26, Conjecture 37 fails

Here `true` denotes the letter a and `false` the letter b. The language
avoiding adjacent aa admits a single-edit unary existential program.
Its syntactic ordered monoid cannot divide a semidirect product with a
static Σ₂[<] first factor and a finite group second factor.

The syntax, ordered division and semidirect product conventions are in
`Algebra.Static`, `Algebra.Order` and `Algebra.Cascade`. The syntactic
order uses every left and right context. We do not address the lower
inclusion of the conjecture here.
-/

@[expose] public section

namespace UnaryDyn

section

variable {M G : Type} [Monoid M] [PartialOrder M] [Group G] [Finite G]
  [MulDistribMulAction G M]

/-- The contradiction uses only bounded deletion in the first factor.
It needs no monotonicity hypothesis on the action. -/
theorem no_aa_not_cascade (G : Type) [Group G] [Finite G] [MulDistribMulAction G M]
    (hp : Protectable M) : ¬ Recognizes (Cascade M G) (avoidsDouble true) := by
  rintro ⟨f, U, hU, hrec⟩
  obtain ⟨k, hk⟩ := hp
  let e := orderOf (f false).snd
  have he : 0 < e := orderOf_pos _
  let w := separatingWord e k
  have hyes : letterProd f (w.map Prod.snd) ∈ U :=
    (hrec _).mp (separating_good e k he)
  -- Each entire b-block has a different positive tag. Choose one that
  -- the annotated sequence did not have to protect.
  obtain ⟨S, hs, hS⟩ := hk (annotate f 1 w)
  obtain ⟨u, t, j, keep, hw, hkeep, hu, hj, ht, hbad⟩ :=
    separating_bad e k he S hs
  let v := List.replicate e (j, false)
  have hv : ∀ p ∈ v, keep p.1 = false := by
    intro p ph
    rw [List.eq_of_mem_replicate ph]
    exact hj
  have hg : groupVal f v = 1 := by
    rw [groupVal_replicate]
    exact pow_orderOf_eq_one _
  obtain ⟨hg', ha⟩ := cascade_delete f w u v t keep hw hu hv ht hg
  have hdel : w.filter (fun p => keep p.1) = u ++ t := by
    have hnil : v.filter (fun p => keep p.1) = [] :=
      List.filter_eq_nil_iff.mpr fun p ph => by simp [hv p ph]
    rw [show w = u ++ v ++ t from hw, List.filter_append, List.filter_append,
      List.filter_eq_self.mpr hu, hnil, List.filter_eq_self.mpr ht, List.append_nil]
  -- Multiplication of the remaining annotations only increases in the
  -- first coordinate, and the group coordinate is unchanged.
  have hle : letterProd f (w.map Prod.snd) ≤ letterProd f ((u ++ t).map Prod.snd) := by
    rw [← hdel, letterProd, letterProd, cascade_prod, cascade_prod, hg', ha]
    exact ⟨hS keep hkeep, rfl⟩
  exact hbad ((hrec _).mpr (hU hle hyes))

/-- Allowing a monotone quotient of an ordered submonoid does not help. -/
theorem no_aa_not_divisor {N : Type} [Monoid N] [PartialOrder N]
    (hp : Protectable M) (d : OrderDivides N (Cascade M G)) :
    ¬ Recognizes N (avoidsDouble true) :=
  fun h => no_aa_not_cascade G hp (d.recognizes h)

end

/-- Direct nonmembership for the canonical all-context syntactic monoid. -/
theorem no_aa_not_sigmaTwoGroup : ¬ SigmaTwoGroup (avoidsDouble true) := by
  rintro ⟨M, G, _, _, _, _, _, _, hM, _, d⟩
  exact no_aa_not_divisor hM.protectable d (synLetter_spec _).recognizes

theorem no_aa_regular : (avoidsDouble true).IsRegular :=
  ⟨Option Bool, inferInstance, avoidDFA true, avoidDFA_accepts true⟩

/-- A single regular binary language separates the two classes. -/
theorem no_aa_separates :
    (avoidsDouble true).IsRegular ∧ UnaryExistential (avoidsDouble true) 2 ∧
      ¬ SigmaTwoGroup (avoidsDouble true) :=
  ⟨no_aa_regular, no_aa, no_aa_not_sigmaTwoGroup⟩

/-- Even the binary-alphabet upper inclusion is false. -/
theorem conjecture37_upper_fails :
    ¬ ∀ L : Language Bool, L.IsRegular → (∃ k, UnaryExistential L k) → SigmaTwoGroup L :=
  fun h => no_aa_not_sigmaTwoGroup (h _ no_aa_regular ⟨2, no_aa⟩)

end UnaryDyn
