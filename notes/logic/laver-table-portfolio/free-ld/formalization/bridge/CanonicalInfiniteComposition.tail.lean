namespace LaverTools.FiniteLD

theorem rankComp_one_right {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a : Rank n) : rankComp op a (top n)=a := by
  unfold rankComp
  have ht : cycle (top n)=first n := by simp [cycle,top]
  rw [ht,L.gen,back_cycle]

theorem rankComp_one_left {n : Nat} {op : Rank n → Rank n → Rank n}
    (L : Laws op) (a : Rank n) : rankComp op (top n) a=a := by
  unfold rankComp
  rw [top_row L,back_cycle]

namespace Doubling

theorem GoodRow.comp_one (a : GoodRow) : a.comp GoodRow.one=a :=
  Subtype.ext (CoherentRows.ext' (fun e => rankComp_one_right (canonical_laws e) (a.val.a e)))

theorem GoodRow.one_comp (a : GoodRow) : GoodRow.one.comp a=a :=
  Subtype.ext (CoherentRows.ext' (fun e => rankComp_one_left (canonical_laws e) (a.val.a e)))

theorem GoodRow.comp_assoc (a b c : GoodRow) :
    (a.comp b).comp c=a.comp (b.comp c) :=
  Subtype.ext (CoherentRows.ext' (fun e => rankComp_assoc (canonical_laws e) (a.val.a e) (b.val.a e) (c.val.a e)))

theorem GoodRow.tr_comp (e : Nat) {a b c d : GoodRow}
    (h : GoodRow.tr e a b) (k : GoodRow.tr e c d) :
    GoodRow.tr e (a.comp c) (b.comp d) := by
  change rankComp (canonical e) (a.val.a e) (c.val.a e)=rankComp (canonical e) (b.val.a e) (d.val.a e)
  rw [show a.val.a e=b.val.a e from h,show c.val.a e=d.val.a e from k]

/-- Ordered prefix: factors of smaller index act on the left, later factors
    on the right. The finite prefix itself is always good. -/
def prefixProduct (F : Nat → GoodRow) : Nat → GoodRow
  | 0 => GoodRow.one
  | n+1 => (prefixProduct F n).comp (F n)

/-- Explicit high-factor guard: late factors are identity on finite cuts and
    fix input ranks strictly smaller than their index. -/
structure LateFactors (F : Nat → GoodRow) : Prop where
  trace : ∀ e i, e≤i → GoodRow.tr e (F i) GoodRow.one
  fixes : ∀ x i, x<i → (F i).J x=x

theorem prefix_trace_stable (F : Nat → GoodRow) (H : LateFactors F)
    (e n : Nat) (hn : e≤n) :
    GoodRow.tr e (prefixProduct F n) (prefixProduct F e) := by
  induction n with
  | zero =>
    have h : e=0 := by omega
    subst e
    rfl
  | succ n ih =>
    by_cases h : e=n+1
    · rw [h]; rfl
    · have h0 := ih (by omega)
      have ht := GoodRow.tr_comp e h0 (H.trace e n (by omega))
      rw [(prefixProduct F e).comp_one] at ht
      exact ht

theorem prefix_action_stable (F : Nat → GoodRow) (H : LateFactors F)
    (x n : Nat) (hn : x+1≤n) :
    (prefixProduct F n).J x=(prefixProduct F (x+1)).J x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=x
    · rw [h]
    · have h0 := ih (by omega)
      change ((prefixProduct F n).comp (F n)).J x=_
      have hc := canonicalGoodAlgebra.comp_action (prefixProduct F n) (F n) x
      change ((prefixProduct F n).comp (F n)).J x=(prefixProduct F n).J ((F n).J x) at hc
      rw [hc,H.fixes x n (by omega),h0]

/-- Coherent infinite right-ordered composition, constructed from the exact
    finite products truncated at each cut. -/
def infiniteProductRows (F : Nat → GoodRow) (H : LateFactors F) : CoherentRows where
  a := fun e => (prefixProduct F e).val.a e
  adjacent := fun e => by
    exact ((prefixProduct F (e+1)).val.adjacent e).trans
      (prefix_trace_stable F H e (e+1) (by omega))

theorem CoherentRows.period_congr_cut (R S : CoherentRows) (n : Nat)
    (h : R.a n=S.a n) : R.periodExponent n=S.periodExponent n := by
  have P := (R.period_spec n).2
  have Q := (S.period_spec n).2
  rw [h] at P
  have heq := first_top_unique (f:=fun k => (canonical n (S.a n) (natColumn (canonicalRank n) k)).val)
    P.pos Q.pos P.first_top Q.first_top
  have h1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:Nat))).mp
    (show 2^(R.periodExponent n) ∣ 2^(S.periodExponent n) by rw [heq]; exact Nat.dvd_refl _)
  have h2 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:Nat))).mp
    (show 2^(S.periodExponent n) ∣ 2^(R.periodExponent n) by rw [heq]; exact Nat.dvd_refl _)
  omega

theorem infiniteProduct_good (F : Nat → GoodRow) (H : LateFactors F) :
    (infiniteProductRows F H).Good := by
  intro x
  let A := prefixProduct F (x+1)
  let j := A.J x
  let n := max (x+1) (j+1)
  have hn : x+1≤n := by dsimp [n]; omega
  have hj : j<n := by dsimp [n]; omega
  let B := prefixProduct F n
  have he : B.J x = j := prefix_action_stable F H x n hn
  have cross := B.val.action_cross B.property x
  change LaverGap.Crossing B.val.periodTrace x (B.J x) at cross
  rw [he] at cross
  have hp : x<B.val.periodTrace.p n := by
    have hh := LaverGap.crossing_iff B.val.periodTrace cross n
    omega
  exact ⟨n,hp⟩

def infiniteProduct (F : Nat → GoodRow) (H : LateFactors F) : GoodRow :=
  ⟨infiniteProductRows F H,infiniteProduct_good F H⟩

/-- Actual good action of the infinite composition is the corresponding
    finite action; this is not assumed as a continuity axiom. -/
theorem infiniteProduct_action (F : Nat → GoodRow) (H : LateFactors F) (x : Nat) :
    (infiniteProduct F H).J x=(prefixProduct F (x+1)).J x := by
  let j := (prefixProduct F (x+1)).J x
  let n := max (x+1) (j+1)
  let B := prefixProduct F n
  have hn : x+1≤n := by dsimp [n]; omega
  have hst : B.J x=j := prefix_action_stable F H x n hn
  have ht : B.val.a n=(infiniteProduct F H).val.a n := rfl
  have hj : B.J x<n := by rw [hst]; dsimp [n]; omega
  have hc := B.val.trace_action_locality (infiniteProduct F H).val ht
    (B.val.action_cross B.property x)
    ((infiniteProduct F H).val.action_cross (infiniteProduct F H).property x) hj
  change B.J x=(infiniteProduct F H).J x at hc
  exact hc.symm.trans hst

/-- Prefix/product split identity, preserving order. -/
def shiftFactors (F : Nat → GoodRow) (i : Nat) : Nat → GoodRow :=
  fun k => F (i+k)

theorem shift_late (F : Nat → GoodRow) (H : LateFactors F) (i : Nat) :
    LateFactors (shiftFactors F i) :=
  ⟨fun e j h => H.trace e (i+j) (by omega),
   fun x j h => H.fixes x (i+j) (by omega)⟩

theorem prefix_split (F : Nat → GoodRow) (i n : Nat) :
    prefixProduct F (i+n)=(prefixProduct F i).comp (prefixProduct (shiftFactors F i) n) := by
  induction n with
  | zero =>
    change prefixProduct F i=(prefixProduct F i).comp GoodRow.one
    rw [GoodRow.comp_one]
  | succ n ih =>
    change (prefixProduct F (i+n)).comp (F (i+n))=
      (prefixProduct F i).comp ((prefixProduct (shiftFactors F i) n).comp (F (i+n)))
    rw [ih,GoodRow.comp_assoc]

theorem infiniteProduct_split (F : Nat → GoodRow) (H : LateFactors F) (i : Nat) :
    infiniteProduct F H=(prefixProduct F i).comp
      (infiniteProduct (shiftFactors F i) (shift_late F H i)) := by
  apply Subtype.ext
  apply CoherentRows.ext'
  intro e
  have hp := prefix_trace_stable F H e (i+e) (by omega)
  change (prefixProduct F (i+e)).val.a e=(prefixProduct F e).val.a e at hp
  rw [prefix_split] at hp
  exact hp.symm

#print axioms infiniteProduct_good
#print axioms infiniteProduct_action
#print axioms infiniteProduct_split
end Doubling
end LaverTools.FiniteLD
