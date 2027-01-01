import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree
import Mathlib.SetTheory.Ordinal.Veblen
import ParameterFreeReadersRank.VeblenWitness.TreeRank

namespace ParameterFreeReaders.VeblenWitness
open Ordinal Aperture
noncomputable section
set_option autoImplicit false

/-- Strictly increasing limit presentations; repetitions are allowed only
at a designated successor. -/
inductive Val : OShape → Ordinal.{0} → Prop where
  | zero : Val .zero 0
  | succ {t a} : Val t a → Val (.succ t) (a+1)
  | lim {f : Nat → OShape} {a : Nat → Ordinal.{0}} :
      (∀ n, Val (f n) (a n)) → StrictMono a → Val (.lim f) (⨆ n, a n)

theorem Val.foldMap {α : Type} (R : Ordinal.{0} → α → Prop)
    (z : α) (s : α → α) (l : (Nat → α) → α)
    (hz : R 0 z)
    (hs : ∀ a x, R a x → R (a+1) (s x))
    (hl : ∀ (a : Nat → Ordinal.{0}) (x : Nat → α), StrictMono a →
      (∀ n, R (a n) (x n)) → R (⨆ n, a n) (l x))
    {t : OShape} {a : Ordinal.{0}} (ht : Val t a) : R a (t.fold z s l) := by
  induction ht with
  | zero => exact hz
  | succ _ ih => exact hs _ _ ih
  | lim _ ha ih => exact hl _ _ ha ih

theorem continuousNat {f : Ordinal.{0} → Ordinal.{0}}
    (hf : Order.IsNormal f) (a : Nat → Ordinal.{0}) :
    f (⨆ n, a n) = ⨆ n, f (a n) :=
  hf.leftOrdContinuous.map_ciSup bddAbove_of_small

theorem valAdd {x y : OShape} {a b : Ordinal.{0}} (hx : Val x a) (hy : Val y b) :
    Val (addShape x y) (a+b) := by
  apply hy.foldMap (fun c t => Val t (a+c)) x .succ .lim
  · simpa using hx
  · intro c t ht
    rw [← add_assoc]
    exact Val.succ ht
  · intro c t hc ht
    rw [continuousNat (isNormal_add_right a)]
    exact Val.lim ht ((isNormal_add_right a).strictMono.comp hc)

theorem valTimesIter {t : OShape} {a : Ordinal.{0}} (ht : Val t a)
    {x : OShape} {b : Ordinal.{0}} (hx : Val x b) (i n : Nat) :
    Val (iter (fun _ z => addShape z t) i n x) (b+a*(n:Ordinal)) := by
  induction n generalizing i x b with
  | zero => simpa [iter] using hx
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    change Val (iter (fun _ z => addShape z t) (i+1) n (addShape x t)) _
    have h := ih (valAdd hx ht) (i+1)
    rw [add_assoc] at h
    have he : a + a * (n:Ordinal) = a * (n:Ordinal) + a := by
      calc
        _ = a * (1 + (n:Ordinal)) := by rw [mul_add,mul_one]
        _ = a * ((n:Ordinal) + 1) := by exact congrArg (a * ·) (by exact_mod_cast Nat.add_comm 1 n)
        _ = _ := by rw [mul_add,mul_one]
    rwa [he] at h

theorem valTimes {t : OShape} {a : Ordinal.{0}} (ht : Val t a) (ha : 0<a) :
    Val (timesShape t) (a*ω) := by
  unfold timesShape
  rw [← iSup_natCast]
  rw [continuousNat (isNormal_mul_right ha)]
  apply Val.lim
  · intro n
    simpa using valTimesIter ht Val.zero 0 n
  · exact (isNormal_mul_right ha).strictMono.comp (fun _ _ h => by simpa using h)

theorem valExp {t : OShape} {a : Ordinal.{0}} (ht : Val t a) :
    Val (expShape t) (ω^a) := by
  apply ht.foldMap (fun c x => Val x (ω^c)) (.succ .zero) timesShape .lim
  · simpa using Val.succ Val.zero
  · intro c x hx
    rw [opow_add_one]
    exact valTimes hx (opow_pos _ omega0_pos)
  · intro c t hc ht
    rw [continuousNat (isNormal_opow one_lt_omega0)]
    exact Val.lim ht ((isNormal_opow one_lt_omega0).strictMono.comp hc)

theorem iterLast {α : Type} (f : Nat → α → α) (i n : Nat) (z : α) :
    iter f i (n+1) z = f (i+n) (iter f i n z) := by
  induction n generalizing i z with
  | zero => simp [iter]
  | succ n ih =>
    change iter f (i+1) (n+1) (f i z) = f (i+(n+1)) (iter f (i+1) n (f i z))
    rw [ih]
    congr 1
    omega

def sequence (f : Nat → Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) (n : Nat) :
    Ordinal.{0} :=
  match n with
  | 0=>a+1
  | n+1=>f (recurringOp 0 n 0) (sequence f a n)+1

theorem sequence_zero (f : Nat → Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) :
    sequence f a 0 = a+1 := rfl

theorem sequence_succ (f : Nat → Ordinal.{0} → Ordinal.{0}) (a : Ordinal.{0}) (n : Nat) :
    sequence f a (n+1) = f (recurringOp 0 n 0) (sequence f a n) + 1 := by
  rfl

theorem sequenceMono {f : Nat → Ordinal.{0} → Ordinal.{0}}
    (hf : ∀ i, Order.IsNormal (f i)) (a : Ordinal.{0}) :
    StrictMono (sequence f a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [sequence_succ]
  exact ((hf _).strictMono.le_apply).trans_lt (lt_add_one _)

theorem sequenceSup {f : Nat→Ordinal.{0}→Ordinal.{0}}
    (hf : ∀ i, Order.IsNormal (f i))
    (hlim : ∀ b, (∀ i, f i b = b) → Order.IsSuccLimit b)
    (a : Ordinal.{0}) :
    (⨆ n, sequence f a n) = nfpFamily f (a+1) := by
  let b := nfpFamily f (a+1)
  have hb : ∀ i, f i b=b := fun i=>nfpFamily_fp (hf i) _
  have hl := hlim b hb
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    induction n with
    | zero => exact le_nfpFamily f (a+1)
    | succ n ih =>
      change sequence f a n ≤ b at ih
      change sequence f a (n+1) ≤ b
      rw [sequence_succ]
      have hlt : sequence f a n < b := by
        rcases lt_or_eq_of_le ih with h|h
        · exact h
        · exfalso
          have hs : ∃ c, sequence f a n = c+1 := by
            cases n with
            | zero => exact ⟨a,rfl⟩
            | succ n => exact ⟨_,sequence_succ _ _ _⟩
          obtain ⟨c,hc⟩ := hs
          rw [hc] at h
          have hcb : c<b := by rw [←h]; exact lt_add_one _
          have hh := hl.succ_lt hcb
          rw [Order.succ_eq_add_one, h] at hh
          exact (lt_irrefl _ hh)
      have hlt' := (hf (recurringOp 0 n 0)).strictMono hlt
      rw [hb] at hlt'
      exact (Order.add_one_le_iff).mpr hlt'
  · apply nfpFamily_le_fp (fun i => (hf i).monotone)
    · exact Ordinal.le_iSup (sequence f a) 0
    · intro j
      rw [continuousNat (hf j)]
      apply Ordinal.iSup_le
      intro n
      obtain ⟨i,hi,he⟩ := recurringUnbounded j n
      have leq := (hf j).monotone ((sequenceMono hf a).monotone hi.le)
      have h : f j (sequence f a i) ≤ sequence f a (i+1) := by
        rw [sequence_succ,he]
        exact le_of_lt (lt_add_one _)
      exact leq.trans (h.trans (Ordinal.le_iSup (sequence f a) (i+1)))

theorem valCommon {h : Nat → OShape → OShape} {f : Nat → Ordinal.{0} → Ordinal.{0}}
    (hh : ∀ i t b, Val t b → Val (h i t) (f i b))
    (hf : ∀ i, Order.IsNormal (f i))
    (hl : ∀ b, (∀ i, f i b=b) → Order.IsSuccLimit b)
    {t : OShape} {a : Ordinal.{0}} (ht : Val t a) :
    Val (commonShape h t) (nfpFamily f (a+1)) := by
  rw [←sequenceSup hf hl]
  apply Val.lim
  · intro n
    induction n with
    | zero => exact Val.succ ht
    | succ n ih =>
      rw [iterLast,sequence_succ,Nat.zero_add]
      exact Val.succ (hh _ _ _ ih)
  · exact sequenceMono hf a

theorem baseCommon {f : Nat→Ordinal.{0}→Ordinal.{0}}
    (hf : ∀ i, Order.IsNormal (f i)) (hp : 0<f 0 0) :
    nfpFamily f 1 = derivFamily f 0 := by
  rw [derivFamily_zero]
  apply le_antisymm
  · apply nfpFamily_le_fp (fun i=>(hf i).monotone)
    · have h := nfpFamily_fp (hf 0) 0
      have hpos := hp.trans_le ((hf 0).monotone (zero_le (a:=nfpFamily f 0)))
      rw [h] at hpos
      simpa using Order.add_one_le_iff.mpr hpos
    · intro i; exact (nfpFamily_fp (hf i) 0).le
  · exact nfpFamily_le_fp (fun i=>(hf i).monotone) zero_le
      (fun i=>(nfpFamily_fp (hf i) 1).le)

theorem valEnum {h : Nat → OShape → OShape} {f : Nat → Ordinal.{0} → Ordinal.{0}}
    (hh : ∀ i t b, Val t b → Val (h i t) (f i b))
    (hf : ∀ i, Order.IsNormal (f i))
    (hl : ∀ b, (∀ i, f i b=b) → Order.IsSuccLimit b)
    (hp : 0<f 0 0) {t : OShape} {a : Ordinal.{0}} (ht : Val t a) :
    Val (enumShape h t) (derivFamily f a) := by
  apply ht.foldMap (fun c x=>Val x (derivFamily f c)) (commonShape h .zero) (commonShape h) .lim
  · have hb := valCommon hh hf hl Val.zero
    simpa [baseCommon hf hp] using hb
  · intro c x hx
    rw [derivFamily_add_one]
    exact valCommon hh hf hl hx
  · intro c t hc ht
    rw [continuousNat (isNormal_derivFamily f)]
    exact Val.lim ht ((isNormal_derivFamily f).strictMono.comp hc)

theorem veblenFixedLimit {a b : Ordinal.{0}} (h : veblen a b=b) :
    Order.IsSuccLimit b := by
  obtain ⟨c,hc⟩ := veblen_mem_range_opow a b
  rw [h] at hc
  rw [←hc]
  apply isSuccLimit_opow_left isSuccLimit_omega0
  intro hz
  subst c
  change ω ^ (0:Ordinal.{0}) = b at hc
  rw [opow_zero] at hc
  subst b
  have hp : 1 ≤ veblen a 0 := by
    simpa using (Order.add_one_le_iff.mpr (veblen_pos (o:=a) (a:=0)))
  have hgt : veblen a 0 < veblen a 1 := (isNormal_veblen a).strictMono zero_lt_one
  exact (not_lt_of_ge hp) (hgt.trans_eq h)

theorem constDeriv (a : Ordinal.{0}) :
    derivFamily (fun _ : Nat => veblen a) = veblen (a+1) := by
  rw [veblen_add_one,deriv_eq_enumOrd (isNormal_veblen a),
    derivFamily_eq_enumOrd (fun _ : Nat => isNormal_veblen a)]
  congr 1
  ext x
  simp only [Set.mem_iInter]
  exact ⟨fun h=>h 0, fun h _=>h⟩

theorem limitDeriv (a : Nat→Ordinal.{0}) (ha : StrictMono a) :
    derivFamily (fun i => veblen (a i)) = veblen (⨆ i, a i) := by
  have hlt : ∀ n, a n < ⨆ i, a i := fun n=>
    (ha (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup a (n+1))
  rw [veblen_of_ne_zero ((zero_le (a:=a 0)).trans_lt (hlt 0)).ne',
    derivFamily_eq_enumOrd (fun i=>isNormal_veblen (a i)),
    derivFamily_eq_enumOrd (fun i : Set.Iio (⨆ j, a j) =>isNormal_veblen i.val)]
  congr 1
  ext x
  simp only [Set.mem_iInter,Function.mem_fixedPoints_iff]
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.mp i.property
    exact veblen_eq_self_of_le hj.le (h j)
  · intro h i
    exact h ⟨a i,hlt i⟩

theorem valVeblen {t : OShape} {a : Ordinal.{0}} (ht : Val t a) :
    ∀ u b, Val u b → Val (veblenShape t u) (veblen a b) := by
  apply ht.foldMap (fun c h=>∀ u b,Val u b→Val (h u) (veblen c b))
    expShape veblenSuccShape enumShape
  · intro u b hu
    rw [veblen_zero_apply]
    exact valExp hu
  · intro c h hh u b hu
    have hv := valEnum (h:=fun _=>h) (f:=fun _=>veblen c)
      (fun _=>hh) (fun _=>isNormal_veblen c)
      (fun a ha=>veblenFixedLimit (ha 0)) veblen_pos hu
    rwa [constDeriv] at hv
  · intro c h hc hh u b hu
    have hv := valEnum hh (fun i=>isNormal_veblen (c i))
      (fun a ha=>veblenFixedLimit (ha 0)) veblen_pos hu
    rwa [limitDeriv c hc] at hv

def gammaSequence (n : Nat) : Ordinal.{0} :=
  (fun a => veblen a 0)^[n+1] 0

theorem gammaSequence_zero : gammaSequence 0 = 1 := by
  simp [gammaSequence]
theorem gammaSequence_succ (n : Nat) :
    gammaSequence (n+1) = veblen (gammaSequence n) 0 := by
  unfold gammaSequence
  rw [Function.iterate_succ_apply']

theorem gammaSequenceMono : StrictMono gammaSequence := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    rw [gammaSequence_succ,gammaSequence_zero]
    have h := veblen_zero_strictMono (show (0:Ordinal.{0}) < 1 from zero_lt_one)
    simpa using h
  | succ n ih =>
    rw [gammaSequence_succ (n+1)]
    rw [gammaSequence_succ n] at ih ⊢
    -- compare the previous and current index, not their representations
    exact veblen_zero_strictMono ih

theorem gammaSequenceSup : (⨆ n, gammaSequence n) = Γ₀ := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact (iterate_veblen_lt_gamma_zero (n+1)).le
  · by_contra! h
    obtain ⟨n,hn⟩ := lt_gamma_zero.mp h
    cases n with
    | zero => simp at hn
    | succ n => exact (not_lt_of_ge (Ordinal.le_iSup gammaSequence n)) hn

theorem valGamma : Val gammaShape Γ₀ := by
  rw [←gammaSequenceSup]
  apply Val.lim
  · intro n
    induction n with
    | zero =>
      rw [gammaSequence_zero]
      change Val (.succ .zero) 1
      simpa using Val.succ Val.zero
    | succ n ih =>
      rw [iterLast,gammaSequence_succ]
      exact valVeblen ih .zero 0 Val.zero
  · exact gammaSequenceMono

open Aperture.Tree (ordinalRank ordinalRankLeaf ordinalRankNode)

theorem valRank {t : OShape} {a : Ordinal.{0}} (h : Val t a) :
    ordinalRank t.queryTree = a := by
  induction h with
  | zero => exact ordinalRankLeaf
  | succ h ih =>
    rw [OShape.queryTree,ordinalRankNode]
    simp [ih]
  | @lim f a hf hm ih =>
    rw [OShape.queryTree,ordinalRankNode]
    simp only [ih]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact (Order.add_one_le_iff.mpr (hm (Nat.lt_succ_self n))).trans (Ordinal.le_iSup _ (n+1))
    · apply Ordinal.iSup_le
      intro n
      exact (le_of_lt (lt_add_one _)).trans (Ordinal.le_iSup _ n)

theorem gammaActualRank : ordinalRank (actualQueryTree recurringOp gammaActualAccessible) = Γ₀ := by
  rw [gammaActualQueryTree]
  exact valRank valGamma

theorem gammaSuccActualRank : ordinalRank (actualQueryTree recurringOp gammaSuccActualAccessible) = Γ₀+1 := by
  rw [gammaSuccActualQueryTree]
  exact valRank (Val.succ valGamma)

#print axioms gammaActualRank
#print axioms gammaSuccActualRank
end
end ParameterFreeReaders.VeblenWitness
