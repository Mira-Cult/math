import OrdinalAnalysisMathlib.VectorOrdinal
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Computability.Primrec.List

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.PrimeVector
open Ordinal Finsupp VectorOrdinal Primrec
noncomputable section

abbrev Prime := {p : Nat // Nat.Prime p}
def primeIndex : Prime ↪ Ordinal.{0} :=
  ⟨fun p=>(Nat.count Nat.Prime p.val : Ordinal.{0}),by
    intro p q eq
    change (Nat.count Nat.Prime p.val : Ordinal.{0})=(Nat.count Nat.Prime q.val : Ordinal.{0}) at eq
    exact Subtype.ext (Nat.count_injective p.property q.property (by exact_mod_cast eq))⟩

theorem primeIndex_range : Set.range primeIndex = Set.Iio omega0 := by
  ext e
  constructor
  · rintro ⟨p,rfl⟩
    exact natCast_lt_omega0 _
  · intro h
    obtain ⟨n,eq⟩ := lt_omega0.mp h
    subst e
    exact ⟨⟨Nat.nth Nat.Prime n,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩,
      (by change (Nat.count Nat.Prime (Nat.nth Nat.Prime n) : Ordinal.{0})=n; rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime])⟩

theorem primeIndex_lt (p q : Prime) :
    primeIndex p < primeIndex q ↔ p.val<q.val := by
  change ((Nat.count Nat.Prime p.val : Ordinal.{0}) < (Nat.count Nat.Prime q.val : Ordinal.{0})) ↔ _
  rw [Nat.cast_lt]
  exact ⟨Nat.lt_of_count_lt_count,fun h=>Nat.count_strict_mono p.property h⟩

def finiteNat (v : Ordinal.{0}) : Nat := if h : v<omega0 then Classical.choose (lt_omega0.mp h) else 0

theorem finiteNat_value {v : Ordinal.{0}} (h : v<omega0) : (finiteNat v : Ordinal.{0})=v := by
  rw [finiteNat,dite_eq_left h]
  exact (Classical.choose_spec (lt_omega0.mp h)).symm

theorem finiteNat_zero : finiteNat 0=0 := by
  have h := finiteNat_value omega0_pos
  exact_mod_cast h

/-- The natural number n represents the factorization of n+1. The
ordinal coefficients are indexed by increasing prime number. -/
def coefficients (n : Nat) : Ordinal.{0}→₀ Ordinal.{0} :=
  Finsupp.embDomain primeIndex
    ((Finsupp.subtypeDomain Nat.Prime (n+1).factorization).mapRange (fun e : Nat=>(e : Ordinal.{0})) (by simp))

theorem coefficient_at_prime (n : Nat) (p : Prime) :
    coefficients n (primeIndex p)=(Nat.factorization (n+1) p.val : Ordinal.{0}) := by
  rw [coefficients,Finsupp.embDomain_apply_self,Finsupp.mapRange_apply,Finsupp.subtypeDomain_apply]

theorem outside (n : Nat) (e : Ordinal.{0}) (h : omega0≤e) : coefficients n e=0 := by
  apply Finsupp.notMem_support_iff.mp
  rw [coefficients,Finsupp.support_embDomain]
  intro q
  obtain ⟨p,_,eq⟩ := Finset.mem_map.mp q
  exact h.not_gt (eq ▸ natCast_lt_omega0 (Nat.count Nat.Prime p.val))

def vector (n : Nat) : FiniteVector :=
  ⟨coefficients n,fun j=>by
      by_cases h : j<omega0
      · obtain ⟨p,rfl⟩ := show j∈Set.range primeIndex by rwa [primeIndex_range]
        rw [coefficient_at_prime]
        exact natCast_lt_omega0 _
      · rw [outside n j (le_of_not_gt h)]
        exact omega0_pos,
    fun j hj=>lt_of_not_ge fun h=>Finsupp.mem_support_iff.mp hj (outside n j h)⟩

theorem vector_inj : Function.Injective vector := by
  intro n m h
  have eq : (n+1).factorization=(m+1).factorization := by
    ext p
    by_cases hp : Nat.Prime p
    · have h' := congrArg (fun f : FiniteVector => f.val (primeIndex ⟨p,hp⟩)) h
      change coefficients n _=coefficients m _ at h'
      rw [coefficient_at_prime,coefficient_at_prime] at h'
      exact_mod_cast h'
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have e := congrArg (fun f : Nat→₀ Nat => f.prod (· ^ ·)) eq
  rw [Nat.prod_factorization_pow_eq_self (by omega : n+1≠0),
    Nat.prod_factorization_pow_eq_self (by omega : m+1≠0)] at e
  omega

theorem vector_surj : Function.Surjective vector := by
  intro f
  let v : Prime→₀ Ordinal.{0} := Finsupp.comapDomain primeIndex f.val primeIndex.injective.injOn
  let u : Prime→₀ Nat := v.mapRange finiteNat finiteNat_zero
  let N : Nat→₀ Nat := Finsupp.embDomain ⟨Subtype.val,Subtype.val_injective⟩ u
  have hs : ∀ p∈N.support,Nat.Prime p := by
    intro p hp
    rw [Finsupp.support_embDomain] at hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  let z := Nat.factorizationEquiv.symm ⟨N,hs⟩
  have zpos : 0<(z : Nat) := z.property
  have fac : (z : Nat).factorization=N := congrArg Subtype.val (Nat.factorizationEquiv.apply_symm_apply ⟨N,hs⟩)
  refine ⟨(z:Nat)-1,?_⟩
  apply Subtype.ext
  ext j
  by_cases hj : j<omega0
  · obtain ⟨p,rfl⟩ := show j∈Set.range primeIndex by rwa [primeIndex_range]
    change coefficients ((z : Nat)-1) (primeIndex p) = f.val (primeIndex p)
    rw [coefficient_at_prime,show (z:Nat)-1+1=(z:Nat) by omega,fac]
    rw [show p.val=(⟨Subtype.val,Subtype.val_injective⟩ : Prime↪Nat) p by rfl,
      Finsupp.embDomain_apply_self]
    change (finiteNat (f.val (primeIndex p)) : Ordinal.{0})=_
    exact finiteNat_value (f.property.1 _)
  · change coefficients _ j=f.val j
    rw [outside _ _ (le_of_not_gt hj)]
    exact (Finsupp.notMem_support_iff.mp (fun h=>hj (f.property.2 j h))).symm

def primeLess (n m : Nat) : Prop :=
  ∃ p : Nat, Nat.Prime p ∧ (∀ q, p<q → (n+1).factorization q=(m+1).factorization q) ∧
    (n+1).factorization p<(m+1).factorization p

theorem primeLess_iff (n m : Nat) : primeLess n m ↔ vecLess (vector n) (vector m) := by
  constructor
  · rintro ⟨p,hp,hi,lo⟩
    refine ⟨primeIndex ⟨p,hp⟩,?_,?_⟩
    · intro e he
      by_cases h : e<omega0
      · obtain ⟨q,rfl⟩ := show e∈Set.range primeIndex by rwa [primeIndex_range]
        have qgt := (primeIndex_lt _ _).mp he
        change coefficients n _=coefficients m _
        rw [coefficient_at_prime,coefficient_at_prime,hi q.val qgt]
      · exact (outside n e (le_of_not_gt h)).trans (outside m e (le_of_not_gt h)).symm
    · change coefficients n _<coefficients m _
      rw [coefficient_at_prime,coefficient_at_prime]
      exact_mod_cast lo
  · rintro ⟨e,hi,lo⟩
    have h : e<omega0 := by
      by_contra hn
      change coefficients n e<coefficients m e at lo
      rw [outside n e (le_of_not_gt hn),outside m e (le_of_not_gt hn)] at lo
      exact (lt_irrefl _ lo)
    obtain ⟨p,rfl⟩ := show e∈Set.range primeIndex by rwa [primeIndex_range]
    refine ⟨p.val,p.property,?_,?_⟩
    · intro q qgt
      by_cases hq : Nat.Prime q
      · have x := hi (primeIndex ⟨q,hq⟩) ((primeIndex_lt _ _).mpr qgt)
        change coefficients n _=coefficients m _ at x
        rw [coefficient_at_prime,coefficient_at_prime] at x
        exact_mod_cast x
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    · change coefficients n _<coefficients m _ at lo
      rw [coefficient_at_prime,coefficient_at_prime] at lo
      exact_mod_cast lo

def primeIso : primeLess ≃r vecLess :=
  ⟨Equiv.ofBijective vector ⟨vector_inj,vector_surj⟩,by intro n m; exact (primeLess_iff n m).symm⟩

def ordinalIso := primeIso.trans vectorIso

instance vectorWO : IsWellOrder Nat primeLess := ordinalIso.toRelEmbedding.isWellOrder

theorem vectorType : Ordinal.type primeLess=omega0^omega0 := by
  have h := ordinalIso.ordinal_lift_type_eq
  simpa using h

theorem dvdPR : PrimrecRel ((· ∣ ·) : Nat→Nat→Prop) :=
  (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

theorem primePR : PrimrecPred Nat.Prime := by
  have h : PrimrecRel (fun m p : Nat => m∣p → m=1) :=
    dvdPR.not.or (Primrec.eq.comp Primrec.fst (Primrec.const 1)) |>.of_eq
      (fun _=>by tauto)
  exact ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq (fun _=>Nat.prime_def_lt.symm)

theorem powDVD (p n e : Nat) (hp : Nat.Prime p) (hn : n≠0) :
    p^e∣n ↔ e≤n.factorization p := by
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn,hp.factorization_pow]
  exact Finsupp.single_le_iff

def exponent (n p : Nat) : Nat :=
  if Nat.Prime p then Nat.findGreatest (fun e=>p^e∣n+1) (n+1) else 0

theorem exponent_exact (n p : Nat) : exponent n p=(n+1).factorization p := by
  by_cases hp : Nat.Prime p
  · rw [exponent,ite_eq_left hp]
    let e := (n+1).factorization p
    have hd : p^e∣n+1 := (powDVD p (n+1) e hp (by omega)).mpr le_rfl
    have bound : e≤n+1 := (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd (by omega) hd)
    apply le_antisymm
    · exact (powDVD p (n+1) _ hp (by omega)).mp (Nat.findGreatest_spec (P:=fun j=>p^j∣n+1) bound hd)
    · exact Nat.le_findGreatest (P:=fun j=>p^j∣n+1) bound hd
  · simp [exponent,hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem exponentPR : Primrec₂ exponent := by
  have powPR : Primrec₂ (fun p e : Nat=>p^e) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  have p : PrimrecRel (fun (a : Nat×Nat) (e : Nat)=>a.2^e∣a.1+1) :=
    dvdPR.comp (powPR.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
  exact Primrec.ite (primePR.comp Primrec.snd)
    (Primrec.nat_findGreatest (Primrec.succ.comp Primrec.fst) p) (Primrec.const 0)

theorem factor_zero (n p : Nat) (gt : n+1<p) : (n+1).factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h=>not_lt_of_ge (Nat.le_of_dvd (by omega) h) gt)

def boundedLess (n m : Nat) : Prop :=
  ∃ p<max n m+2, Nat.Prime p ∧
    (∀ q<max n m+2, p<q → exponent n q=exponent m q) ∧ exponent n p<exponent m p

instance : DecidableRel boundedLess := fun n m => inferInstanceAs
  (Decidable (∃ p<max n m+2,Nat.Prime p ∧
    (∀ q<max n m+2,p<q → exponent n q=exponent m q) ∧ exponent n p<exponent m p))

theorem bound_eq (n m : Nat) : boundedLess n m ↔ primeLess n m := by
  unfold boundedLess primeLess
  simp only [exponent_exact]
  constructor
  · rintro ⟨p,_,hp,high,lo⟩
    refine ⟨p,hp,?_,lo⟩
    intro q pq
    by_cases h : q<max n m+2
    · exact high q h pq
    · have nmax := Nat.le_max_left n m
      have mmax := Nat.le_max_right n m
      rw [factor_zero n q (by omega),factor_zero m q (by omega)]
  · rintro ⟨p,hp,hi,lo⟩
    have pbound : p<max n m+2 := by
      by_contra h
      have mmax := Nat.le_max_right n m
      rw [factor_zero m p (by omega)] at lo
      omega
    exact ⟨p,pbound,hp,fun q _ pq=>hi q pq,lo⟩

theorem boundedAll {A : Type} [Primcodable A] {P : Nat→A→Prop} [DecidableRel P]
    (hp : PrimrecRel P) (b : A→Nat) (hb : Primrec b) :
    PrimrecPred (fun a=>∀ i<b a,P i a) :=
  (hp.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq (by simp)

theorem boundedExists {A : Type} [Primcodable A] {P : Nat→A→Prop} [DecidableRel P]
    (hp : PrimrecRel P) (b : A→Nat) (hb : Primrec b) :
    PrimrecPred (fun a=>∃ i<b a,P i a) :=
  (hp.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq (by simp)

theorem boundedLessPR : PrimrecRel boundedLess := by
  let B : Nat×Nat→Nat := fun a=>max a.1 a.2+2
  have bPR : Primrec B := Primrec.nat_add.comp Primrec.nat_max (Primrec.const 2)
  let hi : Nat→(Nat×(Nat×Nat))→Prop := fun q a=>a.1<q → exponent a.2.1 q=exponent a.2.2 q
  let : DecidableRel hi := fun q a=>inferInstanceAs
    (Decidable (a.1<q → exponent a.2.1 q=exponent a.2.2 q))
  have hp : PrimrecRel hi :=
    ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).not.or
      (Primrec.eq.comp (exponentPR.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
        (exponentPR.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst))).of_eq
      (fun _=>by unfold hi; tauto)
  have hforall := boundedAll hp (B ∘ Prod.snd) (bPR.comp Primrec.snd)
  let P : Nat→(Nat×Nat)→Prop := fun p a=> Nat.Prime p ∧
    (∀ q<B a,p<q → exponent a.1 q=exponent a.2 q) ∧ exponent a.1 p<exponent a.2 p
  let : DecidableRel P := fun p a=>inferInstanceAs (Decidable
    (Nat.Prime p ∧ (∀ q<B a,p<q → exponent a.1 q=exponent a.2 q) ∧ exponent a.1 p<exponent a.2 p))
  have hp' : PrimrecRel P :=
    (primePR.comp Primrec.fst).and (hforall.and
      (Primrec.nat_lt.comp (exponentPR.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (exponentPR.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)))
  exact boundedExists hp' B bPR

theorem boundedLessType : letI : IsWellOrder Nat boundedLess :=
    (show boundedLess ↪r primeLess from ⟨⟨id,Function.injective_id⟩,by intro n m; exact (bound_eq n m).symm⟩).isWellOrder
    Ordinal.type boundedLess=omega0^omega0 := by
  let e : boundedLess ≃r primeLess := ⟨Equiv.refl _,by intro n m; exact (bound_eq n m).symm⟩
  let : IsWellOrder Nat boundedLess := e.toRelEmbedding.isWellOrder
  exact e.ordinalType_congr.trans vectorType

#print axioms boundedLessPR
#print axioms boundedLessType
#print axioms vectorType
end
end OrdinalAnalysisMathlib.PrimeVector
