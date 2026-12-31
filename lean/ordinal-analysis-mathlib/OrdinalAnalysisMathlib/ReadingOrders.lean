import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Computability.Partrec

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.ReadingOrders
open Ordinal Primrec

/-- A lexicographic product on the original numerical domain using
the ordinary primitive-recursive pairing equivalence. -/
def productRel (r s : Nat→Nat→Prop) (y x : Nat) : Prop :=
  Prod.Lex r s y.unpair x.unpair

def productIso (r s : Nat→Nat→Prop) : productRel r s ≃r Prod.Lex r s :=
  ⟨Nat.pairEquiv.symm,by rfl⟩

theorem productWellOrder (r s : Nat→Nat→Prop) [IsWellOrder Nat r] [IsWellOrder Nat s] :
    IsWellOrder Nat (productRel r s) := (productIso r s).toRelEmbedding.isWellOrder

theorem productType (r s : Nat→Nat→Prop) [IsWellOrder Nat r] [IsWellOrder Nat s] :
    letI : IsWellOrder Nat (productRel r s) := productWellOrder r s
    Ordinal.type (productRel r s)=Ordinal.type s*Ordinal.type r := by
  let : IsWellOrder Nat (productRel r s) := productWellOrder r s
  exact (productIso r s).ordinalType_congr.trans (Ordinal.type_prod_lex s r)

theorem productRel_iff (r s : Nat→Nat→Prop) (y x : Nat) :
    productRel r s y x ↔ r y.unpair.1 x.unpair.1 ∨
      (y.unpair.1=x.unpair.1 ∧ s y.unpair.2 x.unpair.2) := by
  exact Prod.lex_def

theorem productPrimrec (r s : Nat→Nat→Prop) [DecidableRel r] [DecidableRel s]
    (pr : PrimrecRel r) (ps : PrimrecRel s) :
    letI : DecidableRel (productRel r s) := fun y x => decidable_of_iff _ (productRel_iff r s y x).symm
    PrimrecRel (productRel r s) := by
  let : DecidableRel (productRel r s) := fun y x => decidable_of_iff _ (productRel_iff r s y x).symm
  have yl : Primrec (fun p : Nat×Nat => p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have yr : Primrec (fun p : Nat×Nat => p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have xl : Primrec (fun p : Nat×Nat => p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have xr : Primrec (fun p : Nat×Nat => p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have h := (pr.comp yl xl).or ((Primrec.eq.comp yl xl).and (ps.comp yr xr))
  exact h.of_eq (fun p => (productRel_iff r s p.1 p.2).symm)

theorem omegaProductType (r : Nat→Nat→Prop) [IsWellOrder Nat r] :
    letI : IsWellOrder Nat (productRel r (· < ·)) := productWellOrder r (· < ·)
    Ordinal.type (productRel r (· < ·))=Ordinal.omega0*Ordinal.type r := by
  let : IsWellOrder Nat (productRel r (· < ·)) := productWellOrder r (· < ·)
  rw [productType,Ordinal.type_nat_lt]

/-- Actual primitive-recursive final reindexing, on the entire original
carrier. The interval from z through x is not enumerated. -/
def interval (r : Nat→Nat→Prop) (z x n : Nat) : Prop := ¬ r n z ∧ r n x

def cutRel (r : Nat→Nat→Prop) (z x a b : Nat) : Prop :=
  (¬interval r z x a ∧ (interval r z x b ∨ a<b ∧ ¬interval r z x b)) ∨
  (interval r z x a ∧ interval r z x b ∧ r a b)

theorem intervalPrimrec (r : Nat→Nat→Prop) [DecidableRel r] (pr : PrimrecRel r) (z x : Nat) :
    letI : DecidablePred (interval r z x) := fun n => inferInstanceAs (Decidable (¬r n z ∧ r n x))
    PrimrecPred (interval r z x) := by
  let : DecidablePred (interval r z x) := fun n => inferInstanceAs (Decidable (¬r n z ∧ r n x))
  exact (pr.comp Primrec.id (Primrec.const z)).not.and (pr.comp Primrec.id (Primrec.const x))

theorem cutPrimrec (r : Nat→Nat→Prop) [DecidableRel r] (pr : PrimrecRel r) (z x : Nat) :
    letI : DecidablePred (interval r z x) := fun n => inferInstanceAs (Decidable (¬r n z ∧ r n x))
    letI : DecidableRel (cutRel r z x) := fun a b => inferInstanceAs (Decidable
      ((¬interval r z x a ∧ (interval r z x b ∨ a<b ∧ ¬interval r z x b)) ∨
       (interval r z x a ∧ interval r z x b ∧ r a b)))
    PrimrecRel (cutRel r z x) := by
  let : DecidablePred (interval r z x) := fun n => inferInstanceAs (Decidable (¬r n z ∧ r n x))
  let : DecidableRel (cutRel r z x) := fun a b => inferInstanceAs (Decidable
    ((¬interval r z x a ∧ (interval r z x b ∨ a<b ∧ ¬interval r z x b)) ∨
     (interval r z x a ∧ interval r z x b ∧ r a b)))
  have ia := (intervalPrimrec r pr z x).comp (Primrec.fst : Primrec (Prod.fst : Nat×Nat→Nat))
  have ib := (intervalPrimrec r pr z x).comp (Primrec.snd : Primrec (Prod.snd : Nat×Nat→Nat))
  exact (ia.not.and (ib.or (Primrec.nat_lt.and ib.not))).or (ia.and (ib.and pr))

/-- Ordered partition into an initial part and its complement. -/
noncomputable def partitionIso {A : Type} (r : A→A→Prop) [IsWellOrder A r]
    (p : A→Prop) (cross : ∀ x y, p x → ¬p y → r x y) :
    Sum.Lex (Subrel r p) (Subrel r (fun x => ¬p x)) ≃r r := by
  classical
  refine ⟨Equiv.sumCompl p,?_⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change r a.val b.val ↔ _
      change Subrel r p a b ↔ _
      exact Sum.lex_inl_inl.symm
    | inr b => exact ⟨fun _ => .sep ..,fun _ => cross _ _ a.property b.property⟩
  | inr a =>
    cases b with
    | inl b =>
      exact ⟨fun h => False.elim ((irrefl a.val) (IsTrans.trans _ _ _ h (cross _ _ b.property a.property))),
        fun h => by cases h⟩
    | inr b =>
      change r a.val b.val ↔ _
      change Subrel r (fun x=>¬p x) a b ↔ _
      exact Sum.lex_inr_inr.symm

theorem partitionType {A : Type} (r : A→A→Prop) [IsWellOrder A r]
    (p : A→Prop) (cross : ∀ x y, p x → ¬p y → r x y) :
    Ordinal.type (Subrel r p)+Ordinal.type (Subrel r (fun x=>¬p x))=Ordinal.type r := by
  rw [←Ordinal.type_sum_lex]
  exact (partitionIso r p cross).ordinalType_congr

/-- Numerically ordered infinite subsets of N have exact type omega.
No enumeration of the subset is needed for the reindexed comparator. -/
theorem infiniteNatSubtypeType (p : Nat→Prop) [Infinite {n // p n}] :
    letI : IsWellOrder {n // p n} (Subrel (· < ·) p) := (show Subrel (· < ·) p ↪r (· < · : Nat→Nat→Prop) from ⟨⟨Subtype.val,Subtype.val_injective⟩,by rfl⟩).isWellOrder
    Ordinal.type (Subrel (· < ·) p)=Ordinal.omega0 := by
  let : IsWellOrder {n // p n} (Subrel (· < ·) p) := (show Subrel (· < ·) p ↪r (· < · : Nat→Nat→Prop) from ⟨⟨Subtype.val,Subtype.val_injective⟩,by rfl⟩).isWellOrder
  let E : Subrel (· < ·) p ↪r (· < · : Nat→Nat→Prop) :=
    ⟨⟨Subtype.val,Subtype.val_injective⟩,by rfl⟩
  apply le_antisymm
  · simpa [Ordinal.type_nat_lt] using E.ordinal_type_le
  · by_contra! h
    let : Finite (Set.Iio (Ordinal.type (Subrel (· < ·) p))) :=
      Ordinal.finite_Iio_of_lt_omega0 h
    let : Finite {n // p n} := Finite.of_equiv _ (Ordinal.enum (Subrel (· < ·) p)).toEquiv
    exact not_finite {n // p n}

noncomputable def belowNestedIso (r : Nat→Nat→Prop) [IsWellOrder Nat r]
    (z x : Nat) (zx : r z x) :
    Subrel (Subrel r (fun n=>r n x)) (fun n=>r n.val z) ≃r Subrel r (fun n=>r n z) where
  toEquiv := ⟨fun a=>⟨a.val.val,a.property⟩,
    fun a=>⟨⟨a.val,IsTrans.trans _ _ _ a.property zx⟩,a.property⟩,
    fun _=>rfl,fun _=>rfl⟩
  map_rel_iff' := by rfl

noncomputable def intervalNestedIso (r : Nat→Nat→Prop) (z x : Nat) :
    Subrel (Subrel r (fun n=>r n x)) (fun n=>¬r n.val z) ≃r Subrel r (interval r z x) where
  toEquiv := ⟨fun a=>⟨a.val.val,a.property,a.val.property⟩,
    fun a=>⟨⟨a.val,a.property.2⟩,a.property.1⟩,
    fun _=>rfl,fun _=>rfl⟩
  map_rel_iff' := by rfl

theorem intervalType (r : Nat→Nat→Prop) [IsWellOrder Nat r] (z x : Nat) (zx : r z x) :
    Ordinal.typein r z+Ordinal.type (Subrel r (interval r z x))=Ordinal.typein r x := by
  let I := {n // r n x}
  let p : I→Prop := fun n=>r n.val z
  let s : I→I→Prop := Subrel r (fun n=>r n x)
  have cross : ∀ a b : I, p a→¬p b→s a b := by
    intro a b ha hb
    rcases trichotomous_of r a.val b.val with h|h|h
    · exact h
    · exact False.elim (hb (by simpa only [p,← h] using ha))
    · exact False.elim (hb (IsTrans.trans _ _ _ h ha))
  have part := partitionType s p cross
  have a := (belowNestedIso r z x zx).ordinalType_congr
  have b := (intervalNestedIso r z x).ordinalType_congr
  change Ordinal.type (Subrel _ _) + Ordinal.type (Subrel _ _) = Ordinal.typein r x at part
  exact (congrArg₂ (· + ·) a.symm b.symm).trans part

theorem complementInfinite (r : Nat→Nat→Prop) [IsWellOrder Nat r] (z x : Nat)
    (zpos : Ordinal.typein r z=Ordinal.omega0) :
    Infinite {n // ¬interval r z x n} := by
  let f : Nat→{n // ¬interval r z x n} := fun k =>
    let n := Ordinal.enum r ⟨k, (Ordinal.natCast_lt_omega0 k).trans (zpos ▸ Ordinal.typein_lt_type r z)⟩
    ⟨n,fun h => h.1 ((Ordinal.typein_lt_typein r).mp
      (by rw [zpos]; exact (Ordinal.typein_enum r _).symm ▸ Ordinal.natCast_lt_omega0 k))⟩
  have inj : Function.Injective f := by
    intro a b e
    have q := congrArg (fun n : {n // ¬interval r z x n} => Ordinal.typein r n.val) e
    change Ordinal.typein r (Ordinal.enum r _) = Ordinal.typein r (Ordinal.enum r _) at q
    rw [Ordinal.typein_enum,Ordinal.typein_enum] at q
    exact_mod_cast q
  exact Infinite.of_injective f inj

noncomputable def cutIso (r : Nat→Nat→Prop) (z x : Nat) :
    Sum.Lex (Subrel (· < ·) (fun a=>¬interval r z x a)) (Subrel r (interval r z x)) ≃r cutRel r z x := by
  classical
  let e := (Equiv.sumComm _ _).trans (Equiv.sumCompl (interval r z x))
  refine ⟨e,?_⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp [e,cutRel,Equiv.sumCompl,a.property,b.property,Sum.lex_inl_inl,Subrel]
    | inr b =>
      simp [e,cutRel,Equiv.sumCompl,a.property,b.property]
  | inr a =>
    cases b with
    | inl b =>
      simp [e,cutRel,Equiv.sumCompl,a.property,b.property]
    | inr b =>
      simp [e,cutRel,Equiv.sumCompl,a.property,b.property,Sum.lex_inr_inr,Subrel]

theorem cutWellOrder (r : Nat→Nat→Prop) [IsWellOrder Nat r] (z x : Nat) :
    IsWellOrder Nat (cutRel r z x) := (cutIso r z x).symm.toRelEmbedding.isWellOrder

/-- Exact cut-reindexed order type theta on the original Nat domain, with
the numerical complement of the interval providing precisely omega. -/
theorem cutType (r : Nat→Nat→Prop) [IsWellOrder Nat r] (z x : Nat)
    (zpos : Ordinal.typein r z=Ordinal.omega0) (zx : r z x) :
    letI : IsWellOrder Nat (cutRel r z x) := cutWellOrder r z x
    Ordinal.type (cutRel r z x)=Ordinal.typein r x := by
  let : IsWellOrder Nat (cutRel r z x) := cutWellOrder r z x
  let : Infinite {n // ¬interval r z x n} := complementInfinite r z x zpos
  let : IsWellOrder {n // ¬interval r z x n} (Subrel (· < ·) (fun n=>¬interval r z x n)) := (show Subrel (· < ·) (fun n=>¬interval r z x n) ↪r (· < · : Nat→Nat→Prop) from ⟨⟨Subtype.val,Subtype.val_injective⟩,by rfl⟩).isWellOrder
  calc
    _ = Ordinal.type (Subrel (· < ·) (fun n=>¬interval r z x n))+
      Ordinal.type (Subrel r (interval r z x)) := by
        rw [←Ordinal.type_sum_lex]
        exact (cutIso r z x).ordinalType_congr.symm
    _ = Ordinal.typein r x := by
      rw [infiniteNatSubtypeType,←zpos]
      exact intervalType r z x zx

/-- On all natural codes, n positive successive omega blocks,
using remainder as block index and quotient as coordinate. -/
def blockSumRel (n : Nat) (r : Nat→Nat→Prop) (a b : Nat) : Prop :=
  a%n<b%n ∨ a%n=b%n ∧ r (a/n) (b/n)

abbrev finiteSumRel (n : Nat) := blockSumRel n (· < ·)

def blockSumIso (n : Nat) [NeZero n] (r : Nat→Nat→Prop) :
    blockSumRel n r ≃r Prod.Lex ((· < ·) : Fin n→Fin n→Prop) r := by
  let e : Nat ≃ Nat×Fin n :=
    ⟨fun a=>(a/n,Fin.ofNat n a),fun p=>p.1*n+p.2.val,
      fun _=>Nat.div_add_mod' _ _,fun p=>by
        refine Prod.ext ?_ (Fin.ext (Nat.mul_add_mod_of_lt p.2.is_lt))
        dsimp only
        rw [Nat.add_comm,Nat.add_mul_div_right _ _ n.pos_of_neZero,Nat.div_eq_of_lt p.2.is_lt,Nat.zero_add]⟩
  refine ⟨e.trans (Equiv.prodComm _ _),?_⟩
  intro a b
  change Prod.Lex _ _ (Fin.ofNat n a,a/n) (Fin.ofNat n b,b/n) ↔ blockSumRel n r a b
  rw [Prod.lex_def]
  simp only [Fin.lt_def,Fin.mk.injEq,Fin.ofNat,blockSumRel]

theorem blockSumType (n : Nat) [NeZero n] (r : Nat→Nat→Prop) [IsWellOrder Nat r] :
    letI : IsWellOrder Nat (blockSumRel n r) := (blockSumIso n r).toRelEmbedding.isWellOrder
    Ordinal.type (blockSumRel n r)=Ordinal.type r*(n : Ordinal.{0}) := by
  let : IsWellOrder Nat (blockSumRel n r) := (blockSumIso n r).toRelEmbedding.isWellOrder
  rw [(blockSumIso n r).ordinalType_congr,Ordinal.type_prod_lex,Ordinal.type_fintype (α:=Fin n)]
  simp

theorem blockSumPR (n : Nat) (r : Nat→Nat→Prop) [DecidableRel r] (pr : PrimrecRel r) :
    letI : DecidableRel (blockSumRel n r) := fun a b=>inferInstanceAs
      (Decidable (a%n<b%n ∨ a%n=b%n ∧ r (a/n) (b/n)))
    PrimrecRel (blockSumRel n r) := by
  let : DecidableRel (blockSumRel n r) := fun a b=>inferInstanceAs
    (Decidable (a%n<b%n ∨ a%n=b%n ∧ r (a/n) (b/n)))
  have x : Primrec (fun p : Nat×Nat=>p.1%n) := Primrec.nat_mod.comp Primrec.fst (Primrec.const n)
  have y : Primrec (fun p : Nat×Nat=>p.2%n) := Primrec.nat_mod.comp Primrec.snd (Primrec.const n)
  have a : Primrec (fun p : Nat×Nat=>p.1/n) := Primrec.nat_div.comp Primrec.fst (Primrec.const n)
  have b : Primrec (fun p : Nat×Nat=>p.2/n) := Primrec.nat_div.comp Primrec.snd (Primrec.const n)
  exact (Primrec.nat_lt.comp x y).or ((Primrec.eq.comp x y).and (pr.comp a b))

#print axioms blockSumType
#print axioms blockSumPR
#print axioms cutType
#print axioms productType
#print axioms productPrimrec
#print axioms cutPrimrec
end OrdinalAnalysisMathlib.ReadingOrders
