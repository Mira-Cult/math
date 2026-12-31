import ParameterFreeReadersRank.CutRank
import ParameterFreeReadersCoding.BuchholzFiniteUnion

namespace ParameterFreeReaders.Buchholz
open scoped InitialSeg

def countableRelation (x y : CountableTerm) : Prop := LT x.val y.val

instance countableWellOrder : IsWellOrder CountableTerm countableRelation where
  trichotomous a b ha hb := by
    rcases trichotomy a.val b.val with h|h|h
    · exact False.elim (ha h)
    · exact Subtype.ext h
    · exact False.elim (hb h)
  wf := countableWF

def cutMarker (m k : Nat) : CountableTerm :=
  ⟨D 0 (B m k),cut_legal m k,trans (collapsedTowerBelow m k) (freshMarker_countable m).2⟩

def countableCutElement (m k : Nat) (hk : 0<k) (n : Nat) : CountableTerm :=
  ⟨(presentationElement m k hk n).val,(presentationElement m k hk n).property.1,
    trans (presentationElement m k hk n).property.2 (cutMarker m k).property.2⟩

def cutPrincipalSeg (m k : Nat) (hk : 0<k) : presentationRelation m k ≺i countableRelation where
  toRelEmbedding := {
    toFun := countableCutElement m k hk
    inj' := by
      intro n q h
      apply presentationInj m k hk
      exact Subtype.ext (congrArg (fun x : CountableTerm => x.val) h)
    map_rel_iff' := fun {n q} => (presentationOrder m k hk n q).symm }
  top := cutMarker m k
  mem_range_iff_rel' := by
    intro t
    constructor
    · rintro ⟨n,rfl⟩
      exact (presentationElement m k hk n).property.2
    · intro h
      let u : {t : Term // Legal t ∧ LT t (D 0 (B m k))} := ⟨t.val,t.property.1,h⟩
      obtain ⟨n,hn⟩ := presentationSurj m k hk u
      refine ⟨n,Subtype.ext ?_⟩
      exact congrArg (fun x : {t : Term // Legal t ∧ LT t (D 0 (B m k))} => x.val) hn

theorem cutTypein (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    Ordinal.type (presentationRelation m k) = Ordinal.typein countableRelation (cutMarker m k) := by
  let := presentationWellOrder m k hm hk
  exact (Ordinal.typein_top (cutPrincipalSeg m k hk)).symm

noncomputable def countableBuchholzOrdinal : Ordinal := Ordinal.type countableRelation

theorem cutStrictBound (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    Ordinal.type (presentationRelation m k)<countableBuchholzOrdinal := by
  let := presentationWellOrder m k hm hk
  change Ordinal.type (presentationRelation m k)<countableBuchholzOrdinal
  rw [cutTypein m k hm hk]
  exact Ordinal.typein_lt_type _ _

/-- The literal cut presentations tend cofinally to the entire conventional
finite-index Buchholz countable union, not merely one selected cut. -/
theorem cutTypesCofinal (a : Ordinal) (ha : a<countableBuchholzOrdinal) :
    ∃ m k : Nat, ∃ hm : 0<m, ∃ hk : 0<k,
      let := presentationWellOrder m k hm hk
      a<Ordinal.type (presentationRelation m k) := by
  obtain ⟨t,ht⟩ := Ordinal.typein_surj countableRelation ha
  obtain ⟨m,hm,hf⟩ := countable_fresh_cofinal t.property
  obtain ⟨k,hk,hcut⟩ := collapsedTowerCofinal m t.property.1 hf
  let hpos : 0<k+1 := Nat.zero_lt_succ k
  refine ⟨m,k+1,hm,hpos,?_⟩
  let := presentationWellOrder m (k+1) hm hpos
  change a<Ordinal.type (presentationRelation m (k+1))
  change Ordinal.typein countableRelation t=a at ht
  rw [cutTypein m (k+1) hm hpos,← ht,Ordinal.typein_lt_typein]
  exact trans hcut (.arg (B_mono (Nat.lt_succ_self k)))

noncomputable def finiteLevelOrdinal (m : Nat) : Ordinal :=
  Ordinal.typein countableRelation ⟨freshMarker m,freshMarker_countable m⟩

theorem cutLevelStrictBound (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    Ordinal.type (presentationRelation m k)<finiteLevelOrdinal m := by
  let := presentationWellOrder m k hm hk
  change Ordinal.type (presentationRelation m k)<finiteLevelOrdinal m
  rw [cutTypein m k hm hk]
  exact (Ordinal.typein_lt_typein countableRelation).mpr (collapsedTowerBelow m k)

theorem cutTypesLevelCofinal (m : Nat) (hm : 0<m) (a : Ordinal) (ha : a<finiteLevelOrdinal m) :
    ∃ k : Nat, ∃ hk : 0<k,
      let := presentationWellOrder m k hm hk
      a<Ordinal.type (presentationRelation m k) := by
  have ha' : a<countableBuchholzOrdinal := ha.trans (Ordinal.typein_lt_type countableRelation _)
  obtain ⟨t,ht⟩ := Ordinal.typein_surj countableRelation ha'
  change Ordinal.typein countableRelation t=a at ht
  have hf' : countableRelation t ⟨freshMarker m,freshMarker_countable m⟩ := by
    apply (Ordinal.typein_lt_typein countableRelation).mp
    rw [ht]
    exact ha
  have hf : LT t.val (freshMarker m) := hf' 
  obtain ⟨k,hk,hcut⟩ := collapsedTowerCofinal m t.property.1 hf
  let hpos : 0<k+1 := Nat.zero_lt_succ k
  refine ⟨k+1,hpos,?_⟩
  let := presentationWellOrder m (k+1) hm hpos
  change a<Ordinal.type (presentationRelation m (k+1))
  rw [cutTypein m (k+1) hm hpos,← ht,Ordinal.typein_lt_typein]
  exact trans hcut (.arg (B_mono (Nat.lt_succ_self k)))

#print axioms cutLevelStrictBound
#print axioms cutTypesLevelCofinal

#print axioms cutTypein
#print axioms cutStrictBound
#print axioms cutTypesCofinal

end ParameterFreeReaders.Buchholz
