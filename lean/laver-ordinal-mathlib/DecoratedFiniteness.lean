import ContinuationOrdinal
set_option autoImplicit false
namespace OrdinalAnalysis.Continuation
open Ordinal
open Nat.Partrec (Code)
structure DecoratedRank where
  valid : Nat→Prop
  value : Nat→Ordinal.{0}
  succTag : Nat→Bool
  zeroTag : Nat→Bool
  prev : Nat→Nat
  succComp : Computable succTag
  zeroComp : Computable zeroTag
  prevComp : Computable prev
  prevValid : ∀ {n},valid n→succTag n=true→valid (prev n)
  prevRank : ∀ {n},valid n→succTag n=true→value n=value (prev n)+1
  zeroRank : ∀ {n},valid n→succTag n=false→zeroTag n=true→value n=0
  limitRank : ∀ {n},valid n→succTag n=false→zeroTag n=false→Ordinal.omega0≤value n
namespace DecoratedRank

def walk (D : DecoratedRank) (n : Nat) : Nat→Nat
  | 0=>n
  | k+1=>D.prev (walk D n k)
theorem walkComp (D : DecoratedRank) : Computable₂ D.walk := by
  have h := Computable.nat_rec (Computable.snd : Computable (Prod.snd : Nat×Nat→Nat)) Computable.fst
    (D.prevComp.comp (Computable.snd.comp Computable.snd)).to₂
  have hc : Computable (fun p : Nat×Nat=>D.walk p.1 p.2) := by
    apply h.of_eq
    intro p
    change Nat.rec p.1 (fun _ ih=>D.prev ih) p.2=D.walk p.1 p.2
    induction p.2 with
    | zero=>rfl
    | succ k ih=>simp only [walk,ih]
  exact hc.to₂

theorem stopExists (D : DecoratedRank) {n : Nat} (hn : D.valid n) :
    ∃ k,D.succTag (D.walk n k)=false := by
  by_contra! h
  have hh : ∀ k,D.succTag (D.walk n k)=true := fun k=>Bool.eq_true_of_ne_false (h k)
  have hv : ∀ k,D.valid (D.walk n k) := by
    intro k
    induction k with
    | zero=>exact hn
    | succ k ih=>exact D.prevValid ih (hh k)
  have hlt : ∀ k,D.value (D.walk n (k+1))<D.value (D.walk n k) := by
    intro k
    rw [D.prevRank (hv k) (hh k)]
    exact lt_add_one _
  exact (wellFounded_iff_isEmpty_descending_chain.mp Ordinal.lt_wf).false ⟨fun k=>D.value (D.walk n k),hlt⟩

noncomputable def stop (D : DecoratedRank) {n : Nat} (hn : D.valid n) : Nat :=
  Nat.find (D.stopExists hn)
theorem stopSpec (D : DecoratedRank) {n : Nat} (hn : D.valid n) :
    D.succTag (D.walk n (D.stop hn))=false := Nat.find_spec (D.stopExists hn)
theorem stopBefore (D : DecoratedRank) {n : Nat} (hn : D.valid n) {k : Nat}
    (hk:k<D.stop hn) : D.succTag (D.walk n k)=true := by
  cases e:D.succTag (D.walk n k) with
  | true=>rfl
  | false=>exact False.elim (Nat.not_le_of_lt hk (Nat.find_min' (D.stopExists hn) e))

theorem walkBefore (D : DecoratedRank) {n : Nat} (hn : D.valid n) {k : Nat}
    (hk:k≤D.stop hn) :
    D.valid (D.walk n k) ∧ D.value n=D.value (D.walk n k)+(k:Ordinal.{0}) := by
  induction k with
  | zero=>exact ⟨hn,by simp [walk]⟩
  | succ k ih =>
    obtain ⟨hv,he⟩:=ih (by omega)
    have hs:=D.stopBefore hn (by omega : k<D.stop hn)
    refine ⟨D.prevValid hv hs,?_⟩
    rw [he,D.prevRank hv hs,Nat.cast_succ]
    change (D.value (D.prev (D.walk n k))+1)+↑k=D.value (D.prev (D.walk n k))+(↑k+1)
    rw [add_assoc]
    congr 1
    rw [←Nat.cast_one,←Nat.cast_add, Nat.add_comm 1 k, Nat.cast_add]

/-- The finite test terminates after following successor tags.
Only a valid supplied family is interpreted; no totality is asserted
for malformed codes. -/
noncomputable def finiteResult (D : DecoratedRank) {n : Nat} (hn : D.valid n) : Option Nat :=
  let k:=D.stop hn
  if D.zeroTag (D.walk n k) then some k else none

theorem finiteResultExact (D : DecoratedRank) {n : Nat} (hn : D.valid n) (k : Nat) :
    D.finiteResult hn=some k ↔ D.value n=(k:Ordinal.{0}) := by
  have ⟨hv,he⟩:=D.walkBefore hn (Nat.le_refl (D.stop hn))
  have hz:=D.stopSpec hn
  unfold finiteResult
  dsimp only
  by_cases h:D.zeroTag (D.walk n (D.stop hn))=true
  · rw [ite_eq_left h,he,D.zeroRank hv hz h,zero_add]
    exact ⟨fun e=>congrArg (fun n : Nat=>(n:Ordinal.{0})) (Option.some.inj e),
      fun e=>congrArg some (Nat.cast_injective e)⟩
  · have h' : D.zeroTag (D.walk n (D.stop hn))=false:=Bool.eq_false_of_ne_true h
    have hl : Ordinal.omega0≤D.value n := by rw [he]; exact (D.limitRank hv hz h').trans (by exact le_self_add)
    rw [ite_eq_right h]
    constructor
    · intro e; cases e
    · intro e; exact False.elim ((Ordinal.natCast_lt_omega0 k).not_ge (e ▸ hl))

theorem familyStopComp (D : DecoratedRank) (m : Code→Nat) (hm : Computable m)
    (hv : ∀ c,D.valid (m c)) : Computable (fun c=>D.stop (hv c)) := by
  let pred (c : Code) (k : Nat) := D.succTag (D.walk (m c) k)=false
  have hp : ComputablePred (fun q : Code×Nat=>pred q.1 q.2) := by
    have h := D.succComp.comp (D.walkComp.comp (hm.comp Computable.fst) Computable.snd)
    apply ComputablePred.computable_iff.mpr
    exact ⟨_,Primrec.not.to_comp.comp h,funext fun q=>by unfold pred; cases D.succTag (D.walk (m q.1) q.2) <;> simp⟩
  exact Computable.find hp (fun c=>D.stopExists (hv c))

theorem familyFiniteComp (D : DecoratedRank) (m : Code→Nat) (hm : Computable m)
    (hv : ∀ c,D.valid (m c)) : Computable (fun c=>D.finiteResult (hv c)) := by
  have hk:=D.familyStopComp m hm hv
  have hz : Computable (fun c=>D.zeroTag (D.walk (m c) (D.stop (hv c)))) :=
    D.zeroComp.comp (D.walkComp.comp hm hk)
  apply (Computable.cond hz (Computable.option_some_iff.mpr hk) (Computable.const none)).of_eq
  intro c
  unfold finiteResult
  dsimp only
  cases D.zeroTag (D.walk (m c) (D.stop (hv c))) <;> rfl

#print axioms stopExists
#print axioms finiteResultExact
#print axioms familyFiniteComp
end DecoratedRank
end OrdinalAnalysis.Continuation
