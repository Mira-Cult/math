import NativeLocalStair
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 100000

/-- Both operands are observable native paired actors. All predicates
    use actual product receipts and actual carrier membership. -/
def sameRank {M : Carrier} (G : Good M) (q s : Paired M) := ¬active (act G q s) ∧ ¬active (act G s q)

def lowerRank {M : Carrier} (G : Good M) (p q : Paired M) :=
  active q ∧ (¬active p∨active (act G q p))

theorem stairSameNumbers (a b : Nat) :
    stairMul a b=0∧stairMul b a=0↔a=b := by
  unfold stairMul
  by_cases az:a=0
  · subst a;simp [eq_comm]
  by_cases bz:b=0
  · subst b;simp [az]
  by_cases ab:a<b
  · have ba:¬b<a:=by omega
    simp [az,bz,ab,ba,show a≠b by omega]
  by_cases ba:b<a
  · simp [az,bz,ab,ba,show a≠b by omega]
  · have e:a=b:=by omega
    subst b;simp [az]

theorem stairLowerNumbers (a b : Nat) :
    b≠0∧(a=0∨stairMul b a≠0)↔a<b := by
  unfold stairMul
  by_cases bz:b=0
  · simp [bz]
  by_cases az:a=0
  · subst a;exact ⟨fun _=>Nat.pos_of_ne_zero bz,fun _=>⟨bz,Or.inl rfl⟩⟩
  by_cases lt:a<b
  · simp [az,bz,lt]
  · simp [az,bz,lt]

/-- Finite-local product labels recognize all equal/strict rank
    comparisons on the input roster, not just local height bounds. -/
theorem localClassLabels {M : Carrier} (G : Good M) (P : LocalStair G) (xs : List (Paired M)) :
    ∃ f : Paired M→Nat,
      (∀ q∈xs,f q=0↔¬active q) ∧
      (∀ q∈xs,∀ s∈xs,sameRank G q s↔f q=f s) ∧
      (∀ p∈xs,∀ q∈xs,lowerRank G p q↔f p<f q) ∧
      (∀ q∈xs,∀ s∈xs,f (act G q s)=stairMul (f q) (f s)) := by
  let ys:=xs++xs.flatMap (fun q=>xs.map (act G q))
  obtain ⟨f,T,A⟩:=P ys
  have incl (q : Paired M) (h:q∈xs) : q∈ys := List.mem_append_left _ h
  have out (q s : Paired M) (hq:q∈xs) (hs:s∈xs) : act G q s∈ys :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨s,hs,rfl⟩⟩)
  have pc (q s : Paired M) (hq:q∈xs) (hs:s∈xs) :=
    A q (incl q hq) s (incl s hs)
  refine ⟨f,fun q hq=>T q (incl q hq),?_,?_,fun q hq s hs=>pc q s hq hs⟩
  · intro q hq s hs
    unfold sameRank
    rw [←T _ (out q s hq hs),←T _ (out s q hs hq),pc q s hq hs,pc s q hs hq]
    exact stairSameNumbers _ _
  · intro p hp q hq
    have EqP := T p (incl p hp)
    have EqQ := T q (incl q hq)
    have EqA := T (act G q p) (out q p hq hp)
    unfold lowerRank
    constructor
    · rintro ⟨aq,h⟩
      apply (stairLowerNumbers (f p) (f q)).mp
      exact ⟨fun e=>(EqQ.mp e) aq,h.elim (fun hp=>Or.inl (EqP.mpr hp))
        (fun a=>Or.inr (fun e=>(EqA.mp ((pc q p hq hp).trans e)) a))⟩
    · intro lt
      obtain ⟨qn,e⟩:=(stairLowerNumbers (f p) (f q)).mpr lt
      exact ⟨Classical.byContradiction (fun h=>qn (EqQ.mpr h)),e.elim (fun e=>Or.inl (EqP.mp e))
        (fun e=>Or.inr (Classical.byContradiction (fun h=>e ((pc q p hq hp).symm.trans (EqA.mpr h)))))⟩

theorem sameRankRefl {M : Carrier} (G : Good M) (P : LocalStair G) (q : Paired M) : sameRank G q q := by
  obtain ⟨f,_,E,_,_⟩:=localClassLabels G P [q]
  exact (E q (by simp) q (by simp)).mpr rfl

theorem sameRankSymm {M : Carrier} (G : Good M) {a b : Paired M} (h : sameRank G a b) : sameRank G b a := ⟨h.2,h.1⟩

theorem sameRankTrans {M : Carrier} (G : Good M) (P : LocalStair G) {a b c : Paired M}
    (h : sameRank G a b) (k : sameRank G b c) : sameRank G a c := by
  obtain ⟨f,_,E,_,_⟩:=localClassLabels G P [a,b,c]
  exact (E a (by simp) c (by simp)).mpr (((E a (by simp) b (by simp)).mp h).trans ((E b (by simp) c (by simp)).mp k))

theorem lowerRankCongr {M : Carrier} (G : Good M) (P : LocalStair G) {a b c d : Paired M}
    (ab : sameRank G a b) (cd : sameRank G c d) : lowerRank G a c↔lowerRank G b d := by
  obtain ⟨f,_,E,L,_⟩:=localClassLabels G P [a,b,c,d]
  rw [L a (by simp) c (by simp),L b (by simp) d (by simp),
      (E a (by simp) b (by simp)).mp ab,(E c (by simp) d (by simp)).mp cd]

theorem sameRankCongr {M : Carrier} (G : Good M) (P : LocalStair G) {a b c d : Paired M}
    (ab : sameRank G a b) (cd : sameRank G c d) : sameRank G (act G a c) (act G b d) := by
  obtain ⟨f,_,E,_,A⟩:=localClassLabels G P [a,b,c,d,act G a c,act G b d]
  apply (E _ (by simp) _ (by simp)).mpr
  rw [A a (by simp) c (by simp),A b (by simp) d (by simp),(E a (by simp) b (by simp)).mp ab,(E c (by simp) d (by simp)).mp cd]

theorem lowerRankIrrefl {M : Carrier} (G : Good M) (P : LocalStair G) (q : Paired M) : ¬lowerRank G q q := by
  obtain ⟨f,_,_,L,_⟩:=localClassLabels G P [q]
  rw [L q (by simp) q (by simp)]
  exact Nat.lt_irrefl _

theorem lowerRankTrans {M : Carrier} (G : Good M) (P : LocalStair G) {a b c : Paired M}
    (ab : lowerRank G a b) (bc : lowerRank G b c) : lowerRank G a c := by
  obtain ⟨f,_,_,L,_⟩:=localClassLabels G P [a,b,c]
  exact (L a (by simp) c (by simp)).mpr (Nat.lt_trans ((L a (by simp) b (by simp)).mp ab) ((L b (by simp) c (by simp)).mp bc))

theorem lowerRankTri {M : Carrier} (G : Good M) (P : LocalStair G) (a b : Paired M) :
    lowerRank G a b∨sameRank G a b∨lowerRank G b a := by
  obtain ⟨f,_,E,L,_⟩:=localClassLabels G P [a,b]
  rcases Nat.lt_trichotomy (f a) (f b) with lt|eq|lt
  · exact Or.inl ((L a (by simp) b (by simp)).mpr lt)
  · exact Or.inr (Or.inl ((E a (by simp) b (by simp)).mpr eq))
  · exact Or.inr (Or.inr ((L b (by simp) a (by simp)).mpr lt))

theorem lowerRankSelect {M : Carrier} (G : Good M) (P : LocalStair G) {p q : Paired M}
    (h:lowerRank G p q) : sameRank G (act G q p) p := by
  obtain ⟨f,_,E,L,A⟩:=localClassLabels G P [q,p,act G q p]
  apply (E _ (by simp) p (by simp)).mpr
  rw [A q (by simp) p (by simp)]
  have lt: f p<f q:=(L p (by simp) q (by simp)).mp h
  simp [stairMul,lt]

theorem higherRankStop {M : Carrier} (G : Good M) (_P : LocalStair G) {p q : Paired M}
    (aq : active q) (h : ¬lowerRank G p q) : ¬active (act G q p) := by
  exact fun a=>h ⟨aq,Or.inr a⟩

theorem sameRankInactive {M : Carrier} (G : Good M) (P : LocalStair G) (q s : Paired M)
    (hs : ¬active s) : sameRank G q s↔¬active q := by
  obtain ⟨f,T,E,_,_⟩:=localClassLabels G P [q,s]
  rw [E q (by simp) s (by simp),(T s (by simp)).mpr hs,T q (by simp)]

#print axioms localClassLabels
#print axioms lowerRankTri
#print axioms sameRankCongr
#print axioms lowerRankSelect
end
end NativeFiniteActorLD
