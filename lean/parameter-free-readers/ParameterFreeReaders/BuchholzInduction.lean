import ParameterFreeReaders.BuchholzCuts
import ParameterFreeReaders.WordInductionSchema
import ParameterFreeReaders.BuchholzWordTerms

namespace ParameterFreeReaders.Buchholz

/-- First-order induction schema presentation: no accessibility object
or well-foundedness principle occurs in this statement. -/
def TI {A : Type} (M : A → Prop) (r : A → A → Prop) (P : A → Prop) : Prop :=
  (∀ t, M t → (∀ u, r u t → M u → P u) → P t) → ∀ t, M t → P t

/-- Abstract row predicates with only their ordinary closure and
leastness axioms. This isolates the finite-ID reasoning from their ambient
realization by well-founded accessibility. -/
structure RowAxioms (V : Nat → Term → Prop) (m : Nat) where
  guard : ∀ i, i<m → ∀ t, V i t → M V i t
  closure : ∀ i, i<m → ∀ t, M V i t → (∀ u, LT u t → M V i u → V i u) → V i t
  least : ∀ i, i<m → ∀ (P : Term → Prop),
    (∀ t, M V i t → (∀ u, LT u t → M V i u → P u) → P t) →
    ∀ t, V i t → P t

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz

theorem RowAxioms.rowTI {V m} (A : RowAxioms V m) (i : Nat) (hi : i<m) (P : Term → Prop) :
    TI (V i) LT P := by
  intro hp t ht
  have h := A.least i hi (fun t => V i t → P t)
    (fun t _ ih hv => hp t hv (fun u hlu hu => ih u hlu (A.guard i hi u hu) hu))
  exact h t ht ht

/-- Finite-index sum induction from the displayed slice schema
instances. The external index induction is ordinary natural induction. -/
theorem principalTI (S : Principal → Prop)
    (Q : Principal → Prop)
    (h : ∀ i, TI (fun a => S (i,a)) LT (fun a => Q (i,a))) :
    TI S PBefore Q := by
  intro hp p
  obtain ⟨i,a⟩ := p
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    apply h i
    intro t ht ih'
    apply hp (i,t) ht
    intro q hq hSq
    obtain ⟨j,b⟩ := q
    rcases hq with hj|⟨he,hl⟩
    · exact ih j hj b hSq
    · change j=i at he
      subst j
      exact ih' b hl hSq

theorem restrictTI {A : Type} {M N : A → Prop} {r : A → A → Prop}
    (Q : A → Prop) (hMN : ∀ x, M x → N x)
    (h : TI N r (fun x => M x → Q x)) : TI M r Q := by
  intro hp x hx
  exact h (fun t _ ih ht => hp t ht (fun u hru hu => ih u hru (hMN u hu) hu))
    x (hMN x hx) hx

/-- Relativized word induction via the single BoundClosure instance.
The predicate below is lifted from legal raw terms. It does not
require a global ordering axiom for all raw words. -/
theorem alphabetTI (S : Principal → Prop) (Q : Term → Prop)
    (h : ∀ P : Principal → Prop, TI S PBefore P) :
    TI (fun t => Legal t ∧ ∀ p∈letters t, S p) LT Q := by
  classical
  let Sub := {p : Principal // S p}
  let r : Sub → Sub → Prop := fun p q => PBefore p.val q.val
  let toTerm : List Sub → Term := fun w => wordTerm (w.map Subtype.val)
  let P : List Sub → Prop := fun w => Legal (toTerm w) → Q (toTerm w)
  have memS (w : List Sub) : ∀ p∈letters (toTerm w), S p := by
    intro p hp
    rw [show letters (toTerm w)=w.map Subtype.val from lettersWordTerm _] at hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.property
  have encodeWord (t : Term) (ht : ∀ p∈letters t, S p) : toTerm (alphabetWord S t ht)=t := by
    unfold toTerm
    rw [alphabetWord_map,wordTermLetters]
  have decodeWord (w : List Sub) :
      alphabetWord S (toTerm w) (memS w)=w := by
    apply (List.map_inj_right (f:=Subtype.val) (fun _ _ he => Subtype.ext he)).mp
    rw [alphabetWord_map]
    exact lettersWordTerm _
  intro hp
  have hprog : DecreasingWords.Progressive r P := by
    intro w hw ih hleg
    apply hp _ ⟨hleg,memS w⟩
    intro u hlu hu
    let v := alphabetWord S u hu.2
    have hv : DecreasingWords.Sorted r v := alphabetSorted S u hu.2 hu.1
    have hl : DecreasingWords.Lex r v w := by
      rw [← decodeWord w]
      exact alphabetLex S hu.2 (memS w) hlu
    have res := ih v hv hl (by simpa only [v,encodeWord] using hu.1)
    simpa only [v,encodeWord] using res
  have ht := DecreasingWords.lexTIFromOneInstance r hprog (fun hc a =>
    h (fun p => ∀ hp : S p, DecreasingWords.BoundClosure r P ⟨p,hp⟩)
      (fun p hp ih hp' => hc ⟨p,hp'⟩ (fun b hb => ih b.val hb b.property b.property))
      a.val a.property a.property)
  intro t hst
  let w := alphabetWord S t hst.2
  have res := ht w (alphabetSorted S t hst.2 hst.1) (by simpa only [w,encodeWord] using hst.1)
  simpa only [w,encodeWord] using res

#print axioms RowAxioms.rowTI
#print axioms principalTI
#print axioms alphabetTI

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz

def RN (V : Nat → Term → Prop) (m k : Nat) (t : Term) : Prop :=
  (Legal t ∧ ∀ i, i<m → ∀ u, u∈F i t → V i u) ∧ LT t (B m k)

def RA (V : Nat → Term → Prop) (m k : Nat) (p : Principal) : Prop :=
  (p.1<m ∧ V p.1 p.2) ∨ (p.1=m ∧ RN V m k p.2 ∧ O m p.2)

theorem nextRA {V m k t} (h : RN V m (k+1) t) :
    ∀ p∈letters t, RA V m k p := by
  intro p hp
  obtain ⟨i,a⟩ := p
  have hb := letter_below_single h.1.1 h.2 hp
  rcases hb with hb|⟨he,hb⟩
  · exact Or.inl ⟨hb,h.1.2 i hb a (letter_F hp)⟩
  · change i=m at he
    subst i
    have hla := letterLegal h.1.1 hp
    refine Or.inr ⟨rfl,⟨⟨hla.1,?_⟩,hb⟩,hla.2⟩
    intro i hi u hu
    exact h.1.2 i hi u (letter_F_high hi hp hu)

theorem RN_TI {V m} (A : RowAxioms V m) (k : Nat) (P : Term → Prop) :
    TI (RN V m k) LT P := by
  induction k generalizing P with
  | zero =>
    intro hp t ht
    cases ht.2
  | succ k ih =>
    apply restrictTI P (N:=fun t => Legal t ∧ ∀ p∈letters t, RA V m k p)
    · exact fun t ht => ⟨ht.1.1,nextRA ht⟩
    · apply alphabetTI
      intro Q
      apply principalTI
      intro i
      by_cases hi : i<m
      · apply restrictTI (fun a => Q (i,a)) (N:=V i)
        · intro t h
          rcases h with h|h
          · exact h.2
          · omega
        · exact A.rowTI i hi _
      · by_cases he : i=m
        · subst i
          apply restrictTI (fun a => Q (m,a)) (N:=RN V m k)
          · intro t h
            rcases h with h|h
            · omega
            · exact h.2.1
          · exact ih _
        · intro hp t ht
          rcases ht with ht|ht
          · exact False.elim (hi ht.1)
          · exact False.elim (he ht.1)

/-- The all-earlier-rows lemma, using exactly one explicit RN
induction predicate and ordinary finite syntax-size and row-number
inductions. No accessibility tree is used. -/
theorem RN_allrows {V m} (A : RowAxioms V m) (k : Nat) :
    ∀ t, RN V m k t → ∀ i, i<m → O i t → V i t := by
  apply RN_TI A k (fun t => ∀ i, i<m → O i t → V i t)
  intro t ht ih
  have smaller : ∀ s : Term, ∀ i, i<m → O i t →
      LT s t → M V i s → V i s := by
    intro s
    induction s using (measure (fun t : Term => sizeOf t)).wf.induction with
    | h s sizeIH =>
      intro i hi hot hst hMs
      have hrows : ∀ j, j<m → ∀ u, u∈F j s → V j u := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j jIH =>
          intro hj u hu
          by_cases hji : j<i
          · exact hMs.2.2 j hji u hu
          · have hleg := F_legal j s hMs.1 hu
            have hMu : M V j u := by
              refine ⟨hleg.1,hleg.2,?_⟩
              intro l hl v hv
              exact jIH l hl (by omega) v (F_nested hl s hu hv)
            have hus : LT u s := hMs.2.1 u
              (G_mono (by omega) s (F_subset_G j s hu))
            have hotj : O j t := fun v hv => hot v (G_mono (by omega) _ hv)
            exact sizeIH u (show _ from F_size j s hu) j hj hotj (trans hus hst) hMu
      have hsN : RN V m k s := ⟨⟨hMs.1,hrows⟩,trans hst ht.2⟩
      exact ih s hst hsN i hi hMs.2.1
  intro i hi hot
  apply A.closure i hi t ⟨ht.1.1,hot,fun j hj => ht.1.2 j (by omega)⟩
  intro s hst hMs
  exact smaller s i hi hot hst hMs

theorem internal_RN {V m} (A : RowAxioms V m) (k : Nat) (t : Term)
    (ht : Legal t) (hlt : LT t (B m k))
    (hbelow : ∀ u, u∈G 0 t → LT u (B m k)) : RN V m k t := by
  induction t using (measure (fun t : Term => sizeOf t)).wf.induction with
  | h t ih =>
    refine ⟨⟨ht,?_⟩,hlt⟩
    intro i hi u hu
    have hu0 := G_mono (Nat.zero_le i) t (F_subset_G i t hu)
    have hleg := F_legal i t ht hu
    have huN := ih u (F_size i t hu) hleg.1 (hbelow u hu0)
      (fun v hv => hbelow v (G_zero_nested t hu0 hv))
    exact RN_allrows A k u huN i hi hleg.2

def RLow (V : Nat → Term → Prop) (p : Principal) : Prop := p.1=0 ∧ V 0 p.2

theorem belowCutRLow {V m} (A : RowAxioms V m) {k : Nat} (hm : 0<m) {t : Term}
    (ht : Legal t) (hlt : LT t (D 0 (B m k))) : ∀ p∈letters t, RLow V p := by
  intro p hp
  obtain ⟨i,a⟩ := p
  rcases letter_below_single ht hlt hp with h|⟨he,h⟩
  · change i<0 at h; omega
  · change i=0 at he
    subst i
    have hleg := letterLegal ht hp
    have haN := internal_RN A k a hleg.1 h
      (fun u hu => trans (hleg.2 u hu) h)
    exact ⟨rfl,RN_allrows A k a haN 0 hm hleg.2⟩

/-- First-order-shaped finite cut induction, for any predicates
satisfying the row axioms. Only finite-row leastness and ordinary
numerical/finite-word inductions enter the proof. It is not yet an
encoded object-ID proof producer. -/
theorem finiteCutTI {V m} (A : RowAxioms V m) (k : Nat) (hm : 0<m)
    (Q : Term → Prop) : TI (fun t => Legal t ∧ LT t (D 0 (B m k))) LT Q := by
  apply restrictTI Q (N:=fun t => Legal t ∧ ∀ p∈letters t, RLow V p)
  · exact fun t ht => ⟨ht.1,belowCutRLow A hm ht.1 ht.2⟩
  · apply alphabetTI
    intro P
    apply principalTI
    intro i
    by_cases hi : i=0
    · subst i
      apply restrictTI (fun a => P (0,a)) (N:=V 0)
      · exact fun t ht => ht.2
      · exact A.rowTI 0 hm _
    · intro hp t ht
      exact False.elim (hi ht.1)

#print axioms RN_TI
#print axioms RN_allrows
#print axioms finiteCutTI

end ParameterFreeReaders.Buchholz
