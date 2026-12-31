
import ParameterFreeReaders.BuchholzWords

namespace ParameterFreeReaders.Buchholz

theorem W_wf (i : Nat) :
    WellFounded (fun x y : {t : Term // W i t} => LT x.val y.val) := by
  have lift (t : Term) (hacc : Acc (fun u v => M W i u ∧ LT u v) t) :
      ∀ ht : W i t, Acc (fun x y : {t : Term // W i t} => LT x.val y.val) ⟨t,ht⟩ := by
    induction hacc with
    | intro t hp ih =>
      intro ht
      constructor
      intro u hu
      exact ih u.val ⟨W_guard u.property,hu⟩ u.property
  constructor
  intro t
  exact lift _ ((W_iff i t.val).mp t.property).2 t.property

theorem letterLegal {t : Term} (ht : Legal t) {i a} (ha : (i,a)∈letters t) :
    Legal a ∧ O i a := by
  induction t with
  | zero => simp [letters] at ha
  | cons j b t ib it =>
    simp only [letters,List.mem_cons] at ha
    rcases ha with ha|ha
    · cases ha; exact ⟨ht.1,ht.2.2.1⟩
    · exact it ht.2.1 ha

theorem letter_F {i a} {t : Term} (h : (i,a)∈letters t) : a∈F i t := by
  induction t with
  | zero => simp [letters] at h
  | cons j b t ib it =>
    simp only [letters,List.mem_cons] at h
    rcases h with h|h
    · cases h; simp [F]
    · simp only [F,List.mem_append]
      exact Or.inr (it h)

theorem letter_F_high {i j a u} {t : Term} (hij : i<j) (h : (j,a)∈letters t)
    (hu : u∈F i a) : u∈F i t := by
  induction t with
  | zero => simp [letters] at h
  | cons k b t ib it =>
    simp only [letters,List.mem_cons] at h
    rcases h with h|h
    · cases h
      simp [F,show j≠i by omega,hij,hu]
    · simp only [F,List.mem_append]
      exact Or.inr (it h)

theorem letter_below_single {t b : Term} {j : Nat} (ht : Legal t) (h : LT t (D j b))
    {p : Principal} (hp : p∈letters t) : PBefore p (j,b) := by
  cases t with
  | zero => simp [letters] at hp
  | cons i a t =>
    have hhead : PBefore (i,a) (j,b) := by
      change LT (.cons i a t) (.cons j b .zero) at h
      cases h with
      | index hi => exact Or.inl hi
      | arg ha => exact Or.inr ⟨rfl,ha⟩
      | tail h => cases h
    rcases List.mem_cons.mp hp with hp|hp
    · rwa [hp]
    · rcases headLE_word ht.2.2.2 ht.2.1 p hp with he|he
      · rwa [he]
      · exact pTrans he hhead

def CutAlphabet (m k : Nat) (p : Principal) : Prop :=
  (p.1<m ∧ W p.1 p.2) ∨ (p.1=m ∧ N m k p.2 ∧ O m p.2)

theorem cutAlphabetWF (m k : Nat)
    (h : WellFounded (fun x y : {t : Term // N m k t} => LT x.val y.val)) :
    WellFounded (fun x y : {p : Principal // CutAlphabet m k p} => PBefore x.val y.val) := by
  apply principalWF
  intro i
  by_cases hi : i<m
  · let into := fun t : {t : Term // CutAlphabet m k (i,t)} =>
      (⟨t.val,by rcases t.property with h|h; exact h.2; omega⟩ : {t : Term // W i t})
    exact Subrelation.wf (fun h' => h') (InvImage.wf into (W_wf i))
  · by_cases he : i=m
    · subst i
      let into := fun t : {t : Term // CutAlphabet m k (m,t)} =>
        (⟨t.val,by rcases t.property with h|h; omega; exact h.2.1⟩ : {t : Term // N m k t})
      exact Subrelation.wf (fun h' => h') (InvImage.wf into h)
    · constructor
      intro x
      exfalso
      rcases x.property with h|h
      · exact hi h.1
      · exact he h.1

theorem nextCutAlphabet {m k t} (h : N m (k+1) t) :
    ∀ p∈letters t, CutAlphabet m k p := by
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

theorem N_wf (m k : Nat) :
    WellFounded (fun x y : {t : Term // N m k t} => LT x.val y.val) := by
  induction k with
  | zero =>
    constructor
    intro x
    exfalso
    have hzero (a : Term) (h : LT a .zero) : False := by cases h
    exact hzero _ x.property.2
  | succ k ih =>
    let into := fun t : {t : Term // N m (k+1) t} =>
      (⟨t.val,t.property.1.1,nextCutAlphabet t.property⟩ :
        {t : Term // Legal t ∧ ∀ p∈letters t, CutAlphabet m k p})
    exact Subrelation.wf (fun h => h)
      (InvImage.wf into (alphabetWF _ (cutAlphabetWF m k ih)))

#print axioms N_wf

end ParameterFreeReaders.Buchholz



namespace ParameterFreeReaders.Buchholz

theorem N_allrows (m k : Nat) (t : {t : Term // N m k t}) :
    ∀ i, i<m → O i t.val → W i t.val := by
  induction t using (N_wf m k).induction with
  | h t ih =>
    have smaller : ∀ s : Term, ∀ i, i<m → O i t.val →
        LT s t.val → M W i s → W i s := by
      intro s
      induction s using (measure (fun t : Term => sizeOf t)).wf.induction with
      | h s sizeIH =>
        intro i hi hot hst hMs
        have hrows : ∀ j, j<m → ∀ u, u∈F j s → W j u := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j jIH =>
            intro hj u hu
            by_cases hji : j<i
            · exact hMs.2.2 j hji u hu
            · have hleg := F_legal j s hMs.1 hu
              have hMu : M W j u := by
                refine ⟨hleg.1,hleg.2,?_⟩
                intro l hl v hv
                exact jIH l hl (by omega) v (F_nested hl s hu hv)
              have hus : LT u s := hMs.2.1 u
                (G_mono (by omega) s (F_subset_G j s hu))
              have hotj : O j t.val := fun v hv => hot v (G_mono (by omega) _ hv)
              exact sizeIH u (show _ from F_size j s hu) j hj hotj (trans hus hst) hMu
        have hsN : N m k s := ⟨⟨hMs.1,hrows⟩,trans hst t.property.2⟩
        exact ih ⟨s,hsN⟩ hst i hi hMs.2.1
    intro i hi hot
    apply W_closed ⟨t.property.1.1,hot,fun j hj => t.property.1.2 j (by omega)⟩
    intro s hst hMs
    exact smaller s i hi hot hst hMs

#print axioms N_allrows

end ParameterFreeReaders.Buchholz



namespace ParameterFreeReaders.Buchholz

theorem G_zero_nested (t : Term) {u v : Term} (hu : u∈G 0 t) (hv : v∈G 0 u) :
    v∈G 0 t := by
  induction t with
  | zero => simp [G] at hu
  | cons i a t ia it =>
    simp [G] at hu ⊢
    rcases hu with h|h|h
    · subst u; exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inl (ia h))
    · exact Or.inr (Or.inr (it h))

theorem internal_N (m k : Nat) (t : Term) (ht : Legal t)
    (hlt : LT t (B m k)) (hbelow : ∀ u, u∈G 0 t → LT u (B m k)) : N m k t := by
  induction t using (measure (fun t : Term => sizeOf t)).wf.induction with
  | h t ih =>
    refine ⟨⟨ht,?_⟩,hlt⟩
    intro i hi u hu
    have hu0 := G_mono (Nat.zero_le i) t (F_subset_G i t hu)
    have hleg := F_legal i t ht hu
    have huN := ih u (F_size i t hu) hleg.1 (hbelow u hu0)
      (fun v hv => hbelow v (G_zero_nested t hu0 hv))
    exact N_allrows m k ⟨u,huN⟩ i hi hleg.2

def LowAlphabet (p : Principal) : Prop := p.1=0 ∧ W 0 p.2

theorem lowAlphabetWF :
    WellFounded (fun x y : {p : Principal // LowAlphabet p} => PBefore x.val y.val) := by
  let into := fun t : {p : Principal // LowAlphabet p} =>
    (⟨t.val.2,t.property.2⟩ : {t : Term // W 0 t})
  apply Subrelation.wf _ (InvImage.wf into (W_wf 0))
  intro x y h
  rcases h with h|h
  · have hx := x.property.1
    have hy := y.property.1
    omega
  · exact h.2

theorem belowCut_low {m k : Nat} (hm : 0<m) {t : Term} (ht : Legal t)
    (hlt : LT t (D 0 (B m k))) : ∀ p∈letters t, LowAlphabet p := by
  intro p hp
  obtain ⟨i,a⟩ := p
  rcases letter_below_single ht hlt hp with h|⟨he,h⟩
  · change i<0 at h; omega
  · change i=0 at he
    subst i
    have hleg := letterLegal ht hp
    have haN := internal_N m k a hleg.1 h
      (fun u hu => trans (hleg.2 u hu) h)
    exact ⟨rfl,N_allrows m k ⟨a,haN⟩ 0 hm hleg.2⟩

/-- The strict conventional finite-index Buchholz cut has well-founded
comparison. Proof uses exactly the finite-row closure argument and
decreasing-word induction. This is an ambient Lean theorem, not an
object-ID derivation or a proof of its classical ordinal value. -/
theorem finiteCutWF (m k : Nat) (hm : 0<m) :
    WellFounded (fun x y : {t : Term // Legal t ∧ LT t (D 0 (B m k))} => LT x.val y.val) := by
  let into := fun t : {t : Term // Legal t ∧ LT t (D 0 (B m k))} =>
    (⟨t.val,t.property.1,belowCut_low hm t.property.1 t.property.2⟩ :
      {t : Term // Legal t ∧ ∀ p∈letters t, LowAlphabet p})
  exact Subrelation.wf (fun h => h) (InvImage.wf into (alphabetWF _ lowAlphabetWF))

#print axioms G_zero_nested
#print axioms internal_N
#print axioms finiteCutWF

end ParameterFreeReaders.Buchholz



namespace ParameterFreeReaders.Buchholz

theorem towerCofinal (m : Nat) (t : Term) (h : Bounded m t) :
    ∃ k, 0<k ∧ LT t (B m k) := by
  induction t with
  | zero => exact ⟨1,by decide,.zero⟩
  | cons i a t ia it =>
    by_cases hi : i<m
    · exact ⟨1,by decide,.index hi⟩
    · have he : i=m := by have := h.1; omega
      subst i
      obtain ⟨k,hk,hlt⟩ := ia h.2.1
      exact ⟨k+1,by omega,.arg hlt⟩

theorem belowHigher_head {m i : Nat} {a t : Term}
    (h : LT (.cons i a t) (D (m+1) .zero)) : i≤m := by
  change LT (.cons i a t) (.cons (m+1) .zero .zero) at h
  cases h with
  | index h => omega
  | arg h => cases h
  | tail h => cases h

theorem boundedBelowHigher (m : Nat) (t : Term) (ht : Legal t)
    (hlt : LT t (D (m+1) .zero))
    (hG : ∀ u, u∈G 0 t → LT u (D (m+1) .zero)) : Bounded m t := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    refine ⟨belowHigher_head hlt,?_,?_⟩
    · have hmem : a∈G 0 (.cons i a t) := by simp [G]
      exact ia ht.1 (hG a hmem) (fun u hu => hG u (G_zero_nested _ hmem hu))
    · have htail : LT t (D (m+1) .zero) := by
        cases t with
        | zero => exact .zero
        | cons j b t' =>
          have hb := letter_below_single ht hlt (p := (j,b)) (by simp [letters])
          rcases hb with h|⟨he,h⟩
          · exact .index h
          · change LT b .zero at h
            cases h
      exact it ht.2.1 htail (fun u hu => hG u (by simp [G,hu]))

/-- Exact syntactic cofinality in the first fresh-cardinal cut. The
classical semantic identification with ψ-values is a distinct theorem,
not claimed by this syntax result. -/
theorem collapsedTowerCofinal (m : Nat) {t : Term} (ht : Legal t)
    (hlt : LT t (D 0 (D (m+1) .zero))) :
    ∃ k, 0<k ∧ LT t (D 0 (B m k)) := by
  cases t with
  | zero => exact ⟨1,by decide,.zero⟩
  | cons i a t =>
    have hb := letter_below_single ht hlt (p := (i,a)) (by simp [letters])
    rcases hb with h|⟨he,h⟩
    · change i<0 at h; omega
    · change i=0 at he
      subst i
      have hbounded := boundedBelowHigher m a ht.1 h
        (fun u hu => trans (ht.2.2.1 u hu) h)
      obtain ⟨k,hk,hlt⟩ := towerCofinal m a hbounded
      exact ⟨k,hk,.arg hlt⟩

theorem collapsedTowerBelow (m k : Nat) :
    LT (D 0 (B m k)) (D 0 (D (m+1) .zero)) := by
  apply LT.arg
  cases k with
  | zero => exact .zero
  | succ k => exact .index (by omega)

#print axioms towerCofinal
#print axioms collapsedTowerCofinal
#print axioms collapsedTowerBelow

end ParameterFreeReaders.Buchholz


namespace ParameterFreeReaders.Buchholz

def FreshCut (m : Nat) := {t : Term // Legal t ∧ LT t (D 0 (D (m+1) .zero))}

theorem freshCutWF (m : Nat) (hm : 0<m) :
    WellFounded (fun x y : FreshCut m => LT x.val y.val) := by
  have lift (k : Nat) (t : {a : Term // Legal a ∧ LT a (D 0 (B m k))})
      (ht : Acc (fun x y : {a : Term // Legal a ∧ LT a (D 0 (B m k))} => LT x.val y.val) t) :
      Acc (fun x y : FreshCut m => LT x.val y.val)
        ⟨t.val,t.property.1,trans t.property.2 (collapsedTowerBelow m k)⟩ := by
    induction ht with
    | intro t hp ih =>
      constructor
      intro u hu
      let v : {a : Term // Legal a ∧ LT a (D 0 (B m k))} :=
        ⟨u.val,u.property.1,trans hu t.property.2⟩
      exact ih v hu
  constructor
  intro t
  obtain ⟨k,_,hk⟩ := collapsedTowerCofinal m t.property.1 t.property.2
  exact lift k ⟨t.val,t.property.1,hk⟩ ((finiteCutWF m k hm).apply _)

#print axioms freshCutWF

end ParameterFreeReaders.Buchholz
