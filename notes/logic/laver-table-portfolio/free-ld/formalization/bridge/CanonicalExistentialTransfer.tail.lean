namespace C1ExistentialTransfer
open C1ColoredComparison C1Canonical C1Interpolation
universe u v
variable {ι : Type u}
inductive Eqv : ColoredTree ι → ColoredTree ι → Prop where
  | refl (a) : Eqv a a
  | symm : Eqv a b → Eqv b a
  | trans : Eqv a b → Eqv b c → Eqv a c
  | node : Eqv a c → Eqv b d → Eqv (.node a b) (.node c d)
  | ld (a b c) : Eqv (.node a (.node b c)) (.node (.node a b) (.node a c))
theorem eval_eqv {A : Type v} (op : A → A → A)
    (ld : ∀ a b c, op a (op b c) = op (op a b) (op a c))
    (g : ι → A) {a b : ColoredTree ι} (h : Eqv a b) :
    a.eval op g = b.eval op g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | node _ _ ih ih' => simp [ColoredTree.eval,ih,ih']
  | ld => exact ld _ _ _
def termSetoid (ι : Type u) : Setoid (ColoredTree ι) :=
  ⟨Eqv, ⟨Eqv.refl, Eqv.symm, Eqv.trans⟩⟩
def Free (ι : Type u) := Quotient (termSetoid ι)
def word (a : ColoredTree ι) : Free ι := Quotient.mk _ a
def mul (a b : Free ι) : Free ι :=
  Quotient.liftOn₂ a b (fun a b => word (.node a b))
    (fun _ _ _ _ h h' => Quotient.sound (Eqv.node h h'))
theorem word_eq {a b : ColoredTree ι} : word a = word b ↔ Eqv a b :=
  by
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
def desc {A : Type v} (op : A → A → A)
    (ld : ∀ a b c, op a (op b c) = op (op a b) (op a c))
    (g : ι → A) : Free ι → A :=
  Quotient.lift (ColoredTree.eval op g) (fun _ _ h => eval_eqv op ld g h)
theorem desc_mul {A : Type v} (op : A → A → A)
    (ld : ∀ a b c, op a (op b c) = op (op a b) (op a c))
    (g : ι → A) (a b : Free ι) :
    desc op ld g (mul a b) = op (desc op ld g a) (desc op ld g b) := by
  induction a using Quotient.inductionOn with
  | _ a => induction b using Quotient.inductionOn with
           | _ b => rfl
theorem mul_ld (a b c : Free ι) : mul a (mul b c) = mul (mul a b) (mul a c) := by
  induction a using Quotient.inductionOn with
  | _ a => induction b using Quotient.inductionOn with
           | _ b => induction c using Quotient.inductionOn with
                    | _ c => exact Quotient.sound (Eqv.ld a b c)

-- Finite separating family, whose inequality observations persist upwards.
theorem finite_separation {A : Type u} (B : Nat → Type v)
    (f : (n : Nat) → A → B n)
    (sep : ∀ a b : A, a ≠ b → ∃ n, f n a ≠ f n b)
    (mono : ∀ n m, n ≤ m → ∀ a b, f n a ≠ f n b → f m a ≠ f m b)
    (pairs : List (A × A)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    ∃ n, ∀ p ∈ pairs, f n p.1 ≠ f n p.2 := by
  induction pairs with
  | nil => exact ⟨0, by simp⟩
  | cons p ps ih =>
    obtain ⟨n, hn⟩ := sep p.1 p.2 (hne p (by simp))
    obtain ⟨m, hm⟩ := ih (fun q hq => hne q (by simp [hq]))
    refine ⟨max n m, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact mono n (max n m) (Nat.le_max_left ..) _ _ hn
    · exact mono m (max n m) (Nat.le_max_right ..) _ _ (hm q hq)

-- Only explicit finite conjunctions of equality/inequality literals.
structure Literal (κ : Type u) where
  lhs : ColoredTree κ
  rhs : ColoredTree κ
  positive : Bool
def Holds {A : Type v} (op : A → A → A) (g : κ → A) (l : Literal κ) : Prop :=
  if l.positive then l.lhs.eval op g = l.rhs.eval op g
  else l.lhs.eval op g ≠ l.rhs.eval op g
def Sat {A : Type v} (op : A → A → A) (ls : List (Literal κ)) : Prop :=
  ∃ g : κ → A, ∀ l ∈ ls, Holds op g l
theorem eval_hom {A : Type u} {B : Type v} (op : A → A → A) (oq : B → B → B)
    (f : A → B) (hom : ∀ a b, f (op a b) = oq (f a) (f b))
    (g : κ → A) (t : ColoredTree κ) :
    f (t.eval op g) = t.eval oq (f ∘ g) := by
  induction t with
  | leaf => rfl
  | node a b ia ib => simp [ColoredTree.eval,hom,ia,ib]

-- Factor through a single monogenic separating quotient, lifting its
-- generator images to words in the actual free one-generator algebra.
theorem discriminate (B : Nat → Type v)
    (oq : (n : Nat) → B n → B n → B n)
    (ld : ∀ n a b c, oq n a (oq n b c) = oq n (oq n a b) (oq n a c))
    (gen : (n : Nat) → B n)
    (surj : ∀ n, Function.Surjective (freeDesc (oq n) (ld n) (gen n)))
    (g : (n : Nat) → ι → B n)
    (sep : ∀ a b : Free ι, a ≠ b → ∃ n, desc (oq n) (ld n) (g n) a ≠ desc (oq n) (ld n) (g n) b)
    (mono : ∀ n m, n ≤ m → ∀ a b : Free ι,
      desc (oq n) (ld n) (g n) a ≠ desc (oq n) (ld n) (g n) b →
      desc (oq m) (ld m) (g m) a ≠ desc (oq m) (ld m) (g m) b)
    (pairs : List (Free ι × Free ι)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    ∃ f : Free ι → FreeLD, (∀ a b, f (mul a b) = freeMul (f a) (f b)) ∧
      ∀ p ∈ pairs, f p.1 ≠ f p.2 := by
  classical
  obtain ⟨n, hn⟩ := finite_separation B (fun n => desc (oq n) (ld n) (g n)) sep mono pairs hne
  let lift : ι → FreeLD := fun i => Classical.choose (surj n (g n i))
  have hl (i : ι) : freeDesc (oq n) (ld n) (gen n) (lift i) = g n i :=
    Classical.choose_spec (surj n (g n i))
  let f := desc freeMul free_ld lift
  have hf (a : Free ι) : freeDesc (oq n) (ld n) (gen n) (f a) = desc (oq n) (ld n) (g n) a := by
    induction a using Quotient.inductionOn with
    | _ t =>
      change freeDesc (oq n) (ld n) (gen n) (t.eval freeMul lift) = t.eval (oq n) (g n)
      rw [eval_hom _ _ _ (freeDesc_mul _ _ _) lift t]
      have he : freeDesc (oq n) (ld n) (gen n) ∘ lift = g n := funext hl
      rw [he]
  refine ⟨f, desc_mul freeMul free_ld lift, ?_⟩
  intro p hp he
  exact hn p hp ((hf p.1).symm.trans ((congrArg (freeDesc (oq n) (ld n) (gen n)) he).trans (hf p.2)))

theorem sat_transfer {A : Type u} {B : Type v} (op : A → A → A) (oq : B → B → B)
    (disc : ∀ ps : List (A × A), (∀ p ∈ ps, p.1 ≠ p.2) →
      ∃ f : A → B, (∀ a b, f (op a b) = oq (f a) (f b)) ∧ ∀ p ∈ ps, f p.1 ≠ f p.2)
    (ls : List (Literal κ)) : Sat op ls → Sat oq ls := by
  intro h
  obtain ⟨g,hg⟩ := h
  let ps := (ls.filter (fun l => !l.positive)).map (fun l => (l.lhs.eval op g, l.rhs.eval op g))
  have hn : ∀ p ∈ ps, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hl
    have hh := hg l hm
    cases hv : l.positive
    · simpa [Holds,hv] using hh
    · simp [hv] at hp
  obtain ⟨f,hf,hd⟩ := disc ps hn
  refine ⟨f ∘ g,?_⟩
  intro l hl
  have hh := hg l hl
  cases hv : l.positive
  · simp [Holds,hv] at hh ⊢
    rw [←eval_hom op oq f hf g, ←eval_hom op oq f hf g]
    apply hd (l.lhs.eval op g, l.rhs.eval op g)
    apply List.mem_map.mpr
    refine ⟨l, List.mem_filter.mpr ⟨hl,by simp [hv]⟩,rfl⟩
  · simp [Holds,hv] at hh ⊢
    rw [←eval_hom op oq f hf g, ←eval_hom op oq f hf g,hh]

theorem step_eqv {a b : ColoredTree ι} (h : ColoredTree.FStep a b) : Eqv a b := by
  induction h with
  | root => exact Eqv.ld _ _ _
  | left c _ ih => exact Eqv.node ih (Eqv.refl c)
  | right c _ ih => exact Eqv.node (Eqv.refl c) ih
theorem fwd_eqv {a b : ColoredTree ι} (h : ColoredTree.Fwd a b) : Eqv a b := by
  induction h with
  | refl => exact Eqv.refl _
  | cons h _ ih => exact Eqv.trans (step_eqv h) ih
theorem common_eqv {a b c : ColoredTree ι} (h : ColoredTree.Fwd a c)
    (h' : ColoredTree.Fwd b c) : Eqv a b :=
  Eqv.trans (fwd_eqv h) (Eqv.symm (fwd_eqv h'))

-- An arbitrary nonempty free generating set contains a faithful copy of F1.
theorem mono_embed (i : ι) : ∃ f : FreeLD → Free ι,
    (∀ a b, f (freeMul a b) = mul (f a) (f b)) ∧ Function.Injective f := by
  let g := freeDesc mul mul_ld (word (.leaf i))
  let r := desc freeMul free_ld (fun (_ : ι) => freeX)
  have hr : (r ∘ g) = freeDesc freeMul free_ld freeX := by
    apply freeDesc_unique freeMul free_ld freeX (r ∘ g)
    · rfl
    · intro a b
      change r (g (freeMul a b)) = freeMul (r (g a)) (r (g b))
      change r (freeDesc mul mul_ld (word (.leaf i)) (freeMul a b)) = _
      rw [freeDesc_mul]
      exact desc_mul freeMul free_ld _ _ _
  have hi : freeDesc freeMul free_ld freeX = id := by
    symm
    exact freeDesc_unique freeMul free_ld freeX id rfl (by intros; rfl)
  refine ⟨g,freeDesc_mul mul mul_ld _,?_⟩
  intro a b h
  have hh := congrArg r h
  change (r ∘ g) a = (r ∘ g) b at hh
  rwa [hr,hi] at hh

theorem sat_iff_of_discrimination (i : ι)
    (disc : ∀ ps : List (Free ι × Free ι), (∀ p ∈ ps, p.1 ≠ p.2) →
      ∃ f : Free ι → FreeLD, (∀ a b, f (mul a b) = freeMul (f a) (f b)) ∧
        ∀ p ∈ ps, f p.1 ≠ f p.2)
    (ls : List (Literal κ)) : Sat (mul (ι:=ι)) ls ↔ Sat freeMul ls := by
  constructor
  · exact sat_transfer mul freeMul disc ls
  · obtain ⟨f,hf,hi⟩ := mono_embed i
    exact sat_transfer freeMul mul (fun ps hp => ⟨f,hf,fun p h he => hp p h (hi he)⟩) ls

#print axioms common_eqv
#print axioms mono_embed
#print axioms sat_iff_of_discrimination
#print axioms finite_separation
#print axioms discriminate
#print axioms sat_transfer
end C1ExistentialTransfer

namespace LaverTools.FiniteLD.Doubling
open C1ExistentialTransfer C1ColoredComparison C1Canonical C1Interpolation
def leftPowerTerm : Nat → Term
  | 0 => .x
  | k+1 => .app (leftPowerTerm k) .x
theorem canonical_mono_surj (n : Nat) : Function.Surjective
    (freeDesc (canonical n) (canonical_laws n).ld (first (canonicalRank n))) := by
  have hp (k : Nat) : Term.eval (canonical n) (first (canonicalRank n)) (leftPowerTerm k) = natColumn (canonicalRank n) k := by
    induction k with
    | zero => exact (natColumn_zero _).symm
    | succ k ih =>
      change canonical n (Term.eval (canonical n) (first (canonicalRank n)) (leftPowerTerm k)) (first (canonicalRank n)) = _
      rw [ih,(canonical_laws n).gen,natColumn_succ]
  intro a
  refine ⟨C1Canonical.word (leftPowerTerm a.val),?_⟩
  change Term.eval (canonical n) (first (canonicalRank n)) (leftPowerTerm a.val) = a
  rw [hp,natColumn_val]

theorem canonical_sat_iff (h : LT) {ι κ : Type} (i : ι) (s : ι → Nat → Bool)
    (hs : Function.Injective s) (ls : List (Literal κ)) :
    Sat (mul (ι:=ι)) ls ↔ Sat freeMul ls := by
  let e := fun i => streamCode (s i)
  let G := enumeratedGenerators h e
  have hfree (a b : C1ColoredComparison.ColoredTree ι) : a.eval GoodRow.app G = b.eval GoodRow.app G → Eqv a b := by
    intro he
    have hF := canonical_enumerated_family_free h e
      (fun i j k hj => streamCode_strict (s i) j k hj)
      (fun i => ⟨0,by change 0<1; decide⟩)
      (fun i j hij => streamCode_almost_disjoint (s i) (s j) (fun h => hij (hs h))) a b
    obtain ⟨w,ha,hb⟩ := hF.mp he
    exact common_eqv ha hb
  let g := fun n i => (G i).val.a n
  let f := fun n => desc (canonical n) (canonical_laws n).ld (g n)
  have hp (n : Nat) (t : C1ColoredComparison.ColoredTree ι) :
      t.eval (canonical n) (g n) = (t.eval GoodRow.app G).val.a n := by
    induction t with
    | leaf => rfl
    | node a b ia ib =>
      change canonical n (a.eval (canonical n) (g n)) (b.eval (canonical n) (g n)) =
        canonical n ((a.eval GoodRow.app G).val.a n) ((b.eval GoodRow.app G).val.a n)
      rw [ia,ib]
  have hsep (a b : Free ι) (hne : a ≠ b) : ∃ n, f n a ≠ f n b := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        classical
        by_cases hx : ∃ n, f n (Quotient.mk _ a) ≠ f n (Quotient.mk _ b)
        · exact hx
        · exfalso
          apply hne
          apply word_eq.mpr
          apply hfree
          apply Subtype.ext
          apply CoherentRows.ext'
          intro n
          have hh : a.eval (canonical n) (g n) = b.eval (canonical n) (g n) := by
            exact Classical.byContradiction (fun hne => hx ⟨n,hne⟩)
          simpa only [hp] using hh
  have hmono (n m : Nat) (hnm : n ≤ m) (a b : Free ι) (hn : f n a ≠ f n b) :
      f m a ≠ f m b := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro hm
        apply hn
        change a.eval (canonical n) (g n) = b.eval (canonical n) (g n)
        rw [hp,hp]
        change a.eval (canonical m) (g m) = b.eval (canonical m) (g m) at hm
        rw [hp,hp] at hm
        exact CoherentRows.rows_down _ _ m hm n hnm
  apply sat_iff_of_discrimination i _ ls
  exact discriminate (fun n => Rank (canonicalRank n)) canonical
    (fun n => (canonical_laws n).ld) (fun n => first (canonicalRank n))
    canonical_mono_surj g hsep hmono

theorem canonical_nat_sat_iff (h : LT) {κ : Type} (ls : List (Literal κ)) :
    Sat (mul (ι:=Nat)) ls ↔ Sat freeMul ls := by
  apply canonical_sat_iff h 0 (fun i n => decide (n=i)) _ ls
  intro a b he
  have hh := congrFun he a
  simp at hh
  exact hh

theorem canonical_fin_sat_iff (h : LT) (n : Nat) {κ : Type} (ls : List (Literal κ)) :
    Sat (mul (ι:=Fin (n+1))) ls ↔ Sat freeMul ls := by
  apply canonical_sat_iff h (0 : Fin (n+1)) (fun i k => decide (k=i.val)) _ ls
  intro a b he
  have hh := congrFun he a.val
  simp at hh
  exact Fin.ext hh

-- Finite disjunction of finite conjunctions is the usual classical DNF
-- presentation of quantifier-free equality formulas.
theorem canonical_nat_dnf_iff (h : LT) {κ : Type} (clauses : List (List (Literal κ))) :
    (∃ g : κ → Free Nat, ∃ ls ∈ clauses, ∀ l ∈ ls, Holds mul g l) ↔
    (∃ g : κ → FreeLD, ∃ ls ∈ clauses, ∀ l ∈ ls, Holds freeMul g l) := by
  constructor
  · rintro ⟨g,ls,hl,hg⟩
    obtain ⟨g',hg'⟩ := (canonical_nat_sat_iff h ls).mp ⟨g,hg⟩
    exact ⟨g',ls,hl,hg'⟩
  · rintro ⟨g,ls,hl,hg⟩
    obtain ⟨g',hg'⟩ := (canonical_nat_sat_iff h ls).mpr ⟨g,hg⟩
    exact ⟨g',ls,hl,hg'⟩

#print axioms canonical_nat_sat_iff
#print axioms canonical_fin_sat_iff
#print axioms canonical_nat_dnf_iff
end LaverTools.FiniteLD.Doubling

