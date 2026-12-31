
import ParameterFreeReaders.BuchholzRows

namespace ParameterFreeReaders.Buchholz

abbrev Principal := Nat × Term

def PBefore (p q : Principal) : Prop :=
  p.1<q.1 ∨ (p.1=q.1 ∧ LT p.2 q.2)

theorem pTrans {p q r : Principal} (h : PBefore p q) (h' : PBefore q r) : PBefore p r := by
  rcases h with h|⟨he,h⟩ <;> rcases h' with h'|⟨he',h'⟩
  · exact Or.inl (Nat.lt_trans h h')
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he.trans he',trans h h'⟩

def letters : Term → List Principal
  | .zero => []
  | .cons i a t => (i,a)::letters t

theorem headLE_word {i a t} (h : headLE i a t) (ht : Legal t) :
    ∀ p∈letters t, p=(i,a) ∨ PBefore p (i,a) := by
  induction t generalizing i a with
  | zero => simp [letters]
  | cons j b t ib it =>
    intro p hp
    have hh : (j,b)=(i,a) ∨ PBefore (j,b) (i,a) := by
      rcases h with h|⟨he,h⟩
      · exact Or.inr (Or.inl h)
      · rcases h with h|h
        · exact Or.inr (Or.inr ⟨he,h⟩)
        · cases he; cases h; exact Or.inl rfl
    simp only [letters,List.mem_cons] at hp
    rcases hp with hp|hp
    · rwa [hp]
    · have hl := it ht.2.2.2 ht.2.1 p hp
      rcases hl with hl|hl <;> rcases hh with hh|hh
      · exact Or.inl (hl.trans hh)
      · exact Or.inr (hl ▸ hh)
      · exact Or.inr (hh ▸ hl)
      · exact Or.inr (pTrans hl hh)

theorem legalSorted {t : Term} (h : Legal t) :
    DecreasingWords.Sorted PBefore (letters t) := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    exact ⟨headLE_word h.2.2.2 h.2.1,it h.2.1⟩

theorem ltLex {t u : Term} (h : LT t u) :
    DecreasingWords.Lex PBefore (letters t) (letters u) := by
  induction h with
  | zero => exact .prefix
  | index h => exact .head (Or.inl h)
  | arg h _ => exact .head (Or.inr ⟨rfl,h⟩)
  | tail _ ih => exact .tail ih

/-- A finite sum of arbitrary slices, indexed by natural numbers,
preserves well-foundedness with no uniform upper bound assumed. -/
theorem principalWF (P : Principal → Prop)
    (h : ∀ i, WellFounded (fun a b : {t : Term // P (i,t)} => LT a.val b.val)) :
    WellFounded (fun x y : {p : Principal // P p} => PBefore x.val y.val) := by
  have atIndex : ∀ i a (ha : P (i,a)),
      Acc (fun x y : {p : Principal // P p} => PBefore x.val y.val) ⟨(i,a),ha⟩ := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      suffices ∀ x : {t : Term // P (i,t)},
          Acc (fun x y : {p : Principal // P p} => PBefore x.val y.val) ⟨(i,x.val),x.property⟩
        from fun a ha => this ⟨a,ha⟩
      intro x
      induction x using (h i).induction with
      | h x ix =>
        constructor
        intro y hy
        obtain ⟨⟨j,b⟩,hb⟩ := y
        change j<i ∨ (j=i ∧ LT b x.val) at hy
        rcases hy with hj|⟨hj,hl⟩
        · exact ih j hj b hb
        · subst j
          exact ix ⟨b,hb⟩ hl
  constructor
  intro x
  obtain ⟨⟨i,a⟩,ha⟩ := x
  exact atIndex i a ha

/-- Explicit word of typed alphabet letters, using the supplied evidence
for each immediate letter. -/
def alphabetWord (P : Principal → Prop) :
    (t : Term) → (∀ p∈letters t, P p) → List {p : Principal // P p}
  | .zero,_ => []
  | .cons i a t,h =>
    ⟨(i,a),h _ (by simp [letters])⟩ ::
      alphabetWord P t (fun p hp => h p (by simp [letters,hp]))

theorem alphabetWord_map (P : Principal → Prop) (t : Term) (h : ∀ p∈letters t, P p) :
    (alphabetWord P t h).map Subtype.val = letters t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [alphabetWord,letters,it]

theorem alphabetSorted (P : Principal → Prop) (t : Term) (h : ∀ p∈letters t, P p)
    (ht : Legal t) :
    DecreasingWords.Sorted (fun x y : {p : Principal // P p} => PBefore x.val y.val)
      (alphabetWord P t h) := by
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    simp only [alphabetWord,DecreasingWords.Sorted]
    constructor
    · intro b hb
      have hmem := List.mem_map_of_mem (f := Subtype.val) hb
      rw [alphabetWord_map] at hmem
      rcases headLE_word ht.2.2.2 ht.2.1 b.val hmem with he|he
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr he
    · exact it _ ht.2.1

theorem alphabetLex (P : Principal → Prop) {t u : Term}
    (ht : ∀ p∈letters t, P p) (hu : ∀ p∈letters u, P p) (h : LT t u) :
    DecreasingWords.Lex (fun x y : {p : Principal // P p} => PBefore x.val y.val)
      (alphabetWord P t ht) (alphabetWord P u hu) := by
  induction h with
  | zero => exact .prefix
  | index h => exact .head (Or.inl h)
  | arg h ih => exact .head (Or.inr ⟨rfl,h⟩)
  | tail h ih => exact .tail (ih _ _)

theorem alphabetWF (P : Principal → Prop)
    (h : WellFounded (fun x y : {p : Principal // P p} => PBefore x.val y.val)) :
    WellFounded (fun x y : {t : Term // Legal t ∧ ∀ p∈letters t, P p} => LT x.val y.val) := by
  let into := fun x : {t : Term // Legal t ∧ ∀ p∈letters t, P p} =>
    (⟨alphabetWord P x.val x.property.2,alphabetSorted P x.val x.property.2 x.property.1⟩ :
      {xs : List {p : Principal // P p} //
        DecreasingWords.Sorted (fun x y => PBefore x.val y.val) xs})
  apply Subrelation.wf _
      (InvImage.wf into (DecreasingWords.wellFounded _ h))
  intro a b hab
  exact alphabetLex P a.property.2 b.property.2 hab

#print axioms principalWF
#print axioms alphabetWF

end ParameterFreeReaders.Buchholz

