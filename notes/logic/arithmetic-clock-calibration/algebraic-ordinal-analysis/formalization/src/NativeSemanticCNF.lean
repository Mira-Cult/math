import NativeSemanticExp
namespace NativeLazyReceipt.Semantic
namespace Polynomial
set_option maxHeartbeats 1000000

def BelowEq {α : Type} (r : α → α → Prop) (a b : α) := r a b ∨ a=b
def Sorted {α : Type} (r : α → α → Prop) (l : List α) : Prop :=
  l.Pairwise (fun a b => BelowEq r b a)
abbrev Terms {α : Type} (r : α → α → Prop) := {l : List α // Sorted r l}
def Less {α : Type} {r : α → α → Prop} (a b : Terms r) : Prop := List.Lex r a.val b.val

theorem sorted_tail {α : Type} {r : α → α → Prop} {a : α} {l : List α}
    (h : Sorted r (a::l)) : Sorted r l := (List.pairwise_cons.mp h).2

theorem sorted_head {α : Type} {r : α → α → Prop} {a : α} {l : List α}
    (h : Sorted r (a::l)) : ∀ x, x∈l → BelowEq r x a := (List.pairwise_cons.mp h).1

theorem acc_nil {α : Type} {r : α → α → Prop} (h : Sorted r ([] : List α)) :
    Acc (@Less α r) ⟨[],h⟩ := by
  apply Acc.intro
  intro y p
  obtain ⟨ys,hs⟩ := y
  change List.Lex r ys [] at p
  cases p

/-- Prefixing a fixed exponent preserves accessibility of the
    tail if every sorted list with strictly smaller head is
    already accessible. -/
theorem acc_prefix {α : Type} {r : α → α → Prop} (a : α)
    (small : ∀ b l (hs : Sorted r (b::l)), r b a → Acc (@Less α r) ⟨b::l,hs⟩)
    (xs : Terms r) (hx : Acc (@Less α r) xs) :
    ∀ h : Sorted r (a::xs.val), Acc (@Less α r) ⟨a::xs.val,h⟩ := by
  induction hx with
  | intro xs hxs ih =>
    intro h
    apply Acc.intro
    intro y hy
    obtain ⟨l,hl⟩ := y
    change List.Lex r l (a::xs.val) at hy
    cases hy with
    | nil => exact acc_nil hl
    | @rel b bs c cs hbc => exact small b bs hl hbc
    | @cons b bs cs htail =>
      exact ih ⟨bs,sorted_tail hl⟩ htail hl

theorem acc_head {α : Type} {r : α → α → Prop} (a : α) (ha : Acc r a) :
    ∀ l (hs : Sorted r l), (∀ x, x∈l → BelowEq r x a) → Acc (@Less α r) ⟨l,hs⟩ := by
  induction ha with
  | intro a hacc ih =>
    intro l
    induction l with
    | nil => intro hs _; exact acc_nil hs
    | cons b bs ib =>
      intro hs bound
      rcases bound b (by simp) with hb|hb
      · exact ih b hb (b::bs) hs (fun x hx => by
          rcases List.mem_cons.mp hx with e|he
          · exact Or.inr e
          · exact sorted_head hs x he)
      · subst b
        have htail := ib (sorted_tail hs) (fun x hx => bound x (by simp [hx]))
        exact acc_prefix a (fun c cs hc hlt =>
          ih c hlt (c::cs) hc (fun x hx => by
            rcases List.mem_cons.mp hx with e|he
            · exact Or.inr e
            · exact sorted_head hc x he))
          ⟨bs,sorted_tail hs⟩ htail hs

theorem acc_sorted {α : Type} {r : α → α → Prop} (l : List α) (hs : Sorted r l)
    (h : ∀ x, x∈l → Acc r x) : Acc (@Less α r) ⟨l,hs⟩ := by
  cases l with
  | nil => exact acc_nil hs
  | cons a as =>
    exact acc_head a (h a (by simp)) (a::as) hs (fun x hx => by
      rcases List.mem_cons.mp hx with e|he
      · exact Or.inr e
      · exact sorted_head hs x he)

theorem wf {α : Type} {r : α → α → Prop} (h : WellFounded r) : WellFounded (@Less α r) :=
  ⟨fun q => acc_sorted q.val q.property (fun x _ => h.apply x)⟩


inductive CNF : Type where
  | mk : List CNF → CNF

mutual
  inductive CLT : CNF → CNF → Prop where
    | intro {xs ys : List CNF} : CListLT xs ys → CLT (.mk xs) (.mk ys)
  inductive CListLT : List CNF → List CNF → Prop where
    | nil {a l} : CListLT [] (a::l)
    | cons {a xs ys} : CListLT xs ys → CListLT (a::xs) (a::ys)
    | rel {a b xs ys} : CLT a b → CListLT (a::xs) (b::ys)
end

theorem listLT_lex {l m : List CNF} : CListLT l m ↔ List.Lex CLT l m := by
  constructor
  · intro h
    induction l generalizing m with
    | nil => cases h; exact .nil
    | cons a l ih =>
      cases h with
      | cons h => exact .cons (ih h)
      | rel h => exact .rel h
  · intro h
    induction h with
    | nil => exact .nil
    | cons h ih => exact .cons ih
    | rel h => exact .rel h


inductive Valid : CNF → Prop where
  | mk {xs : List CNF} : (∀ x, x∈xs → Valid x) → Sorted CLT xs → Valid (.mk xs)

def VLT (a b : CNF) : Prop := Valid a ∧ Valid b ∧ CLT a b

theorem sorted_valid (xs : List CNF) (h : Sorted CLT xs)
    (hv : ∀ x, x∈xs → Valid x) : Sorted VLT xs := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    apply List.Pairwise.cons
    · intro b hb
      rcases sorted_head h b hb with hlt|eq
      · exact Or.inl ⟨hv b (by simp [hb]),hv a (by simp),hlt⟩
      · exact Or.inr eq
    · exact ih (sorted_tail h) (fun b hb => hv b (by simp [hb]))

theorem lex_valid {xs ys : List CNF} (h : List.Lex CLT xs ys)
    (hx : ∀ x, x∈xs → Valid x) (hy : ∀ y, y∈ys → Valid y) :
    List.Lex VLT xs ys := by
  induction h with
  | nil => exact .nil
  | cons h ih => exact .cons (ih (fun x h => hx x (by simp [h])) (fun y h => hy y (by simp [h])))
  | rel h => exact .rel ⟨hx _ (by simp),hy _ (by simp),h⟩

def unpack (t : CNF) : List CNF := match t with | .mk xs => xs

theorem valid_children {t : CNF} (h : Valid t) : ∀ x, x∈unpack t → Valid x := by
  cases h with
  | mk h _ => exact h

theorem valid_sorted {t : CNF} (h : Valid t) : Sorted CLT (unpack t) := by
  cases h with
  | mk _ h => exact h

def packed (t : CNF) (h : Valid t) : Terms VLT :=
  ⟨unpack t,sorted_valid _ (valid_sorted h) (valid_children h)⟩

theorem packed_less {t u : CNF} (h : VLT t u) :
    Less (packed t h.1) (packed u h.2.1) := by
  obtain ⟨ht,hu,h⟩ := h
  cases h with
  | intro h => exact lex_valid (listLT_lex.mp h) (valid_children ht) (valid_children hu)

theorem acc_unpack (p : Terms VLT) (h : Acc Less p) :
    ∀ (t : CNF) (ht : Valid t), packed t ht = p → Acc VLT t := by
  induction h with
  | intro p hp ih =>
    intro t ht he
    apply Acc.intro
    intro u hu
    have hl := packed_less hu
    rw [he] at hl
    exact ih _ hl u hu.1 rfl

theorem valid_acc {t : CNF} (h : Valid t) : Acc VLT t := by
  induction h with
  | @mk xs h hs ih =>
    exact acc_unpack (packed (.mk xs) (.mk h hs))
      (acc_sorted xs (sorted_valid xs hs h) ih) (.mk xs) (.mk h hs) rfl

abbrev Ord := {t : CNF // Valid t}
def ordLT (a b : Ord) : Prop := CLT a.val b.val

theorem ord_wf : WellFounded ordLT := by
  have h : ∀ a : Ord, Acc ordLT a := by
    intro a
    have ha := valid_acc a.property
    have aux : ∀ t, Acc VLT t → ∀ ht : Valid t, Acc ordLT ⟨t,ht⟩ := by
      intro t ht
      induction ht with
      | intro t h ih =>
        intro hv
        apply Acc.intro
        intro y hy
        exact ih y.val ⟨y.property,hv,hy⟩ y.property
    exact aux a.val ha a.property
  exact ⟨h⟩


theorem CLT.trans {a b c : CNF} (h : CLT a b) (k : CLT b c) : CLT a c := by
  apply CLT.rec (motive_1:=fun a b _ => ∀ c, CLT b c → CLT a c)
    (motive_2:=fun a b _ => ∀ c, CListLT b c → CListLT a c) _ _ _ _ h c k
  · intro xs ys h ih c k
    cases k with
    | intro k => exact .intro (ih _ k)
  · intro a l c h
    cases h <;> exact .nil
  · intro a xs ys h ih c k
    cases k with
    | cons k => exact .cons (ih _ k)
    | rel k => exact .rel k
  · intro a b xs ys h ih c k
    cases k with
    | cons _ => exact .rel h
    | rel k => exact .rel (ih _ k)

theorem CLT.trichotomy (a b : CNF) : CLT a b ∨ a=b ∨ CLT b a := by
  apply CNF.rec (motive_1:=fun a => ∀ b, CLT a b ∨ a=b ∨ CLT b a)
    (motive_2:=fun xs => ∀ ys, CListLT xs ys ∨ xs=ys ∨ CListLT ys xs) _ _ _ a b
  · intro xs ih b
    cases b with
    | mk ys =>
      rcases ih ys with h|h|h
      · exact Or.inl (.intro h)
      · exact Or.inr (Or.inl (congrArg CNF.mk h))
      · exact Or.inr (Or.inr (.intro h))
  · intro ys
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons y ys => exact Or.inl .nil
  · intro x xs ihx ihxs ys
    cases ys with
    | nil => exact Or.inr (Or.inr .nil)
    | cons y ys =>
      rcases ihx y with h|h|h
      · exact Or.inl (.rel h)
      · subst y
        rcases ihxs ys with h|h|h
        · exact Or.inl (.cons h)
        · exact Or.inr (Or.inl (congrArg (List.cons x) h))
        · exact Or.inr (Or.inr (.cons h))
      · exact Or.inr (Or.inr (.rel h))

def ordZero : Ord := ⟨.mk [],.mk (fun x h => False.elim (by cases h)) .nil⟩

theorem ord_zero_min (q : Ord) : ¬ ordLT q ordZero := by
  intro h
  obtain ⟨t,ht⟩ := q
  cases t with
  | mk xs =>
    change CLT (.mk xs) (.mk []) at h
    cases h with
    | intro h => cases h

def ordScale : Scale Ord :=
  { lt := ordLT
    wf := ord_wf
    zero := ordZero
    trans := CLT.trans
    trichotomy := fun a b => by
      rcases CLT.trichotomy a.val b.val with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    zero_min := ord_zero_min }


theorem CLT.irrefl (a : CNF) : ¬ CLT a a := by
  apply CNF.rec (motive_1:=fun a => ¬ CLT a a)
    (motive_2:=fun l => ¬ CListLT l l) _ _ _ a
  · intro xs ih h
    cases h with
    | intro h => exact ih h
  · intro h
    cases h
  · intro x xs ihx ihxs h
    cases h with
    | cons h => exact ihxs h
    | rel h => exact ihx h

theorem CListLT.trans {a b c : List CNF} (h : CListLT a b) (k : CListLT b c) : CListLT a c := by
  have e := CLT.trans (CLT.intro h) (CLT.intro k)
  cases e with
  | intro h => exact h

theorem CListLT.irrefl (a : List CNF) : ¬ CListLT a a := fun h => CLT.irrefl (.mk a) (.intro h)

theorem CListLT.trichotomy (a b : List CNF) : CListLT a b ∨ a=b ∨ CListLT b a := by
  rcases CLT.trichotomy (.mk a) (.mk b) with h|h|h
  · cases h with | intro h => exact Or.inl h
  · injection h with h; exact Or.inr (Or.inl h)
  · cases h with | intro h => exact Or.inr (Or.inr h)

theorem CLT.le_of_not_lt {a b : CNF} (h : ¬ CLT a b) : BelowEq CLT b a := by
  rcases CLT.trichotomy a b with e|e|e
  · exact False.elim (h e)
  · exact Or.inr e.symm
  · exact Or.inl e

theorem lt_of_lt_le {a b c : CNF} (h : CLT a b) (e : BelowEq CLT b c) : CLT a c := by
  cases e with
  | inl e => exact h.trans e
  | inr e => exact e ▸ h

theorem le_lt_of_le_lt {a b c : CNF} (h : BelowEq CLT a b) (e : CLT b c) : CLT a c := by
  cases h with
  | inl h => exact h.trans e
  | inr h => exact h.symm ▸ e

noncomputable def cut (a : CNF) : List CNF → List CNF
  | [] => []
  | x::xs => by
    classical
    exact if CLT x a then [] else x::cut a xs

noncomputable def addPowList (xs : List CNF) (a : CNF) : List CNF := cut a xs ++ [a]

theorem cut_mem (a : CNF) (xs : List CNF) : ∀ x, x ∈ cut a xs → x∈xs := by
  intro x hx
  induction xs with
  | nil => simp [cut] at hx
  | cons b bs ih =>
    simp only [cut] at hx
    split at hx
    · cases hx
    · rcases List.mem_cons.mp hx with e|e
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ih e))

theorem cut_above (a : CNF) (xs : List CNF) :
    ∀ x, x∈cut a xs → BelowEq CLT a x := by
  intro x hx
  induction xs with
  | nil => simp [cut] at hx
  | cons b bs ih =>
    simp only [cut] at hx
    split at hx
    · cases hx
    · rename_i hn
      rcases List.mem_cons.mp hx with e|e
      · subst x; exact CLT.le_of_not_lt hn
      · exact ih e

theorem cut_sorted (a : CNF) (xs : List CNF) (hs : Sorted CLT xs) :
    Sorted CLT (cut a xs) := by
  induction xs with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [cut]
    split
    · exact .nil
    · exact .cons (fun x hx => sorted_head hs x (cut_mem a bs x hx)) (ih (sorted_tail hs))

theorem addPow_valid {xs : List CNF} {a : CNF}
    (hxs : Valid (.mk xs)) (ha : Valid a) : Valid (.mk (addPowList xs a)) := by
  apply Valid.mk
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact valid_children hxs x (cut_mem a xs x h)
    · simp at h
      exact h.symm ▸ ha
  · unfold addPowList Sorted
    apply List.pairwise_append.mpr
    refine ⟨cut_sorted a xs (valid_sorted hxs),List.pairwise_singleton _ _,?_⟩
    intro x hx y hy
    simp at hy
    subst y
    exact cut_above a xs x hx

noncomputable def ordAdvance (γ a : Ord) : Ord :=
  ⟨.mk (addPowList (unpack γ.val) a.val),
    addPow_valid (by cases γ with | mk t ht => cases t; exact ht) a.property⟩

theorem addPow_gt (xs : List CNF) (a : CNF) : CListLT xs (addPowList xs a) := by
  induction xs with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [addPowList,cut] at *
    split
    · exact .rel ‹CLT b a›
    · exact .cons ih

theorem ordAdvance_gt (γ a : Ord) : ordLT γ (ordAdvance γ a) := by
  cases γ with
  | mk t ht =>
    cases t with
    | mk xs => exact .intro (addPow_gt xs a.val)

theorem list_le_prefix (xs ys : List CNF) : BelowEq CListLT xs (xs++ys) := by
  induction xs with
  | nil =>
    cases ys
    · exact Or.inr rfl
    · exact Or.inl .nil
  | cons b bs ih =>
    rcases ih with h|h
    · exact Or.inl (.cons h)
    · exact Or.inr (congrArg (List.cons b) h)

theorem addPowHead_mono {b a : CNF} {bs : List CNF} (h : ¬ CLT b a) :
    BelowEq CListLT [a] (b::(cut a bs ++ [a])) := by
  rcases CLT.le_of_not_lt h with e|e
  · exact Or.inl (.rel e)
  · subst b
    apply Or.inl
    apply CListLT.cons
    cases cut a bs with
    | nil => exact .nil
    | cons x xs => exact .nil

theorem addPow_mono {xs ys : List CNF} (h : CListLT xs ys) (a : CNF) :
    BelowEq CListLT (addPowList xs a) (addPowList ys a) := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases h with
    | @nil b bs =>
      simp only [addPowList,cut]
      by_cases hb : CLT b a
      · simp [hb, BelowEq]
      · rw [ite_eq_right hb]
        exact addPowHead_mono hb
  | cons b bs ih =>
    cases h with
    | @cons _ _ cs h =>
      simp only [addPowList,cut]
      by_cases hb : CLT b a
      · simp [hb,BelowEq]
      · rw [ite_eq_right hb,ite_eq_right hb]
        rcases ih h with e|e
        · exact Or.inl (.cons e)
        · exact Or.inr (congrArg (List.cons b) e)
    | @rel _ c _ cs hbc =>
      simp only [addPowList,cut]
      by_cases hc : CLT c a
      · have hb := hbc.trans hc
        simp [hb,hc,BelowEq]
      · rw [ite_eq_right hc]
        by_cases hb : CLT b a
        · rw [ite_eq_left hb]
          exact addPowHead_mono hc
        · rw [ite_eq_right hb]
          exact Or.inl (.rel hbc)

theorem ordAdvance_mono {γ δ : Ord} (h : ordScale.le γ δ) (a : Ord) :
    ordScale.le (ordAdvance γ a) (ordAdvance δ a) := by
  rcases h with h|h
  · cases γ with
    | mk g hg =>
      cases δ with
      | mk d hd =>
        cases h with
        | intro h =>
          rcases addPow_mono h a.val with e|e
          · exact Or.inl (.intro e)
          · exact Or.inr (Subtype.ext (congrArg CNF.mk e))
  · subst δ; exact Or.inr rfl


theorem CLT.not_raw_zero (t : CNF) : ¬ CLT t (.mk []) := by
  intro h
  cases h with
  | intro h => cases h

theorem cut_zero (xs : List CNF) : cut (.mk []) xs = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [cut,CLT.not_raw_zero,ih]

theorem list_zero_gap (xs ys : List CNF) (h : CListLT ys (xs++[.mk []])) :
    BelowEq CListLT ys xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | nil => exact Or.inr rfl
    | cons h => cases h
    | rel h => exact False.elim (CLT.not_raw_zero _ h)
  | cons b bs ih =>
    cases h with
    | nil => exact Or.inl .nil
    | cons h =>
      rcases ih _ h with e|e
      · exact Or.inl (.cons e)
      · exact Or.inr (congrArg (List.cons b) e)
    | rel h => exact Or.inl (.rel h)

theorem ordAdvance_zero_gap (γ k : Ord) (h : ordScale.lt k (ordAdvance γ ordZero)) :
    ordScale.le k γ := by
  cases γ with
  | mk g hg =>
    cases g with
    | mk xs =>
      cases k with
      | mk t ht =>
        cases t with
        | mk ys =>
          change CLT (.mk ys) (.mk (addPowList xs (.mk []))) at h
          unfold addPowList at h
          rw [cut_zero] at h
          cases h with
          | intro h =>
            rcases list_zero_gap xs ys h with h|h
            · exact Or.inl (.intro h)
            · exact Or.inr (Subtype.ext (congrArg CNF.mk h))

noncomputable def lowTail (a : CNF) : List CNF → List CNF
  | [] => []
  | x::xs => by
    classical
    exact if CLT x a then x::xs else lowTail a xs

theorem cut_split (a : CNF) (xs : List CNF) : cut a xs ++ lowTail a xs = xs := by
  classical
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : CLT b a <;> simp [cut,lowTail,h,ih]

theorem lowTail_below (a : CNF) (xs : List CNF) (hs : Sorted CLT xs) :
    ∀ x, x∈lowTail a xs → CLT x a := by
  classical
  induction xs with
  | nil => intro x h; cases h
  | cons b bs ih =>
    intro x hx
    simp only [lowTail] at hx
    split at hx
    · rename_i h
      rcases List.mem_cons.mp hx with e|e
      · subst x; exact h
      · exact le_lt_of_le_lt (sorted_head hs x e) h
    · exact ih (sorted_tail hs) x hx

theorem not_lt_of_le_reverse {a b : CNF} (h : BelowEq CLT a b) : ¬ CLT b a := by
  intro h'
  rcases h with h|h
  · exact CLT.irrefl _ (h.trans h')
  · subst b
    exact CLT.irrefl _ h'

theorem cut_append_above (a : CNF) (p xs : List CNF)
    (hp : ∀ x, x∈p → BelowEq CLT a x) : cut a (p++xs) = p++cut a xs := by
  classical
  induction p with
  | nil => rfl
  | cons b bs ih =>
    have hn := not_lt_of_le_reverse (hp b (by simp))
    simp [cut,hn,ih (fun x h => hp x (by simp [h]))]

theorem cut_all_above (a : CNF) (p : List CNF) (hp : ∀ x, x∈p → BelowEq CLT a x) :
    cut a p = p := by
  have h := cut_append_above a p [] hp
  simpa [cut] using h

theorem addPow_append (p xs : List CNF) (a : CNF)
    (hp : ∀ x, x∈p → BelowEq CLT a x) :
    addPowList (p++xs) a = p++addPowList xs a := by
  simp [addPowList,cut_append_above a p xs hp,List.append_assoc]

theorem addPow_below {a b : CNF} (h : CLT b a) (xs : List CNF)
    (hs : ∀ x, x∈xs → CLT x a) :
    ∀ x, x∈addPowList xs b → CLT x a := by
  intro x hx
  rcases List.mem_append.mp hx with e|e
  · exact hs x (cut_mem b xs x e)
  · simp at e; exact e.symm ▸ h

theorem CListLT.append_left (p : List CNF) {xs ys : List CNF} (h : CListLT xs ys) :
    CListLT (p++xs) (p++ys) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .cons ih

theorem tail_lt_single (xs : List CNF) (a : CNF) (h : ∀ x, x∈xs → CLT x a) :
    CListLT xs [a] := by
  cases xs with
  | nil => exact .nil
  | cons b bs => exact .rel (h b (by simp))

theorem le_list_trans {a b c : List CNF} (h : BelowEq CListLT a b) (e : BelowEq CListLT b c) :
    BelowEq CListLT a c := by
  rcases h with h|h <;> rcases e with e|e
  · exact Or.inl (h.trans e)
  · exact Or.inl (e ▸ h)
  · exact Or.inl (h.symm ▸ e)
  · exact Or.inr (h.trans e)

theorem list_below_prefix (p ys : List CNF) (a : CNF)
    (h : CListLT ys (p++[a])) (hs : Sorted CLT ys) :
    BelowEq CListLT ys p ∨ ∃ u, ys=p++u ∧ ∀ x, x∈u → CLT x a := by
  induction p generalizing ys with
  | nil =>
    simp only [List.nil_append] at h
    cases h with
    | nil => exact Or.inl (Or.inr rfl)
    | cons h => cases h
    | @rel b _ bs _ h =>
      refine Or.inr ⟨b::bs,rfl,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · subst x; exact h
      · exact le_lt_of_le_lt (sorted_head hs x e) h
  | cons b bs ih =>
    cases h with
    | nil => exact Or.inl (Or.inl .nil)
    | rel h => exact Or.inl (Or.inl (.rel h))
    | @cons _ cs _ h =>
      rcases ih cs h (sorted_tail hs) with e|⟨u,e,hu⟩
      · rcases e with e|e
        · exact Or.inl (Or.inl (.cons e))
        · exact Or.inl (Or.inr (congrArg (List.cons b) e))
      · exact Or.inr ⟨u,congrArg (List.cons b) e,hu⟩


theorem addPow_le_mono {xs ys : List CNF} (h : BelowEq CListLT xs ys) (a : CNF) :
    BelowEq CListLT (addPowList xs a) (addPowList ys a) := by
  rcases h with h|h
  · exact addPow_mono h a
  · subst ys; exact Or.inr rfl

theorem list_chain_mono (d : Nat → List CNF) (β : Nat → CNF)
    (step : ∀ i, d (i+1) = addPowList (d i) (β i)) :
    ∀ n m, n≤m → BelowEq CListLT (d n) (d m) := by
  intro n m h
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact Or.inr rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact Or.inr rfl
    · apply le_list_trans (ih (by omega))
      rw [step]
      exact Or.inl (addPow_gt _ _)

/-- Repeat each lower exponent along the actual fair stream. To
    dominate any finite lower CNF, append its exponents in order:
    the intervening additions never erase the achieved inequality
    because addition of one ω^β is monotone in its left operand. -/
theorem cover_tail (a : CNF) (d : Nat → List CNF) (β : Nat → CNF)
    (step : ∀ i, d (i+1) = addPowList (d i) (β i))
    (fair : ∀ b, Valid b → CLT b a → ∀ start, ∃ i, start≤i ∧ β i=b)
    (tail : List CNF) :
    ∀ pre, Sorted CLT (pre++tail) →
      (∀ x, x∈tail → Valid x ∧ CLT x a) →
      (∃ i, BelowEq CListLT pre (d i)) →
      ∃ i, BelowEq CListLT (pre++tail) (d i) := by
  induction tail with
  | nil =>
    intro pre hs hv h
    simpa using h
  | cons b bs ih =>
    intro pre hs hv h
    obtain ⟨start,hstart⟩ := h
    obtain ⟨i,hi,he⟩ := fair b (hv b (by simp)).1 (hv b (by simp)).2 start
    have before := le_list_trans hstart (list_chain_mono d β step start i hi)
    have hsorted : (pre++(b::bs)).Pairwise (fun a b => BelowEq CLT b a) := hs
    have habove : ∀ x, x∈pre → BelowEq CLT b x := fun x hx =>
      (List.pairwise_append.mp hsorted).2.2 x hx b (by simp)
    have next := addPow_le_mono before b
    unfold addPowList at next
    rw [cut_all_above b pre habove] at next
    have hnext : BelowEq CListLT (pre++[b]) (d (i+1)) := by
      rw [step i,he]
      exact next
    have hs' : Sorted CLT ((pre++[b])++bs) := by
      simpa [List.append_assoc] using hs
    obtain ⟨j,hj⟩ := ih (pre++[b]) hs' (fun x hx => hv x (by simp [hx]))
      ⟨i+1,hnext⟩
    exact ⟨j,by simpa [List.append_assoc] using hj⟩

theorem ordLT_iff_list (a b : Ord) : ordLT a b ↔ CListLT (unpack a.val) (unpack b.val) := by
  cases a with
  | mk t h =>
    cases t with
    | mk xs =>
      cases b with
      | mk t h =>
        cases t with
        | mk ys =>
          constructor
          · intro h
            cases h with | intro h => exact h
          · exact fun h => .intro h

theorem ordLE_of_list {a b : Ord}
    (h : BelowEq CListLT (unpack a.val) (unpack b.val)) : ordScale.le a b := by
  rcases h with h|h
  · exact Or.inl ((ordLT_iff_list a b).mpr h)
  · cases a with
    | mk a ha =>
      cases a with
      | mk xs =>
        cases b with
        | mk b hb =>
          cases b with
          | mk ys =>
            exact Or.inr (Subtype.ext (congrArg CNF.mk h))

theorem ordAdvance_limit (γ a : Ord) (β d : Nat → Ord)
    (_nz : a ≠ ordZero)
    (lower : ∀ i, ordLT (β i) a)
    (fair : ∀ b, ordLT b a → ∀ start, ∃ i, start≤i ∧ β i=b)
    (d0 : d 0=γ) (step : ∀ i, d (i+1)=ordAdvance (d i) (β i)) :
    (∀ i, ordLT (d i) (ordAdvance γ a)) ∧
      (∀ k, ordLT k (ordAdvance γ a) → ∃ i, ordScale.le k (d i)) := by
  let p := cut a.val (unpack γ.val)
  let raw : Nat → List CNF := fun i => unpack (d i).val
  let braw : Nat → CNF := fun i => (β i).val
  have raw0 : raw 0 = unpack γ.val := congrArg (fun v : Ord => unpack v.val) d0
  have rawstep (i : Nat) : raw (i+1)=addPowList (raw i) (braw i) :=
    congrArg (fun v : Ord => unpack v.val) (step i)
  have pAbove : ∀ x, x∈p → BelowEq CLT a.val x := cut_above _ _
  have rawrepr (i : Nat) : ∃ u, raw i=p++u ∧ ∀ x, x∈u → CLT x a.val := by
    induction i with
    | zero =>
      exact ⟨lowTail a.val (unpack γ.val),raw0.trans (cut_split _ _).symm,
        lowTail_below a.val (unpack γ.val) (valid_sorted γ.property)⟩
    | succ i ih =>
      obtain ⟨u,heu,hbelow⟩ := ih
      have hp : ∀ x, x∈p → BelowEq CLT (braw i) x := fun x hx =>
        Or.inl (lt_of_lt_le (lower i) (pAbove x hx))
      refine ⟨addPowList u (braw i),?_,addPow_below (lower i) u hbelow⟩
      rw [rawstep,heu,addPow_append p u (braw i) hp]
  constructor
  · intro i
    obtain ⟨u,eq,hu⟩ := rawrepr i
    apply (ordLT_iff_list _ _).mpr
    change CListLT (raw i) (p++[a.val])
    rw [eq]
    exact CListLT.append_left p (tail_lt_single u a.val hu)
  · intro k hk
    have hk' := (ordLT_iff_list _ _).mp hk
    change CListLT (unpack k.val) (p++[a.val]) at hk'
    have init : BelowEq CListLT p (raw 0) := by
      rw [raw0,← cut_split a.val (unpack γ.val)]
      exact list_le_prefix p (lowTail a.val (unpack γ.val))
    rcases list_below_prefix p (unpack k.val) a.val hk' (valid_sorted k.property) with h|⟨u,e,hu⟩
    · exact ⟨0,ordLE_of_list (le_list_trans h init)⟩
    · have ufair : ∀ b, Valid b → CLT b a.val → ∀ start, ∃ i, start≤i ∧ braw i=b := by
        intro b hb h start
        obtain ⟨i,hi,ei⟩ := fair ⟨b,hb⟩ h start
        exact ⟨i,hi,congrArg Subtype.val ei⟩
      have hs : Sorted CLT (p++u) := e ▸ valid_sorted k.property
      have hv : ∀ x, x∈u → Valid x ∧ CLT x a.val := by
        intro x hx
        exact ⟨valid_children k.property x (by rw [e]; exact List.mem_append.mpr (Or.inr hx)),hu x hx⟩
      obtain ⟨i,hi⟩ := cover_tail a.val raw braw rawstep ufair u p hs hv ⟨0,init⟩
      exact ⟨i,ordLE_of_list (e.symm ▸ hi)⟩

noncomputable def cnfExpLaws : ExpOrdinalLaws ordScale :=
  { advance := ordAdvance
    advance_gt := ordAdvance_gt
    zero_gap := ordAdvance_zero_gap
    limit := ordAdvance_limit }


mutual
  def compareCNF : CNF → CNF → Ordering
    | .mk xs,.mk ys => compareList xs ys
  termination_by x y => sizeOf x + sizeOf y
  decreasing_by simp_wf; omega
  def compareList : List CNF → List CNF → Ordering
    | [],[] => .eq
    | [],_::_ => .lt
    | _::_,[] => .gt
    | a::as,b::bs =>
      match compareCNF a b with
      | .eq => compareList as bs
      | .lt => .lt
      | .gt => .gt
  termination_by x y => sizeOf x + sizeOf y
  decreasing_by all_goals simp_wf; omega
end

def CompareSound (a b : CNF) (o : Ordering) : Prop := match o with
  | .lt => CLT a b
  | .eq => a=b
  | .gt => CLT b a

def CompareListSound (a b : List CNF) (o : Ordering) : Prop := match o with
  | .lt => CListLT a b
  | .eq => a=b
  | .gt => CListLT b a

theorem compareCNF_sound (a b : CNF) : CompareSound a b (compareCNF a b) := by
  apply CNF.rec (motive_1:=fun a => ∀ b, CompareSound a b (compareCNF a b))
    (motive_2:=fun a => ∀ b, CompareListSound a b (compareList a b)) _ _ _ a b
  · intro xs ih b
    cases b with
    | mk ys =>
      rw [compareCNF]
      have h := ih ys
      cases e : compareList xs ys <;> rw [e] at h <;> simp [CompareListSound] at h <;> simp [CompareSound]
      · exact .intro h
      · exact h
      · exact .intro h
  · intro ys
    cases ys with
    | nil => simp [compareList,CompareListSound]
    | cons b bs => simp [compareList,CompareListSound]; exact .nil
  · intro a as ha has ys
    cases ys with
    | nil => simp [compareList,CompareListSound]; exact .nil
    | cons b bs =>
      rw [compareList]
      have h := ha b
      cases e : compareCNF a b <;> rw [e] at h <;> simp [CompareSound] at h
      · simp [CompareListSound]
        exact .rel h
      · simp only
        subst b
        have htail := has bs
        cases e' : compareList as bs <;> rw [e'] at htail <;> simp [CompareListSound] at htail ⊢
        · exact .cons htail
        · exact htail
        · exact .cons htail
      · simp [CompareListSound]
        exact .rel h

theorem compareCNF_lt_iff (a b : CNF) : compareCNF a b = .lt ↔ CLT a b := by
  constructor
  · intro h
    have e := compareCNF_sound a b
    rw [h] at e
    exact e
  · intro h
    have e := compareCNF_sound a b
    cases eq : compareCNF a b with
    | lt => rfl
    | eq =>
      rw [eq] at e
      change a=b at e
      subst b
      exact False.elim (CLT.irrefl _ h)
    | gt =>
      rw [eq] at e
      exact False.elim (CLT.irrefl _ (h.trans e))

def cutExec (a : CNF) : List CNF → List CNF
  | [] => []
  | x::xs => if compareCNF x a = .lt then [] else x::cutExec a xs

theorem cutExec_eq (a : CNF) (xs : List CNF) : cutExec a xs = cut a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    classical
    simp [cutExec,cut,compareCNF_lt_iff,ih]

def addPowExec (xs : List CNF) (a : CNF) : List CNF := cutExec a xs ++ [a]

theorem addPowExec_eq (xs : List CNF) (a : CNF) : addPowExec xs a = addPowList xs a := by
  simp [addPowExec,addPowList,cutExec_eq]

def ordAdvanceExec (γ a : Ord) : Ord :=
  ⟨.mk (addPowExec (unpack γ.val) a.val),by
    rw [addPowExec_eq]
    exact (ordAdvance γ a).property⟩

theorem ordAdvanceExec_eq (γ a : Ord) : ordAdvanceExec γ a = ordAdvance γ a :=
  Subtype.ext (congrArg CNF.mk (addPowExec_eq _ _))


def cnfExpLawsExec : ExpOrdinalLaws ordScale :=
  { advance := ordAdvanceExec
    advance_gt := by intro γ a; rw [ordAdvanceExec_eq]; exact ordAdvance_gt γ a
    zero_gap := by intro γ k h; rw [ordAdvanceExec_eq] at h; exact ordAdvance_zero_gap γ k h
    limit := by
      intro γ a β d nz lower fair d0 step
      simp only [ordAdvanceExec_eq] at step ⊢
      exact ordAdvance_limit γ a β d nz lower fair d0 step }

theorem cnf_exp_exists (A : RankedSource ordScale) :
    ∀ (q : Actor) (γ : Ord) (B : RankedBoard ordScale γ),
      Nonempty (ExpResult A q B (ordAdvanceExec γ (A.rank q))) :=
  Exp.exists cnfExpLawsExec A

end Polynomial
end NativeLazyReceipt.Semantic

#print axioms NativeLazyReceipt.Semantic.Polynomial.ord_wf
#print axioms NativeLazyReceipt.Semantic.Polynomial.ordAdvance_limit
#print axioms NativeLazyReceipt.Semantic.Polynomial.compareCNF_lt_iff
#print axioms NativeLazyReceipt.Semantic.Polynomial.ordAdvanceExec_eq
#print axioms NativeLazyReceipt.Semantic.Polynomial.cnfExpLawsExec
#print axioms NativeLazyReceipt.Semantic.Polynomial.cnf_exp_exists

