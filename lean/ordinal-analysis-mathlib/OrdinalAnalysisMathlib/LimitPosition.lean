import OrdinalAnalysis.ExactCover
import ArithmeticCoding.Pairing

/-! Explicit primitive-recursive-form order example from Article 1
Proposition 9.7. Relative to a bounded-halting predicate, the pivot
classification decides halting. The type is the lexicographic triple
order, established by actual embeddings in both directions. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.LimitPosition
open Aperture.Batch

abbrev Halt := Nat → Nat → Bool
abbrev Key := Nat × Nat × Nat

def tag (H : Halt) (e n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 1 else
  if n % 2 = 1 then if H e (n/2) then 2 else 0 else 3

def rowcol (H : Halt) (e n : Nat) : Nat × Nat :=
  if tag H e n = 3 then
    let (r,c) := decode ((n-2)/2)
    (r+3,c)
  else (tag H e n,n)

def key (H : Halt) (raw : Nat) : Key :=
  let (e,n) := decode raw
  (e,rowcol H e n)

def lex (x y : Key) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)

def before (H : Halt) (x y : Nat) : Prop := lex (key H x) (key H y)

theorem tagBound (H : Halt) (e n : Nat) : tag H e n ≤ 3 := by
  unfold tag
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem tagEven (H : Halt) (e n : Nat) : tag H e n = 3 ↔ n ≥ 2 ∧ n % 2 = 0 := by
  unfold tag
  split
  · omega
  · split
    · omega
    · split
      · split <;> omega
      · omega

theorem lowIff (H : Halt) (e n : Nat) : tag H e n = 0 ↔
    n = 0 ∨ (n ≥ 2 ∧ n % 2 = 1 ∧ H e (n/2) = false) := by
  unfold tag
  split
  · omega
  · split
    · omega
    · split
      · split <;> simp_all
        all_goals omega
      · omega

theorem rowLt (H : Halt) (e n : Nat) (h : tag H e n ≠ 3) :
    (rowcol H e n).1 < 3 := by
  simp [rowcol,h]
  have := tagBound H e n
  omega

theorem rowGe (H : Halt) (e n : Nat) (h : tag H e n = 3) :
    3 ≤ (rowcol H e n).1 := by
  unfold rowcol
  rw [ite_eq_left h]
  split <;> omega

theorem rowcolInj (H : Halt) (e n m : Nat)
    (eq : rowcol H e n = rowcol H e m) : n = m := by
  by_cases hn : tag H e n = 3 <;> by_cases hm : tag H e m = 3
  · have ne := (tagEven H e n).mp hn
    have me := (tagEven H e m).mp hm
    have eq' : decode ((n-2)/2) = decode ((m-2)/2) := by
      unfold rowcol at eq
      rw [ite_eq_left hn,ite_eq_left hm] at eq
      cases h1 : decode ((n-2)/2) <;> cases h2 : decode ((m-2)/2)
      simp_all
    have e0 := congrArg (fun x => encode x.1 x.2) eq'
    rw [encoded,encoded] at e0
    omega
  · have a := rowGe H e n hn
    have b := rowLt H e m hm
    rw [eq] at a; omega
  · have a := rowLt H e n hn
    have b := rowGe H e m hm
    rw [eq] at a; omega
  · simp [rowcol,hn,hm] at eq
    exact eq.2

theorem keyInj (H : Halt) {a b : Nat} (eq : key H a = key H b) : a = b := by
  unfold key at eq
  cases e1 : decode a with
  | mk i n =>
    cases e2 : decode b with
    | mk j m =>
      rw [e1,e2] at eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,h⟩ := eq
      have en : n = m := rowcolInj H i n m h
      subst m
      have ea := encoded a
      have eb := encoded b
      rw [e1] at ea
      rw [e2] at eb
      exact ea.symm.trans eb

theorem lexTrans : ∀ {a b c : Key}, lex a b → lex b c → lex a c := by
  intro a b c h k
  simp only [lex] at *
  rcases h with h | ⟨h,h2⟩
  · rcases k with k | ⟨k,_⟩ <;> exact Or.inl (by omega)
  · rcases k with k | ⟨k,k2⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega,?_⟩
      rcases h2 with h2 | ⟨h2,h3⟩
      · rcases k2 with k2 | ⟨k2,_⟩ <;> exact Or.inl (by omega)
      · rcases k2 with k2 | ⟨k2,k3⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega,by omega⟩

theorem lexLinear (a b : Key) : a = b ∨ lex a b ∨ lex b a := by

  rcases a with ⟨i,j,k⟩
  rcases b with ⟨x,y,z⟩
  by_cases hi : i=x
  · subst x
    by_cases hj : j=y
    · subst y
      by_cases hk : k=z
      · subst z; exact Or.inl rfl
      · simp [lex]; omega
    · simp [lex]; omega
  · simp [lex]; omega

theorem beforeLinear (H : Halt) (a b : Nat) :
    a = b ∨ before H a b ∨ before H b a := by
  rcases lexLinear (key H a) (key H b) with h | h | h
  · exact Or.inl (keyInj H h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem beforeTrans (H : Halt) {a b c : Nat} :
    before H a b → before H b c → before H a c := lexTrans

theorem beforeIrr (H : Halt) (a : Nat) : ¬ before H a a := by
  simp [before, lex]

theorem lexAcc (i j k : Nat) : Acc lex (i,j,k) := by
  induction i using Nat.strongRecOn generalizing j k with
  | _ i ih =>
    induction j using Nat.strongRecOn generalizing k with
    | _ j jh =>
      induction k using Nat.strongRecOn with
      | _ k kh =>
        constructor
        rintro ⟨x,y,z⟩ h
        rcases h with lt | ⟨eq,lt⟩
        · exact ih x lt y z
        · change x=i at eq; subst x
          rcases lt with sm | ⟨eq,sm⟩
          · exact jh y sm z
          · change y=j at eq; subst y
            exact kh z sm

theorem lexWF : WellFounded lex := ⟨fun ⟨i,j,k⟩ => lexAcc i j k⟩

theorem beforeWF (H : Halt) : WellFounded (before H) := by
  have aux (u : Key) : ∀ a, key H a = u → Acc (before H) a := by
    induction u using lexWF.induction with
    | h x ih =>
      intro a eq
      constructor
      intro b h
      apply ih (key H b) ?_ b rfl
      exact eq ▸ h
  exact ⟨fun a => aux _ _ rfl⟩

theorem evenKey (H : Halt) (e r c : Nat) :
    key H (encode e (2*encode r c+2)) = (e,r+3,c) := by
  unfold key
  rw [decoded]
  change (e,rowcol H e (2*encode r c+2)) = (e,r+3,c)
  unfold rowcol
  have eq : tag H e (2*encode r c+2) = 3 :=
    (tagEven H e _).mpr ⟨by omega,by omega⟩
  rw [ite_eq_left eq,show (2*encode r c+2-2)/2 = encode r c by omega,decoded]

def tailEmbed (k : Key) : Nat := encode k.1 (2*encode k.2.1 k.2.2+2)

theorem tailPreserves (H : Halt) {a b : Key} (h : lex a b) :
    before H (tailEmbed a) (tailEmbed b) := by
  unfold before tailEmbed
  rw [evenKey,evenKey]
  simp only [lex] at h ⊢
  rcases h with h|⟨e,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨e,?_⟩
    rcases h with h|⟨e,h⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,h⟩

def topRel {A : Type} (r : A → A → Prop) : Option A → Option A → Prop
  | some a,some b => r a b
  | some _,none => True
  | _,_ => False

theorem topWF {A : Type} {r : A → A → Prop} (w : WellFounded r) :
    WellFounded (topRel r) := by
  have aux (a : A) : Acc (topRel r) (some a) := by
    induction a using w.induction with
    | h a ih =>
      constructor
      intro b hb
      cases b with
      | none => contradiction
      | some b => exact ih b hb
  exact ⟨fun x => by
    cases x with
    | some x => exact aux x
    | none =>
      constructor
      intro y h
      cases y with
      | none => contradiction
      | some y => exact aux y⟩

/-- Exact rank of the entire numerical order equals the rank of
lexicographic Nat triples, i.e. ω³. Both directions use actual
computable maps: the numerical key and the positive-even tail. -/
theorem typeOmegaCubed (H : Halt) :
    Cover.LeRank (topRel (before H)) (topRel lex) (topWF (beforeWF H)) none none ∧
    Cover.LeRank (topRel lex) (topRel (before H)) (topWF lexWF) none none := by
  constructor
  · exact Cover.labelUpper (r:=topRel (before H)) (s:=topRel lex) (wr:=topWF (beforeWF H)) (fun n => n.map (key H))
      (fun {x y} h => by cases x <;> cases y <;> exact h) none
  · exact Cover.labelUpper (r:=topRel lex) (s:=topRel (before H)) (wr:=topWF lexWF) (fun k => k.map tailEmbed)
      (fun {x y} h => by
        cases x with
        | none => contradiction
        | some x =>
          cases y with
          | none => trivial
          | some y => exact tailPreserves H h) none

def pivot (e : Nat) := encode e 1
def zeroPoint (e : Nat) := encode e 0

def successorPosition (H : Halt) (p : Nat) : Prop :=
  ∃ a, before H a p ∧ ∀ b, before H b p → b = a ∨ before H b a

def limitPosition (H : Halt) (p : Nat) : Prop :=
  (∃ a, before H a p) ∧ ¬ successorPosition H p

theorem zeroKey (H : Halt) (e : Nat) : key H (zeroPoint e) = (e,0,0) := by
  unfold key zeroPoint
  rw [decoded]; simp [rowcol,tag]

theorem pivotKey (H : Halt) (e : Nat) : key H (pivot e) = (e,1,1) := by
  unfold key pivot
  rw [decoded]; simp [rowcol,tag]

theorem lowKey (H : Halt) (e n : Nat) (low : tag H e n = 0) :
    key H (encode e n) = (e,0,n) := by
  unfold key
  rw [decoded]
  simp [rowcol,low]

theorem predecessorClass (H : Halt) (e i n : Nat) :
    before H (encode i n) (pivot e) ↔ i < e ∨ i = e ∧ tag H i n = 0 := by
  unfold before
  rw [pivotKey]
  unfold key
  rw [decoded]
  by_cases hi : i < e
  · simp [lex,hi]
  by_cases eq : i = e
  · subst i
    simp [lex]
    by_cases h3 : tag H e n = 3
    · have big := rowGe H e n h3
      omega
    · by_cases h0 : tag H e n = 0
      · simp [rowcol,h0]
      · simp [rowcol,h3,h0]
        have hb := tagBound H e n
        by_cases h1 : tag H e n = 1
        · have en : n = 1 := by
            unfold tag at h1
            split at h1 <;> try omega
            split at h1 <;> try omega
            split at h1 <;> try omega
            split at h1 <;> omega
          simp [en]
        · omega
  · simp [lex,hi,eq]

theorem lowMaximum (H : Halt) (e : Nat) (bound : Nat) :
    ∃ m ≤ bound, tag H e m = 0 ∧ ∀ n ≤ bound, tag H e n = 0 → n ≤ m := by
  induction bound with
  | zero => exact ⟨0,Nat.le_refl _,by simp [tag],fun n h _ => h⟩
  | succ b ih =>
    by_cases h : tag H e (b+1) = 0
    · exact ⟨b+1,Nat.le_refl _,h,fun n le _ => le⟩
    · obtain ⟨m,hm,low,max⟩ := ih
      refine ⟨m,by omega,low,?_⟩
      intro n le hn
      have : n ≤ b := by
        by_cases good : n ≤ b
        · exact good
        · have eq : n = b+1 := by omega
          exact False.elim (h (eq ▸ hn))
      exact max n this hn

theorem haltSuccessor (H : Halt)
    (monotone : ∀ e i j, i ≤ j → H e i = true → H e j = true)
    (e : Nat) (h : ∃ n, H e n = true) :
    successorPosition H (pivot e) := by
  obtain ⟨time,yes⟩ := h
  have bound (n : Nat) (low : tag H e n = 0) : n ≤ 2*time+1 := by
    rcases (lowIff H e n).mp low with eq|⟨_,_,no⟩
    · omega
    · have small : n/2 < time := by
        by_cases good : n/2 < time
        · exact good
        · rw [monotone e time (n/2) (by omega) yes] at no
          contradiction
      omega
  obtain ⟨m,hm,low,max⟩ := lowMaximum H e (2*time+1)
  refine ⟨encode e m,(predecessorClass H e e m).mpr (Or.inr ⟨rfl,low⟩),?_⟩
  intro raw pred
  generalize pairEq : decode raw = p
  obtain ⟨i,n⟩ := p
  have rawEq : encode i n = raw := by simpa [pairEq] using encoded raw
  rw [← rawEq] at pred
  rcases (predecessorClass H e i n).mp pred with earlier | ⟨eq,lo⟩
  · apply Or.inr
    rw [← rawEq]
    unfold before key
    rw [decoded,decoded]
    change i < e ∨ _
    exact Or.inl earlier
  · subst i
    have le := max n (bound n lo) lo
    by_cases eq : n=m
    · exact Or.inl (by rw [← rawEq,eq])
    · apply Or.inr
      rw [← rawEq]
      unfold before
      rw [lowKey H e n lo,lowKey H e m low]
      simp [lex]
      omega

theorem neverLimit (H : Halt) (e : Nat) (no : ∀ n, H e n = false) :
    limitPosition H (pivot e) := by
  refine ⟨⟨zeroPoint e,?_⟩,?_⟩
  · unfold before
    rw [zeroKey,pivotKey]
    simp [lex]
  · rintro ⟨a,ha,max⟩
    generalize pairEq : decode a = p
    obtain ⟨i,n⟩ := p
    have eq : encode i n = a := by simpa [pairEq] using encoded a
    rw [← eq] at ha
    rcases (predecessorClass H e i n).mp ha with earlier|⟨ei,low⟩
    · have z : before H (zeroPoint e) (pivot e) := by
        unfold before; rw [zeroKey,pivotKey]; simp [lex]
      have h := max _ z
      rw [← eq] at h
      rcases h with same | rev
      · unfold zeroPoint at same
        have q := congrArg decode same
        rw [decoded,decoded] at q
        have eqi := congrArg Prod.fst q
        omega
      · unfold before key zeroPoint at rev
        rw [decoded,decoded] at rev
        simp [lex] at rev
        omega
    · subst i
      let larger := 2*(n+1)+1
      have hlow : tag H e larger = 0 := (lowIff H e _).mpr (Or.inr ⟨by omega,by omega,no _⟩)
      have bh := (predecessorClass H e e larger).mpr (Or.inr ⟨rfl,hlow⟩)
      have r := max _ bh
      rw [← eq] at r
      rcases r with same|rev
      · have q := congrArg decode same
        rw [decoded,decoded] at q
        have j := congrArg Prod.snd q
        omega
      · unfold before at rev
        rw [lowKey H e larger hlow,lowKey H e n low] at rev
        simp [lex] at rev
        omega

theorem dispatcherDecides (H : Halt)
    (monotone : ∀ e i j, i ≤ j → H e i = true → H e j = true)
    (dispatch : Nat → Bool)
    (succ : ∀ p, successorPosition H p → dispatch p = true)
    (lim : ∀ p, limitPosition H p → dispatch p = false) (e : Nat) :
    dispatch (pivot e) = true ↔ ∃ n, H e n = true := by
  constructor
  · intro h
    by_cases yes : ∃ i, H e i = true
    · exact yes
    · have n : ∀ i, H e i = false := by
        intro i; cases eq : H e i <;> simp_all
      rw [lim _ (neverLimit H e n)] at h
      contradiction
  · intro h
    exact succ _ (haltSuccessor H monotone e h)

#print axioms typeOmegaCubed
#print axioms haltSuccessor
#print axioms neverLimit
#print axioms dispatcherDecides
end OrdinalProperties.LimitPosition
