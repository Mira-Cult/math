import Std

namespace BoundedCountdown

/- All comparison axioms apply only to valid codes. Equality of
   represented classes is preorder equivalence, not numeric equality. -/
structure Codes where
  valid : Nat→Bool
  le : Nat→Nat→Bool
  total : ∀ a b, valid a=true → valid b=true → (le a b || le b a)=true
  trans : ∀ a b c, valid a=true → valid b=true → valid c=true →
    le a b=true → le b c=true → le a c=true

variable (C : Codes)

def lt (a b : Nat) : Bool := C.le a b && !C.le b a
def equiv (a b : Nat) : Prop := C.le a b=true ∧ C.le b a=true

theorem le_refl (a : Nat) (ha : C.valid a=true) : C.le a a=true := by
  have h := C.total a a ha ha
  cases he : C.le a a <;> simp_all

theorem lt_iff (a b : Nat) : lt C a b=true ↔ C.le a b=true ∧ C.le b a=false := by
  simp [lt]

theorem lt_irrefl (a : Nat) : lt C a a=false := by
  cases h : C.le a a <;> simp [lt,h]

theorem not_lt_total {a b : Nat} (ha : C.valid a=true) (hb : C.valid b=true)
    (h : lt C a b=false) : C.le b a=true := by
  cases he : C.le b a
  · have ht := C.total a b ha hb
    have h1 : C.le a b=true := by simpa [he] using ht
    simp [lt,h1,he] at h
  · rfl

theorem lt_le_trans {a b c : Nat} (ha : C.valid a=true) (hb : C.valid b=true)
    (hc : C.valid c=true) (h : lt C a b=true) (k : C.le b c=true) :
    lt C a c=true := by
  obtain ⟨h1,h2⟩ := (lt_iff C a b).mp h
  apply (lt_iff C a c).mpr
  refine ⟨C.trans _ _ _ ha hb hc h1 k,?_⟩
  cases he : C.le c a
  · rfl
  · have hx := C.trans b c a hb hc ha k he
    rw [hx] at h2; contradiction

/- Ascending numeric scan. A new code replaces the best only on a
   strict class increase. Thus ties keep the least seen numeric code. -/
def select (ok : Nat→Bool) : Nat→Option Nat
  | 0 => if ok 0 then some 0 else none
  | n+1 =>
    if ok (n+1) then
      match select ok n with
      | none => some (n+1)
      | some b => if lt C b (n+1) then some (n+1) else some b
    else select ok n

def Spec (ok : Nat→Bool) (n b : Nat) : Prop :=
  b≤n ∧ ok b=true ∧
    (∀ k, k≤n → ok k=true → C.le k b=true) ∧
    (∀ k, k≤n → ok k=true → equiv C k b → b≤k)

theorem select_none (ok : Nat→Bool) (n : Nat) :
    select C ok n=none ↔ ∀ k, k≤n → ok k=false := by
  induction n with
  | zero =>
    by_cases h : ok 0=true
    · simp [select,h]
    · have h0 : ok 0=false := by cases he : ok 0 <;> simp_all
      constructor
      · intro _ k hk
        have he : k=0 := by omega
        subst k; exact h0
      · intro _; simp [select,h0]
  | succ n ih =>
    rw [select]
    cases h : ok (n+1) with
    | false =>
      change select C ok n=none ↔ ∀ k, k≤n+1 → ok k=false
      rw [ih]
      constructor
      · intro he k hk
        by_cases h1 : k=n+1
        · subst k; exact h
        · exact he k (by omega)
      · intro he k hk
        exact he k (by omega)
    | true =>
      constructor
      · intro he
        cases hs : select C ok n with
        | none => simp [hs] at he
        | some b =>
          cases hl : lt C b (n+1) <;> simp [hs,hl] at he
      · intro he
        have hh := he (n+1) (by omega)
        rw [h] at hh; contradiction

theorem select_some (ok : Nat→Bool) (hok : ∀ k, ok k=true→C.valid k=true)
    (n b : Nat) (h : select C ok n=some b) : Spec C ok n b := by
  induction n generalizing b with
  | zero =>
    by_cases he : ok 0=true
    · simp [select,he] at h
      subst b
      refine ⟨Nat.le_refl _,he,?_,?_⟩
      · intro k hk _
        have hz : k=0 := by omega
        subst k; exact le_refl C 0 (hok 0 he)
      · omega
    · simp [select,he] at h
  | succ n ih =>
    by_cases hnew : ok (n+1)=true
    · rw [select,if_pos hnew] at h
      cases hh : select C ok n with
      | none =>
        simp [hh] at h
        subst b
        have hall := (select_none C ok n).mp hh
        refine ⟨Nat.le_refl _,hnew,?_,?_⟩
        · intro k hk hv
          by_cases he : k=n+1
          · subst k; exact le_refl C _ (hok _ hnew)
          · have hx := hall k (by omega)
            rw [hv] at hx; contradiction
        · intro k hk hv _
          by_cases he : k=n+1
          · omega
          · have hx := hall k (by omega)
            rw [hv] at hx; contradiction
      | some old =>
        obtain ⟨hold,hv,hmax,htie⟩ := ih old hh
        have ha := hok old hv
        have hb := hok (n+1) hnew
        by_cases hlt : lt C old (n+1)=true
        · simp [hh,hlt] at h
          subst b
          obtain ⟨hle,hno⟩ := (lt_iff C old (n+1)).mp hlt
          refine ⟨Nat.le_refl _,hnew,?_,?_⟩
          · intro k hk hv'
            by_cases he : k=n+1
            · subst k; exact le_refl C _ hb
            · exact C.trans _ _ _ (hok k hv') ha hb (hmax k (by omega) hv') hle
          · intro k hk hv' he
            by_cases hk' : k=n+1
            · omega
            · have hx := C.trans (n+1) k old hb (hok k hv') ha he.2 (hmax k (by omega) hv')
              rw [hx] at hno; contradiction
        · have hfalse : lt C old (n+1)=false := by
            cases he : lt C old (n+1) <;> simp_all
          simp [hh,hfalse] at h
          subst b
          refine ⟨by omega,hv,?_,?_⟩
          · intro k hk hv'
            by_cases he : k=n+1
            · subst k; exact not_lt_total C ha hb hfalse
            · exact hmax k (by omega) hv'
          · intro k hk hv' he
            by_cases he' : k=n+1
            · omega
            · exact htie k (by omega) hv' he
    · rw [select,if_neg hnew] at h
      obtain ⟨hb,hv,hmax,htie⟩ := ih b h
      refine ⟨by omega,hv,?_,?_⟩
      · intro k hk hv'
        have hkn : k≤n := by
          by_cases he : k=n+1
          · subst k; contradiction
          · omega
        exact hmax k hkn hv'
      · intro k hk hv' he
        have hkn : k≤n := by
          by_cases he : k=n+1
          · subst k; contradiction
          · omega
        exact htie k hkn hv' he

def initial (n : Nat) : Option Nat := select C C.valid n

def eligible (current k : Nat) : Bool := C.valid k && lt C k current

def next (h current : Nat) : Option Nat := select C (eligible C current) h

theorem next_some {h current b : Nat} (he : next C h current=some b) :
    b≤h ∧ C.valid b=true ∧ lt C b current=true ∧
      (∀ k, k≤h → C.valid k=true → lt C k current=true → C.le k b=true) ∧
      (∀ k, k≤h → C.valid k=true → lt C k current=true → equiv C k b → b≤k) := by
  have hok : ∀ k, eligible C current k=true→C.valid k=true := by
    intro k h
    simp [eligible] at h
    exact h.1
  obtain ⟨hb,hv,hm,ht⟩ := select_some C (eligible C current) hok h b he
  simp [eligible] at hv
  exact ⟨hb,hv.1,hv.2,fun k hk hv' hl => hm k hk (by simp [eligible,hv',hl]),
    fun k hk hv' hl hq => ht k hk (by simp [eligible,hv',hl]) hq⟩

theorem next_none {h current : Nat} :
    next C h current=none ↔ ∀ k, k≤h → C.valid k=true → lt C k current=false := by
  rw [next,select_none]
  constructor
  · intro h1 k hk hv
    simpa [eligible,hv] using h1 k hk
  · intro h1 k hk
    cases hv : C.valid k
    · simp [eligible,hv]
    · simp [eligible,hv,h1 k hk hv]


/- Fixed parameter n and arbitrary declared code bound h(n,i).
   There is no claim the two-variable bound is PR; later admission
   hypotheses must certify the fixed-parameter output streams. -/
variable (height : Nat→Nat→Nat)

def run (n : Nat) : Nat→Option Nat
  | 0 => initial C n
  | i+1 => (run n i).bind (next C (height n i))

def Halt (n : Nat) : Prop := ∃ i, run C height n i=none

def Stream (n : Nat) : Nat→Nat := fun i => (run C height n i).getD 0

def Desc (f : Nat→Nat) : Prop :=
  (∀ i, C.valid (f i)=true) ∧ ∀ i, lt C (f (i+1)) (f i)=true

theorem run_valid (n i b : Nat) (h : run C height n i=some b) :
    C.valid b=true := by
  cases i with
  | zero =>
    exact (select_some C C.valid (fun _ h => h) n b h).2.1
  | succ i =>
    rw [run] at h
    cases he : run C height n i with
    | none => simp [he] at h
    | some current =>
      have hn : next C (height n i) current=some b := by simpa [he] using h
      exact (next_some C hn).2.1

theorem run_strict (n i x y : Nat)
    (hx : run C height n i=some x) (hy : run C height n (i+1)=some y) :
    lt C y x=true := by
  have h : next C (height n i) x=some y := by simpa [run,hx] using hy
  exact (next_some C h).2.2.1

theorem halt_sticky (n i j : Nat) (h : run C height n i=none) (hij : i≤j) :
    run C height n j=none := by
  induction hij with
  | refl => exact h
  | @step j hj ih => simp [run,ih]

theorem nonhalt_desc (n : Nat) (h : ¬Halt C height n) : Desc C (Stream C height n) := by
  have hs : ∀ i, ∃ x, run C height n i=some x := by
    intro i
    cases he : run C height n i with
    | none => exact False.elim (h ⟨i,he⟩)
    | some x => exact ⟨x,rfl⟩
  constructor
  · intro i
    obtain ⟨x,hx⟩ := hs i
    simpa [Stream,hx] using run_valid C height n i x hx
  · intro i
    obtain ⟨x,hx⟩ := hs i
    obtain ⟨y,hy⟩ := hs (i+1)
    simpa [Stream,hx,hy] using run_strict C height n i x y hx hy

/- Domination is class order, not numeric order. Coverage bounds
   only the source *code* so it belongs to the finite candidate set. -/
theorem covered_domination (f : Nat→Nat) (hf : Desc C f) (n : Nat)
    (h0 : f 0≤n) (hcover : ∀ i, f (i+1)≤height n i) :
    ∀ i, ∃ current, run C height n i=some current ∧ C.le (f i) current=true := by
  intro i
  induction i with
  | zero =>
    cases he : initial C n with
    | none =>
      have hh := (select_none C C.valid n).mp he (f 0) h0
      rw [hf.1 0] at hh; contradiction
    | some b =>
      obtain ⟨_,_,hm,_⟩ := select_some C C.valid (fun _ h => h) n b he
      exact ⟨b,he,hm (f 0) h0 (hf.1 0)⟩
  | succ i ih =>
    obtain ⟨current,hc,hdom⟩ := ih
    have hvalid := run_valid C height n i current hc
    have hlt : lt C (f (i+1)) current=true :=
      lt_le_trans C (hf.1 (i+1)) (hf.1 i) hvalid (hf.2 i) hdom
    cases hn : next C (height n i) current with
    | none =>
      have hh := (next_none C).mp hn (f (i+1)) (hcover i) (hf.1 (i+1))
      rw [hlt] at hh; contradiction
    | some b =>
      obtain ⟨_,_,_,hm,_⟩ := next_some C hn
      exact ⟨b,by simp [run,hc,hn],hm (f (i+1)) (hcover i) (hf.1 (i+1)) hlt⟩

theorem covered_nonhalt (f : Nat→Nat) (hf : Desc C f) (n : Nat)
    (h0 : f 0≤n) (hcover : ∀ i, f (i+1)≤height n i) : ¬Halt C height n := by
  rintro ⟨i,hi⟩
  obtain ⟨b,hb,_⟩ := covered_domination C height f hf n h0 hcover i
  rw [hi] at hb; contradiction

/- The initial numeric bound can be weakened to a supplied comparison
   witness. This also allows alias-independent initial representatives:
   any valid seen code above the source class suffices. -/
theorem covered_domination_from_class (f : Nat→Nat) (hf : Desc C f) (n : Nat)
    (h0 : ∃ a, a≤n ∧ C.valid a=true ∧ C.le (f 0) a=true)
    (hcover : ∀ i, f (i+1)≤height n i) :
    ∀ i, ∃ current, run C height n i=some current ∧ C.le (f i) current=true := by
  intro i
  induction i with
  | zero =>
    obtain ⟨a,ha,hv,hc⟩ := h0
    cases he : initial C n with
    | none =>
      have hh := (select_none C C.valid n).mp he a ha
      rw [hv] at hh; contradiction
    | some b =>
      obtain ⟨_,hb,hm,_⟩ := select_some C C.valid (fun _ h => h) n b he
      exact ⟨b,he,C.trans _ _ _ (hf.1 0) hv hb hc (hm a ha hv)⟩
  | succ i ih =>
    obtain ⟨current,hc,hdom⟩ := ih
    have hvalid := run_valid C height n i current hc
    have hlt : lt C (f (i+1)) current=true :=
      lt_le_trans C (hf.1 (i+1)) (hf.1 i) hvalid (hf.2 i) hdom
    cases hn : next C (height n i) current with
    | none =>
      have hh := (next_none C).mp hn (f (i+1)) (hcover i) (hf.1 (i+1))
      rw [hlt] at hh; contradiction
    | some b =>
      obtain ⟨_,_,_,hm,_⟩ := next_some C hn
      exact ⟨b,by simp [run,hc,hn],hm (f (i+1)) (hcover i) (hf.1 (i+1)) hlt⟩

structure Admission (admitted : (Nat→Nat)→Prop) : Prop where
  -- This is the explicit fixed-parameter PR/source-class premise.
  controller : ∀ n, admitted (Stream C height n)
  -- This is the explicit majorant/cofinal initial coverage premise.
  covers : ∀ f, admitted f → Desc C f →
    ∃ n, (∃ a, a≤n ∧ C.valid a=true ∧ C.le (f 0) a=true) ∧
      ∀ i, f (i+1)≤height n i

theorem universal_halt_iff (admitted : (Nat→Nat)→Prop)
    (H : Admission C height admitted) :
    (∀ n, Halt C height n) ↔ (∀ f, admitted f→¬Desc C f) := by
  classical
  constructor
  · intro hh f hf hd
    obtain ⟨n,h0,hcover⟩ := H.covers f hf hd
    obtain ⟨i,hi⟩ := hh n
    obtain ⟨b,hb,_⟩ := covered_domination_from_class C height f hd n h0 hcover i
    rw [hi] at hb; contradiction
  · intro h n
    by_cases hn : Halt C height n
    · exact hn
    · exact False.elim (h _ (H.controller n) (nonhalt_desc C height n hn))


theorem spec_unique (ok : Nat→Bool) (n x y : Nat)
    (hx : Spec C ok n x) (hy : Spec C ok n y) : x=y := by
  have hxy := hy.2.2.1 x hx.1 hx.2.1
  have hyx := hx.2.2.1 y hy.1 hy.2.1
  exact Nat.le_antisymm (hx.2.2.2 y hy.1 hy.2.1 ⟨hyx,hxy⟩)
    (hy.2.2.2 x hx.1 hx.2.1 ⟨hxy,hyx⟩)

/- Exact finite canary: pairs of numeric codes alias floor(n/2);
   code 4 and code 9 deliberately invalid. Code 5 is the only valid
   seen representative of class 2; other ties choose least code. -/
def demo : Codes where
  valid := fun n => (n != 4) && (n != 9)
  le := fun a b => decide (a/2≤b/2)
  total := by intro a b _ _; simp; omega
  trans := by intro a b c _ _ _ h k; simp_all; omega

example : initial demo 5=some 5 := by decide
example : initial demo 7=some 6 := by decide
example : initial demo 9=some 8 := by decide
example : next demo 9 6=some 5 := by decide
example : next demo 9 5=some 2 := by decide
example : next demo 9 1=none := by decide
example : run demo (fun n _ => n) 7 4=none := by decide
example : run demo (fun n _ => n) 7 5=none := by decide

#print axioms select_none
#print axioms select_some
#print axioms spec_unique
#print axioms next_some
#print axioms next_none
#print axioms run_strict
#print axioms nonhalt_desc
#print axioms covered_domination
#print axioms covered_domination_from_class
#print axioms universal_halt_iff
end BoundedCountdown
