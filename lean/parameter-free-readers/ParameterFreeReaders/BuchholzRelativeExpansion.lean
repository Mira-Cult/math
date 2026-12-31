import ParameterFreeReaders.BuchholzRelative
set_option autoImplicit false
universe u
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
variable {X : Type u}

/-- All exposed positive tags are genuinely positive and at most n.
Low atom payloads are not examined. -/
def Bounds (n : Nat) : Word X→Prop
  | .zero => True
  | .atom _ t => Bounds n t
  | .pos i a t => (0<i ∧ i≤n) ∧ Bounds n a ∧ Bounds n t

theorem bounds_of_legal {r : X→X→Prop} {n : Nat} (w : Word X) :
    Legal n r w→Bounds n w := by
  induction w with
  | zero => exact id
  | atom x t it => exact fun h=>it h.1
  | pos i a t ia it => exact fun h=>⟨h.1,ia h.2.1,it h.2.2.1⟩

def expand (f : X→Term) : Word X→Term
  | .zero => .zero
  | .atom x t => .cons 0 (f x) (expand f t)
  | .pos i a t => .cons i (expand f a) (expand f t)

def erase : Term→Word Term
  | .zero => .zero
  | .cons i a t => if i=0 then .atom a (erase t) else .pos i (erase a) (erase t)

theorem expand_erase (t : Term) : expand id (erase t)=t := by
  induction t with
  | zero => rfl
  | cons i a t ia it =>
    by_cases h : i=0 <;> simp [erase,h,expand,ia,it]

theorem erase_expand (f : X→Term) (n : Nat) (w : Word X) (h : Bounds n w) :
    erase (expand f w)=map f w := by
  induction w with
  | zero => rfl
  | atom x t it => simp [expand,erase,map,it h]
  | pos i a t ia it =>
    simp [expand,erase,map,Nat.ne_of_gt h.1.1,ia h.2.1,it h.2.2]

theorem expand_head (f : X→Term) (w : Word X) :
    expand f (head w)=match expand f w with | .zero => .zero | .cons i a _=>D i a := by
  cases w <;> rfl

theorem expand_before {r : X→X→Prop} {f : X→Term}
    (hf : ∀ x y, r x y→LT (f x) (f y)) {n : Nat} {w u : Word X}
    (e : Before r w u) (hw : Bounds n w) (hu : Bounds n u) :
    LT (expand f w) (expand f u) := by
  induction e with
  | zeroAtom => exact .zero
  | zeroPos => exact .zero
  | atom h => exact .arg (hf _ _ h)
  | atomTail _ ih => exact .tail (ih hw hu)
  | atomPos => exact .index hu.1.1
  | index h => exact .index h
  | arg _ ih => exact .arg (ih hw.2.1 hu.2.1)
  | tail _ ih => exact .tail (ih hw.2.2 hu.2.2)

theorem erase_before {t u : Term} (h : LT t u) : Before LT (erase t) (erase u) := by
  induction h with
  | @zero i a t => by_cases hz : i=0 <;> simp [erase,hz] <;> constructor
  | @index i j a b t u h =>
    by_cases hz : i=0
    · have hj : j≠0 := by omega
      simp [erase,hz,hj]; exact .atomPos
    · have hj : j≠0 := by omega
      simp [erase,hz,hj]; exact .index h
  | @arg i a b t u h ih =>
    by_cases hz : i=0
    · simp [erase,hz]; exact .atom h
    · simp [erase,hz]; exact .arg ih
  | @tail i a t u h ih =>
    by_cases hz : i=0
    · simp [erase,hz]; exact .atomTail ih
    · simp [erase,hz]; exact .tail ih

theorem expand_before_reflect {r : X→X→Prop} {f : X→Term}
    (hinj : Function.Injective f) (hf : ∀ x y, LT (f x) (f y)→r x y)
    {n : Nat} {w u : Word X} (hw : Bounds n w) (hu : Bounds n u)
    (e : LT (expand f w) (expand f u)) : Before r w u := by
  have h := erase_before e
  rw [erase_expand f n w hw,erase_expand f n u hu] at h
  exact map_before_reflect f hinj hf _ _ h

theorem gen_expand {j : Nat} (hj : 0<j) (f : X→Term) (w : Word X) :
    G j (expand f w)=(gen j w).map (expand f) := by
  induction w with
  | zero => rfl
  | atom x t it => simp [expand,G,hj,gen,it]
  | pos i a t ia it =>
    simp only [expand,G,gen,List.map_append]
    rw [it]
    split <;> simp_all

theorem gen_erase {j : Nat} (hj : 0<j) (t : Term) :
    gen j (erase t)=(G j t).map erase := by
  induction t with
  | zero => rfl
  | cons i a t ia it =>
    by_cases h : i=0
    · subst i; simp [erase,gen,G,hj,it]
    · simp only [erase,h,ite_false,gen,G,List.map_append]
      rw [it]
      split <;> simp_all

theorem expand_legal {r : X→X→Prop} {f : X→Term}
    (hf : ∀ x y, r x y→LT (f x) (f y)) (eligible : ∀ x, Buchholz.Legal (D 0 (f x)))
    {n : Nat} (w : Word X) (h : Legal n r w) : Buchholz.Legal (expand f w) := by
  have tail_ok {a t : Word X} {i : Nat} {b : Term}
      (ha : expand f a=D i b) (ba : Bounds n a) (bt : Bounds n t)
      (ht : tailBelow r a t) : headLE i b (expand f t) := by
    rcases ht with ht|ht|ht
    · rw [ht]; trivial
    · have hh := congrArg (expand f) ht
      rw [expand_head,ha] at hh
      cases e : expand f t with
      | zero => trivial
      | cons j c t =>
        rw [e] at hh
        have he : j=i ∧ c=b := by simpa [D] using hh
        exact Or.inr ⟨he.1,Or.inr he.2⟩
    · have bh : Bounds n (head t) := by
        cases t with
        | zero => trivial
        | atom => trivial
        | pos => exact ⟨bt.1,bt.2.1,trivial⟩
      have hh := expand_before hf ht bh ba
      rw [expand_head,ha] at hh
      cases e : expand f t with
      | zero => trivial
      | cons j c t =>
        rw [e] at hh
        exact (headLE_iff).mpr (Or.inr (D_lt_iff.mp hh))
  induction w with
  | zero => trivial
  | atom x t it =>
    exact ⟨(eligible x).1,it h.1,(eligible x).2.2.1,
      tail_ok (a:=.atom x .zero) (t:=t) (i:=0) (b:=f x) rfl trivial (bounds_of_legal _ h.1) h.2⟩
  | pos i a t ia it =>
    refine ⟨ia h.2.1,it h.2.2.1,?_,?_⟩
    · intro q hq
      rw [gen_expand h.1.1] at hq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      have bounds (j : Nat) (w : Word X) (hw : Bounds n w) :
          ∀ b∈gen j w, Bounds n b := by
        induction w with
        | zero => simp [gen]
        | atom x t it => exact it hw
        | pos i a t ia it =>
          intro b hb
          simp only [gen,List.mem_append] at hb
          rcases hb with hb|hb
          · split at hb
            · simp at hb
            · rcases List.mem_cons.mp hb with rfl|hb
              · exact hw.2.1
              · exact ia hw.2.1 _ hb
          · exact it hw.2.2 _ hb
      exact expand_before hf (h.2.2.2.1 b hb)
        (bounds i a (bounds_of_legal _ h.2.1) _ hb) (bounds_of_legal _ h.2.1)
    · exact tail_ok (a:=.pos i a .zero) (t:=t) (i:=i) (b:=expand f a) rfl ⟨h.1,bounds_of_legal _ h.2.1,trivial⟩
        (bounds_of_legal _ h.2.2.1) h.2.2.2.2

theorem erase_legal (n : Nat) (t : Term) (ht : Buchholz.Legal t) (hb : Bounded n t) :
    Legal n LT (erase t) := by
  have tail_ok {i : Nat} {a t : Term} (h : headLE i a t) :
      tailBelow LT (erase (D i a)) (erase t) := by
    cases t with
    | zero => exact Or.inl rfl
    | cons j b t =>
      have hh : head (erase (.cons j b t))=erase (D j b) := by
        by_cases e : j=0 <;> simp [erase,head,D,e]
      rw [tailBelow,hh]
      rcases headLE_iff.mp h with e|e
      · cases e; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (erase_before (D_lt_iff.mpr e)))
  induction t with
  | zero => trivial
  | cons i a t ia it =>
    have tail := tail_ok ht.2.2.2
    by_cases hi : i=0
    · subst i
      have tail' : tailBelow LT (.atom a .zero) (erase t) := tail
      change Legal n LT (.atom a (erase t))
      exact ⟨it ht.2.1 hb.2.2,tail'⟩
    · have hp : 0<i := by omega
      have tail' : tailBelow LT (.pos i (erase a) .zero) (erase t) := by
        simpa [D,erase,hi] using tail
      rw [erase,ite_eq_right hi]
      refine ⟨⟨hp,hb.1⟩,ia ht.1 hb.2.1,it ht.2.1 hb.2.2,?_,tail'⟩
      intro q hq
      rw [gen_erase hp] at hq
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hq
      exact erase_before (ht.2.2.1 b hb')

theorem erase_support (t : Term) : ∀ a∈Support (erase t), a∈G 0 t := by
  induction t with
  | zero => simp [erase,Support]
  | cons i a t ia it =>
    intro b hb
    by_cases h : i=0
    · subst i
      simp only [erase,ite_true,Support,List.mem_cons] at hb
      rcases hb with rfl|hb
      · simp [G]
      · simp [G,it b hb]
    · simp only [erase,h,ite_false,Support,List.mem_append] at hb
      rcases hb with hb|hb
      · simp [G,ia b hb]
      · simp [G,it b hb]

#print axioms expand_erase
#print axioms expand_before_reflect
#print axioms expand_legal
#print axioms erase_legal
#print axioms erase_support
end ParameterFreeReaders.Buchholz.Relative
