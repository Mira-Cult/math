import Lean
namespace C1DirectLimit
universe u
variable {α : Type u}
variable (f : Nat → α → α)
def advance (i : Nat) : Nat → α → α
  | 0, a => a
  | n+1, a => f (i+n) (advance i n a)
def trans (i j : Nat) (a : α) : α := advance f i (j-i) a

theorem advance_add (i n m : Nat) (a : α) :
    advance f i (n+m) a = advance f (i+n) m (advance f i n a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change f (i+(n+m)) (advance f i (n+m) a) =
      f ((i+n)+m) (advance f (i+n) m (advance f i n a))
    rw [ih, Nat.add_assoc]

theorem trans_self (i : Nat) (a : α) : trans f i i a = a := by
  simp [trans, advance]
theorem trans_comp {i j k : Nat} (hij : i≤j) (hjk : j≤k) (a : α) :
    trans f j k (trans f i j a) = trans f i k a := by
  have h1 : i+(j-i)=j := by omega
  have h2 : (j-i)+(k-j)=k-i := by omega
  unfold trans
  rw [← h2, advance_add, h1]

def Rel (p q : Nat × α) : Prop :=
  ∃ k : Nat, p.1≤k ∧ q.1≤k ∧ trans f p.1 k p.2 = trans f q.1 k q.2

theorem rel_extend (p q : Nat × α) {k l : Nat}
    (hp : p.1≤k) (hq : q.1≤k) (hk : k≤l)
    (h : trans f p.1 k p.2 = trans f q.1 k q.2) :
    trans f p.1 l p.2 = trans f q.1 l q.2 := by
  rw [← trans_comp f hp hk, ← trans_comp f hq hk, h]

def limitSetoid : Setoid (Nat × α) where
  r := Rel f
  iseqv := {
    refl := fun p => ⟨p.1, Nat.le_refl _,Nat.le_refl _,rfl⟩
    symm := by
      intro p q h
      obtain ⟨k,hp,hq,e⟩ := h
      exact ⟨k,hq,hp,e.symm⟩
    trans := by
      intro p q r hp hq
      obtain ⟨k,hpk,hqk,e⟩ := hp
      obtain ⟨l,hql,hrl,d⟩ := hq
      let m := max k l
      have hkm : k≤m := Nat.le_max_left _ _
      have hlm : l≤m := Nat.le_max_right _ _
      exact ⟨m,by omega,by omega,
        (rel_extend f p q hpk hqk hkm e).trans (rel_extend f q r hql hrl hlm d)⟩
  }

def Limit := Quotient (limitSetoid f)
def incl (i : Nat) (a : α) : Limit f := Quotient.mk _ (i,a)

theorem incl_advance {i j : Nat} (h : i≤j) (a : α) :
    incl f i a = incl f j (trans f i j a) := by
  apply Quotient.sound
  exact ⟨j,h,Nat.le_refl _,(trans_self f j _).symm⟩

variable (inj : ∀ i, Function.Injective (f i))
include inj in
theorem advance_inj (i n : Nat) : Function.Injective (advance f i n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro a b h
    exact ih (inj (i+n) h)

include inj in
theorem incl_inj (i : Nat) : Function.Injective (incl f i) := by
  intro a b h
  have r : Rel f (i,a) (i,b) := Quotient.exact h
  obtain ⟨k,_,_,e⟩ := r
  exact advance_inj f inj i (k-i) e

variable (op : α → α → α)
variable (hom : ∀ i a b, f i (op a b) = op (f i a) (f i b))
include hom in
theorem advance_hom (i n : Nat) (a b : α) :
    advance f i n (op a b) = op (advance f i n a) (advance f i n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (i+n) (advance f i n (op a b)) =
      op (f (i+n) (advance f i n a)) (f (i+n) (advance f i n b))
    rw [ih, hom]
include hom in
theorem trans_hom (i j : Nat) (a b : α) :
    trans f i j (op a b) = op (trans f i j a) (trans f i j b) :=
  advance_hom f op hom i (j-i) a b

def multRep (p q : Nat × α) : Nat × α :=
  let k := max p.1 q.1
  (k, op (trans f p.1 k p.2) (trans f q.1 k q.2))

include hom in
theorem multRep_at (p q : Nat × α) (k : Nat) (hp : p.1≤k) (hq : q.1≤k) :
    trans f (multRep f op p q).1 k (multRep f op p q).2 =
      op (trans f p.1 k p.2) (trans f q.1 k q.2) := by
  have hmax : max p.1 q.1 ≤ k := by omega
  change trans f (max p.1 q.1) k
      (op (trans f p.1 (max p.1 q.1) p.2) (trans f q.1 (max p.1 q.1) q.2)) = _
  rw [trans_hom f op hom, trans_comp f (Nat.le_max_left _ _) hmax,
    trans_comp f (Nat.le_max_right _ _) hmax]

include hom in
theorem multRep_congr (p q p' q' : Nat × α)
    (hp : Rel f p p') (hq : Rel f q q') :
    Rel f (multRep f op p q) (multRep f op p' q') := by
  obtain ⟨k,hpk,hpk',e⟩ := hp
  obtain ⟨l,hql,hql',d⟩ := hq
  let m := max k l
  have hkm : k≤m := Nat.le_max_left _ _
  have hlm : l≤m := Nat.le_max_right _ _
  have a : p.1≤m := by omega
  have b : q.1≤m := by omega
  have c : p'.1≤m := by omega
  have d' : q'.1≤m := by omega
  refine ⟨m,show max p.1 q.1≤m from by omega,
    show max p'.1 q'.1≤m from by omega,?_⟩
  rw [multRep_at f op hom p q m a b, multRep_at f op hom p' q' m c d',
      rel_extend f p p' hpk hpk' hkm e, rel_extend f q q' hql hql' hlm d]

include hom in
def mul : Limit f → Limit f → Limit f :=
  fun a b => Quotient.liftOn₂ a b
    (fun p q => Quotient.mk _ (multRep f op p q))
    (fun p q p' q' hp hq => Quotient.sound (multRep_congr f op hom p q p' q' hp hq))

theorem incl_mul (i : Nat) (a b : α) :
    mul f op hom (incl f i a) (incl f i b) = incl f i (op a b) := by
  change incl f (max i i) (op (trans f i (max i i) a) (trans f i (max i i) b)) = _
  rw [Nat.max_self, trans_self, trans_self]

theorem exists_at (a : Limit f) : ∃ i x, incl f i x = a := by
  induction a using Quotient.inductionOn with
  | _ p => exact ⟨p.1,p.2,rfl⟩

theorem exists_at_after (a : Limit f) (j : Nat) :
    ∃ i : Nat, j≤i ∧ ∃ x, incl f i x = a := by
  obtain ⟨i,x,hx⟩ := exists_at f a
  let k := max i j
  exact ⟨k,Nat.le_max_right _ _,trans f i k x,
    (incl_advance f (Nat.le_max_left _ _) x).symm.trans hx⟩

theorem three_at (a b c : Limit f) :
    ∃ i : Nat, ∃ x y z, incl f i x = a ∧ incl f i y = b ∧ incl f i z = c := by
  obtain ⟨i,x,hx⟩ := exists_at f a
  obtain ⟨j,hij,y,hy⟩ := exists_at_after f b i
  obtain ⟨k,hjk,z,hz⟩ := exists_at_after f c j
  have hik : i≤k := Nat.le_trans hij hjk
  exact ⟨k,trans f i k x,trans f j k y,z,
    (incl_advance f hik x).symm.trans hx,(incl_advance f hjk y).symm.trans hy,hz⟩

theorem limit_ld (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))
    (a b c : Limit f) :
    mul f op hom a (mul f op hom b c) =
      mul f op hom (mul f op hom a b) (mul f op hom a c) := by
  obtain ⟨i,x,y,z,hx,hy,hz⟩ := three_at f a b c
  rw [← hx,←hy,←hz]
  simp only [incl_mul]
  exact congrArg (incl f i) (ld x y z)

include inj in
theorem limit_cancel (cancel : ∀ a b c : α, op a b = op a c → b=c)
    (a b c : Limit f) :
    mul f op hom a b = mul f op hom a c → b = c := by
  obtain ⟨i,x,y,z,hx,hy,hz⟩ := three_at f a b c
  rw [← hx,←hy,←hz]
  simp only [incl_mul]
  intro h
  exact congrArg (incl f i) (cancel x y z (incl_inj f inj i h))


section Universal
variable {β : Type u}
variable (maps : Nat → α → β)
variable (compat : ∀ i a, maps (i+1) (f i a) = maps i a)
include compat in
theorem compatible_advance (i n : Nat) (a : α) :
    maps (i+n) (advance f i n a) = maps i a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change maps (i+(n+1)) (f (i+n) (advance f i n a)) = _
    rw [show i+(n+1)=i+n+1 by omega, compat, ih]

include compat in
theorem compatible_trans {i j : Nat} (hij : i≤j) (a : α) :
    maps j (trans f i j a) = maps i a := by
  have h := compatible_advance f maps compat i (j-i) a
  rw [show i+(j-i)=j by omega] at h
  exact h

include compat in
def desc : Limit f → β :=
  Quotient.lift (fun p => maps p.1 p.2) (by
    intro p q h
    obtain ⟨k,hp,hq,e⟩ := h
    change maps p.1 p.2 = maps q.1 q.2
    rw [← compatible_trans f maps compat hp p.2, ← compatible_trans f maps compat hq q.2, e])

theorem desc_incl (i : Nat) (a : α) : desc f maps compat (incl f i a) = maps i a := rfl

theorem desc_unique (g : Limit f → β) (hg : ∀ i a, g (incl f i a) = maps i a) :
    g = desc f maps compat := by
  funext b
  obtain ⟨i,a,ha⟩ := exists_at f b
  rw [← ha, desc_incl, hg]

theorem desc_hom (o : β → β → β)
    (hm : ∀ i a b, maps i (op a b) = o (maps i a) (maps i b))
    (a b : Limit f) :
    desc f maps compat (mul f op hom a b) =
      o (desc f maps compat a) (desc f maps compat b) := by
  obtain ⟨i,x,y,z,hx,hy,_⟩ := three_at f a b b
  rw [← hx, ← hy, incl_mul]
  simp only [desc_incl]
  exact hm i x y
end Universal

#print axioms desc_unique
#print axioms desc_hom
#print axioms incl_inj
#print axioms limit_ld
#print axioms limit_cancel
end C1DirectLimit

