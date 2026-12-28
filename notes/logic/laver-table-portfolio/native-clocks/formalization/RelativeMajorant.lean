import RelativeCountdown

namespace RelativeMajorant
open RelativeCountdown

def seed (q : Nat→Nat) : Nat→Nat
  | 0 => q 0+1
  | x+1 => seed q x + q (x+1)+1

theorem seed_succ (q : Nat→Nat) (x : Nat) : seed q x + 1 ≤ seed q (x+1) := by
  simp [seed]

theorem seed_mono (q : Nat→Nat) {x y : Nat} (h : x≤y) : seed q x≤seed q y := by
  induction y with
  | zero => 
    have heq : x=0 := by omega
    rw [heq]
    exact Nat.le_refl _
  | succ y ih =>
    by_cases hxy : x≤y
    · exact Nat.le_trans (ih hxy) (by have := seed_succ q y; omega)
    · have heq : x=y+1 := by omega
      rw [heq]
      exact Nat.le_refl _

theorem seed_large (q : Nat→Nat) (x : Nat) : x+1≤seed q x := by
  induction x with
  | zero => simp [seed]
  | succ x ih => have := seed_succ q x; omega

theorem seed_oracle (q : Nat→Nat) (x : Nat) : q x≤seed q x := by
  cases x <;> simp [seed]
  omega

def iter (f : Nat→Nat) (x : Nat) : Nat→Nat
  | 0 => x
  | n+1 => f (iter f x n)

theorem iter_mono (f : Nat→Nat) (hm : ∀ a b, a≤b→f a≤f b)
    {x y : Nat} (h : x≤y) (n : Nat) : iter f x n≤iter f y n := by
  induction n with
  | zero => exact h
  | succ n ih => exact hm _ _ ih

theorem iter_ge (f : Nat→Nat) (he : ∀ a, a≤f a) (x n : Nat) :
    x≤iter f x n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (he _)

theorem iter_count (f : Nat→Nat) (he : ∀ a, a≤f a)
    (x : Nat) {n m : Nat} (h : n≤m) : iter f x n≤iter f x m := by
  induction m with
  | zero => 
    have heq : n=0 := by omega
    rw [heq]
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hnm : n≤m
    · exact Nat.le_trans (ih hnm) (he _)
    · have heq : n=m+1 := by omega
      rw [heq]
      exact Nat.le_refl _

def fast (q : Nat→Nat) : Nat→Nat→Nat
  | 0 => seed q
  | n+1 => fun x => iter (fast q n) x (x+1)

theorem fast_ext (q : Nat→Nat) (n x : Nat) : x+1≤fast q n x := by
  induction n generalizing x with
  | zero => exact seed_large q x
  | succ n ih =>
    change x+1≤fast q n (iter (fast q n) x x)
    have h := iter_ge (fast q n) (fun a => by have := ih a; omega) x x
    have h' := ih (iter (fast q n) x x)
    omega

theorem fast_mono (q : Nat→Nat) (n : Nat) {x y : Nat} (h : x≤y) :
    fast q n x≤fast q n y := by
  induction n generalizing x y with
  | zero => exact seed_mono q h
  | succ n ih =>
    change iter (fast q n) x (x+1)≤iter (fast q n) y (y+1)
    refine Nat.le_trans (iter_mono _ (fun _ _ h => ih h) h _) ?_
    exact iter_count _ (fun a => by have := fast_ext q n a; omega) _ (by omega)

theorem fast_level (q : Nat→Nat) (n x : Nat) :
    fast q n x≤fast q (n+1) x := by
  change iter (fast q n) x 1≤iter (fast q n) x (x+1)
  exact iter_count _ (fun a => by have := fast_ext q n a; omega) _ (by omega)

theorem fast_level_mono (q : Nat→Nat) {n m : Nat} (h : n≤m) (x : Nat) :
    fast q n x≤fast q m x := by
  induction m with
  | zero => 
    have heq : n=0 := by omega
    rw [heq]
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hnm : n≤m
    · exact Nat.le_trans (ih hnm) (fast_level q m x)
    · have heq : n=m+1 := by omega
      rw [heq]
      exact Nat.le_refl _

theorem fast_twice (q : Nat→Nat) (n x : Nat) (hx : 1≤x) :
    fast q n (fast q n x)≤fast q (n+1) x := by
  change iter (fast q n) x 2≤iter (fast q n) x (x+1)
  exact iter_count _ (fun a => by have := fast_ext q n a; omega) _ (by omega)

theorem fin_uniform {m : Nat} (p : Fin m→Nat→Prop)
    (h : ∀ i, ∃ n, p i n) (hm : ∀ i a b, a≤b→p i a→p i b) :
    ∃ n, ∀ i, p i n := by
  induction m with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := h (Fin.last m)
    obtain ⟨b,hb⟩ := ih (fun i n => p i.castSucc n)
      (fun i => h i.castSucc) (fun i => hm i.castSucc)
    refine ⟨max a b,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hm _ _ _ (Nat.le_max_left _ _) ha
    · exact hm _ _ _ (Nat.le_max_right _ _) (hb j)

def Bound (q : Nat→Nat) {arity : Nat} (t : RPR arity) (n : Nat) : Prop :=
  ∀ x, 1≤x → ∀ args : Fin arity→Nat,
    (∀ i, args i≤x) → RPR.eval q t args≤fast q n x

theorem bound_mono (q : Nat→Nat) {arity : Nat} (t : RPR arity)
    {n m : Nat} (h : n≤m) (hb : Bound q t n) : Bound q t m := by
  intro x hx args ha
  exact Nat.le_trans (hb x hx args ha) (fast_level_mono q h x)

theorem consV_bound {n : Nat} {x a : Nat} {args : Fin n→Nat}
    (ha : a≤x) (h : ∀ i, args i≤x) :
    ∀ i, consV a args i≤x := by
  intro i
  unfold consV
  split
  · exact ha
  · exact h _

theorem prim_eval_loop (q : Nat→Nat) {n : Nat} (b : RPR n) (s : RPR (n+2))
    (args : Fin n→Nat) (k : Nat) :
    RPR.eval q (.prim b s) (consV k args)=
      Nat.rec (motive:=fun _=>Nat) (RPR.eval q b args)
        (fun j v => RPR.eval q s (consV j (consV v args))) k := by
  induction k with
  | zero => exact eval_base q b s args
  | succ k ih => rw [eval_step,ih]

theorem prim_bound (q : Nat→Nat) {n : Nat} (b : RPR n) (s : RPR (n+2))
    {l : Nat} (hb : Bound q b l) (hs : Bound q s l) : Bound q (.prim b s) (l+1) := by
  intro x hx args ha
  let ps := tailV args
  have hp : ∀ i, ps i≤x := by intro i; exact ha _
  have ec : consV (args 0) ps=args := by
    funext i
    unfold ps consV tailV
    split
    · rename_i h
      congr 1
      exact Fin.eq_of_val_eq (by simpa using h.symm)
    · congr 1; apply Fin.eq_of_val_eq; simp; omega
  have hloop : ∀ k, k≤x →
      RPR.eval q (.prim b s) (consV k ps)≤iter (fast q l) x (k+1) := by
    intro k hk
    induction k with
    | zero =>
      rw [eval_base]
      exact hb x hx ps hp
    | succ k ih =>
      rw [eval_step]
      have hix := ih (by omega)
      let y := iter (fast q l) x (k+1)
      have hxy : x≤y := iter_ge _ (fun a => by have := fast_ext q l a; omega) _ _
      have hy : 1≤y := by omega
      have hargs : ∀ i, consV k (consV (RPR.eval q (.prim b s) (consV k ps)) ps) i≤y :=
        consV_bound (by omega) (consV_bound hix (fun i => Nat.le_trans (hp i) hxy))
      exact hs y hy _ hargs
  rw [← ec]
  refine Nat.le_trans (hloop _ (ha 0)) ?_
  change iter (fast q l) x (args 0+1)≤iter (fast q l) x (x+1)
  exact iter_count _ (fun a => by have := fast_ext q l a; omega) _ (by have := ha 0; omega)

theorem every_term_bound (q : Nat→Nat) {arity : Nat} (t : RPR arity) :
    ∃ n, Bound q t n := by
  induction t with
  | zero n => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ =>
    refine ⟨0,?_⟩
    intro x _ args ha
    change args 0+1≤seed q x
    have := seed_large q x; have := ha 0; omega
  | oracle =>
    refine ⟨0,?_⟩
    intro x _ args ha
    change q (args 0)≤seed q x
    exact Nat.le_trans (seed_oracle q (args 0)) (seed_mono q (ha 0))
  | proj i =>
    refine ⟨0,?_⟩
    intro x _ args ha
    change args i≤seed q x
    have := seed_large q x; have := ha i; omega
  | @comp n m f as ihf iha =>
    obtain ⟨a,hf⟩ := ihf
    obtain ⟨b,hb⟩ := fin_uniform (fun i l => Bound q (as i) l) iha
      (fun i j k h => bound_mono q (as i) h)
    let l := max a b
    refine ⟨l+1,?_⟩
    intro x hx args ha
    have hf' := bound_mono q f (Nat.le_max_left a b) hf
    have hb' : ∀ i, Bound q (as i) l := fun i =>
      bound_mono q (as i) (Nat.le_max_right a b) (hb i)
    have hlarge : 1≤fast q l x := by have := fast_ext q l x; omega
    change RPR.eval q f (fun i => RPR.eval q (as i) args)≤_
    exact Nat.le_trans (hf' _ hlarge _ (fun i => hb' i x hx args ha)) (fast_twice q l x hx)
  | prim b s ihb ihs =>
    obtain ⟨j,hb⟩ := ihb
    obtain ⟨k,hs⟩ := ihs
    exact ⟨max j k+1,prim_bound q b s
      (bound_mono q b (Nat.le_max_left j k) hb)
      (bound_mono q s (Nat.le_max_right j k) hs)⟩

theorem unary_coverage (q : Nat→Nat) (f : Nat→Nat) (hf : PRStream q f) :
    ∃ n, 1≤n ∧ f 0≤n ∧ ∀ i, f (i+1)≤fast q n (i+n) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨l,hl⟩ := every_term_bound q t
  let n := max (max l 1) (f 0)
  refine ⟨n,by dsimp [n]; omega,by dsimp [n]; omega,?_⟩
  intro i
  have hn : 1≤n := by dsimp [n]; omega
  have hln : l≤n := by dsimp [n]; omega
  rw [← ht]
  exact Nat.le_trans (hl (i+n) (by omega) _ (fun j => by
    have : j=0 := Fin.eq_of_val_eq (by omega)
    subst j
    change i+1≤i+n
    omega)) (fast_level_mono q hln _)

def addCode : RPR 2 := .prim (.proj 0) (c1 .succ (.proj 1))

theorem addCode_eval (q : Nat→Nat) (a b : Nat) :
    RPR.eval q addCode (v2 a b)=a+b := by
  induction a with
  | zero => change b=0+b; omega
  | succ a ih =>
    change RPR.eval q addCode (v2 a b)+1=a+1+b
    omega

def seedCode : RPR 1 :=
  .prim (c1 .succ (c1 .oracle (.zero 0)))
    (c1 .succ (c2 addCode (.proj 1) (c1 .oracle (c1 .succ (.proj 0)))))

theorem seedCode_eval (q : Nat→Nat) (x : Nat) :
    RPR.eval q seedCode (v1 x)=seed q x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change RPR.eval q addCode (v2 (RPR.eval q seedCode (v1 x)) (q (x+1)))+1=_
    rw [addCode_eval,ih]
    rfl

def iterCode (f : RPR 1) : RPR 2 := .prim (.proj 0) (c1 f (.proj 1))

theorem iterCode_eval (q : Nat→Nat) (f : RPR 1) (x k : Nat) :
    RPR.eval q (iterCode f) (v2 k x)=iter (fun a => RPR.eval q f (v1 a)) x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change RPR.eval q (.prim (.proj 0) (c1 f (.proj 1))) (consV (k+1) (v1 x))=_
    rw [eval_step,eval_c1,eval_proj]
    change RPR.eval q f (v1 (RPR.eval q (iterCode f) (v2 k x)))=_
    rw [ih]
    rfl

def fastCode : Nat→RPR 1
  | 0 => seedCode
  | n+1 => c2 (iterCode (fastCode n)) (c1 .succ (.proj 0)) (.proj 0)

theorem fastCode_eval (q : Nat→Nat) (n x : Nat) :
    RPR.eval q (fastCode n) (v1 x)=fast q n x := by
  induction n generalizing x with
  | zero => exact seedCode_eval q x
  | succ n ih =>
    change RPR.eval q (iterCode (fastCode n)) (v2 (x+1) x)=_
    rw [iterCode_eval]
    have hh : (fun a => RPR.eval q (fastCode n) (v1 a))=fast q n := funext ih
    rw [hh]
    rfl

def height (q : Nat→Nat) (n i : Nat) := fast q n (i+n)

/- Fixed n code. Argument 0 is intentionally ignored. There is no
   assertion that the *variable* level fast hierarchy is RPR. -/
def heightCode (n : Nat) : RPR 2 :=
  c1 (fastCode n) (c2 addCode (.proj 1) (const 2 n))

theorem heightCode_eval (q : Nat→Nat) (n a i : Nat) :
    RPR.eval q (heightCode n) (v2 a i)=height q n i := by
  simp only [heightCode,eval_c1,eval_c2,eval_const,eval_proj]
  change RPR.eval q (fastCode n) (v1 (RPR.eval q addCode (v2 i n)))=_
  rw [addCode_eval,fastCode_eval]
  rfl

theorem run_congr (C : BoundedCountdown.Codes) (h k : Nat→Nat→Nat)
    (n : Nat) (he : ∀ i,h n i=k n i) (i : Nat) :
    BoundedCountdown.run C h n i=BoundedCountdown.run C k n i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [BoundedCountdown.run,ih,he i]

theorem fast_controller_admitted (q : Nat→Nat) {C : BoundedCountdown.Codes}
    {V : RPR 1} {L : RPR 2} (P : Pins q C V L) (n : Nat) :
    PRStream q (BoundedCountdown.Stream C (height q) n) := by
  have h := stream_admitted q P (H:=heightCode n) (height:=fun _ => height q n)
    (heightCode_eval q n) n
  obtain ⟨t,ht⟩ := h
  refine ⟨t,fun i => ?_⟩
  rw [ht]
  unfold BoundedCountdown.Stream
  rw [run_congr C (fun _ => height q n) (height q) n (fun _ => rfl) i]

/- Under only local validity/comparator syntax pins, the fixed-level
   majorant now discharges all source-admission AND code coverage
   conditions of the exact descending controller. -/
theorem fast_controller_iff (q : Nat→Nat) {C : BoundedCountdown.Codes}
    {V : RPR 1} {L : RPR 2} (P : Pins q C V L) :
    (∀ n, BoundedCountdown.Halt C (height q) n) ↔
      ∀ f, PRStream q f → ¬ BoundedCountdown.Desc C f := by
  apply BoundedCountdown.universal_halt_iff
  refine ⟨fast_controller_admitted q P,?_⟩
  intro f hf hd
  obtain ⟨n,_,h0,hc⟩ := unary_coverage q f hf
  exact ⟨n,⟨f 0,h0,hd.1 0,BoundedCountdown.le_refl C _ (hd.1 0)⟩,hc⟩

#print axioms fastCode_eval
#print axioms fast_controller_admitted
#print axioms fast_controller_iff
#print axioms every_term_bound
#print axioms unary_coverage
end RelativeMajorant
