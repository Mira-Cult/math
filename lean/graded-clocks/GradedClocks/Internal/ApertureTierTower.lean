import GradedClocks.Internal.ApertureTierCoat

/-! A single tower bound for all hereditary requests of one specialization.
Ranked cuts are proof syntax only. Results are compared via the height algebra,
not by assuming confluence of the raw term rewrite system. -/
namespace Aperture.Tier.Scan.Tower

def idle : (j : Nat) → Obj Nat j
  | 0 => (0 : Nat)
  | 1 => fun x : Nat => x + 5
  | j+2 => fun f => f (idle j) + 5

def project : (j : Nat) → Obj Nat j → Nat
  | 0, x => x
  | j+1, f => f (idle j)

theorem idle_apply (j : Nat) (x : Obj Nat j) : idle (j+1) x = project j x + 5 := by
  cases j <;> rfl

def weights : Alg Nat where
  base := 0
  arrow x y := max x y + 1
  forallR k f := f (idle k) + 1
  ap _ f x := f x

theorem strict : Strict weights := by intro _ _ _; rfl

abbrev Env := Dict Nat
def init : Env := fun j _ => idle j

@[simp] theorem init_push (k : Nat) : push init k (idle k) = init := by
  funext j i
  by_cases e : k = j
  · subst j; cases i <;> simp [init]
  · rw [pushN _ _ e]

theorem read (u : Ty) : sem weights u init = ht u := by
  induction u with
  | ground | var => rfl
  | arr a b i l => rw [sem,i,l]; rfl
  | all k u i =>
    change sem weights u (push init k (idle k)) + 1 = _
    rw [init_push,i]; rfl
  | app k f u i =>
    change idle (k+1) (arg (sem weights u) init k) = _
    rw [idle_apply]
    cases k <;> simp [project,arg,i,ht]

/-- cut k b u binds a grade-k variable in b. The operand u is proper for
k=0 and is a body under one grade-(k-1) binder otherwise. -/
inductive Raw where
  | ground
  | var (i : Nat)
  | arr (u v : Raw)
  | all (k : Nat) (u : Raw)
  | app (k f : Nat) (u : Raw)
  | cut (k : Nat) (b u : Raw)

def embed : Ty → Raw
  | .ground => .ground
  | .var i => .var i
  | .arr u v => .arr (embed u) (embed v)
  | .all k u => .all k (embed u)
  | .app k f u => .app k f (embed u)

def ev : Raw → Env → Nat
  | .ground, _ => 0
  | .var i, Γ => Γ 0 i
  | .arr u v, Γ => max (ev u Γ) (ev v Γ) + 1
  | .all k u, Γ => ev u (push Γ k (idle k)) + 1
  | .app k f u, Γ => Γ (k+1) f (arg (ev u) Γ k)
  | .cut k b u, Γ => ev b (push Γ k (arg (ev u) Γ k))

theorem emb_ev (u : Ty) : ev (embed u) = sem weights u := by
  induction u with
  | ground | var => rfl
  | arr a b i l => funext Γ; rw [embed,ev,i,l]; rfl
  | all k u i => funext Γ; rw [embed,ev,i]; rfl
  | app k f u i => funext Γ; rw [embed,ev,i]; rfl

def dep : Raw → Nat
  | .ground | .var _ => 0
  | .arr u v | .cut _ u v => max (dep u) (dep v) + 1
  | .all _ u | .app _ _ u => dep u + 1

def rank : Raw → Nat
  | .ground | .var _ => 0
  | .arr u v => max (rank u) (rank v)
  | .all _ u | .app _ _ u => rank u
  | .cut k u v => max (k+1) (max (rank u) (rank v))

@[simp] theorem rank_embed (u : Ty) : rank (embed u) = 0 := by
  induction u <;> simp_all [rank,embed]

theorem dep_embed (u : Ty) : dep (embed u) ≤ ht u := by
  induction u <;> simp only [dep,embed,ht] <;> omega

theorem normal_ev (u : Raw) (h : rank u = 0) : ev u init ≤ 5 * dep u := by
  induction u with
  | ground | var => exact Nat.le_refl _
  | arr a b i l =>
    simp [rank] at h
    have := i h.1; have := l h.2
    rw [ev,dep]; omega
  | all k u i =>
    rw [ev,dep,init_push]; have := i h; omega
  | app k f u i =>
    change idle (k+1) (arg (ev u) init k) ≤ _
    rw [idle_apply,dep]
    have := i h
    cases k <;> simp only [project,arg,init_push] <;> omega
  | cut => rw [rank] at h; omega

def ren (r : Rename) : Raw → Raw
  | .ground => .ground
  | .var i => .var (r 0 i)
  | .arr u v => .arr (ren r u) (ren r v)
  | .all k u => .all k (ren (lift r k) u)
  | .app k f u => .app k (r (k+1) f) (ren (under r k) u)
  | .cut k b u => .cut k (ren (lift r k) b) (ren (under r k) u)

variable {r : Rename} {Γ Δ : Env} {j c k : Nat} {a b u : Raw}

@[simp] theorem ren_dep (u : Raw) (r : Rename) : dep (ren r u) = dep u := by
  induction u generalizing r <;> simp_all [ren,dep]

@[simp] theorem ren_rank (u : Raw) (r : Rename) : rank (ren r u) = rank u := by
  induction u generalizing r <;> simp_all [ren,rank]

theorem ren_ev (h : Via r Γ Δ) (u : Raw) : ev (ren r u) Δ = ev u Γ := by
  induction u generalizing Γ Δ r with
  | ground => rfl
  | var i => exact h 0 i
  | arr u v i l => rw [ren,ev,ev,i h,l h]
  | all k u i => rw [ren,ev,ev,i (h.lifted _)]
  | app k f u i =>
    rw [ren,ev,ev,h (k+1) f]
    apply congrArg (Γ (k+1) f)
    cases k with
    | zero => exact i h
    | succ => funext x; exact i (h.lifted x)
  | cut k b u l i =>
    rw [ren,ev,ev]
    have m : arg (ev (ren (under r k) u)) Δ k = arg (ev u) Γ k := by
      cases k with
      | zero => exact i h
      | succ => funext x; exact i (h.lifted x)
    rw [m]; exact l (h.lifted _)

def op (j k : Nat) (a : Raw) : Raw := ren (under (bump k) j) a
def argOp (j : Nat) (a : Raw) : Nat → Raw
  | 0 => a
  | k+1 => op j k a

@[simp] theorem op_dep (j k : Nat) (a : Raw) : dep (op j k a) = dep a := ren_dep _ _
@[simp] theorem op_rank (j k : Nat) (a : Raw) : rank (op j k a) = rank a := ren_rank _ _
@[simp] theorem argOp_dep (j k : Nat) (a : Raw) : dep (argOp j a k) = dep a := by
  cases k <;> simp [argOp]
@[simp] theorem argOp_rank (j k : Nat) (a : Raw) : rank (argOp j a k) = rank a := by
  cases k <;> simp [argOp]

theorem lifted (h : Place Γ Δ j c (arg (ev a) Δ j)) (k : Nat) (x : Obj Nat k) :
    Place (push Γ k x) (push Δ k x) j (raised j c k)
      (arg (ev (op j k a)) (push Δ k x) j) := by
  have e : arg (ev (op j k a)) (push Δ k x) j = arg (ev a) Δ j := by
    cases j with
    | zero => exact ren_ev (Via.bumped Δ k x) _
    | succ => funext y; exact ren_ev ((Via.bumped Δ k x).lifted y) _
  rw [e]; exact h.lifted _ _

/-- One non-hereditary substitution, suspending the lower requests. -/
def fill (j : Nat) : Nat → Raw → Raw → Raw
  | _, _, .ground => .ground
  | c, a, .var i => if j = 0 then
      if c = i then a else .var (lower c i) else .var i
  | c, a, .arr u v => .arr (fill j c a u) (fill j c a v)
  | c, a, .all k u => .all k (fill j (raised j c k) (op j k a) u)
  | c, a, .app k f u =>
      let t := fill j (localCut j c k) (argOp j a k) u
      if j = k+1 then
        if c = f then .cut k a t else .app k (lower c f) t
      else .app k f t
  | c, a, .cut k b u => .cut k (fill j (raised j c k) (op j k a) b)
      (fill j (localCut j c k) (argOp j a k) u)

theorem fill_ev (h : Place Γ Δ j c (arg (ev a) Δ j)) (u : Raw) :
    ev (fill j c a u) Δ = ev u Γ := by
  induction u generalizing c a Γ Δ with
  | ground => rfl
  | var i =>
    by_cases e : j = 0
    · subst j
      rw [fill,ev,h.main i]
      split
      · split <;> rfl
      · contradiction
    · rw [fill,ev,h.side 0 e,ite_eq_right e]; rfl
  | arr u v i l => rw [fill,ev,ev,i h,l h]
  | all k u i => rw [fill,ev,ev,i (lifted h _ _)]
  | app k f u i =>
    let t := fill j (localCut j c k) (argOp j a k) u
    have m : arg (ev t) Δ k = arg (ev u) Γ k := by
      cases k with
      | zero => exact i h
      | succ => funext x; exact i (lifted h _ x)
    by_cases e : j = k+1
    · subst j
      simp only [fill,ite_true,ev,h.main f]
      by_cases eq : c = f
      · rw [ite_eq_left eq,ite_eq_left eq,← m]; rfl
      · rw [ite_eq_right eq,ite_eq_right eq,ev,← m]
    · simp only [fill,ite_eq_right e,ev,h.side (k+1) e]
      rw [← m]
  | cut k b u l i =>
    let t := fill j (localCut j c k) (argOp j a k) u
    have m : arg (ev t) Δ k = arg (ev u) Γ k := by
      cases k with
      | zero => exact i h
      | succ => funext x; exact i (lifted h _ x)
    rw [fill,ev,ev,← m]; exact l (lifted h _ _)

theorem fill_dep (j c : Nat) (a u : Raw) : dep (fill j c a u) ≤ dep a + dep u := by
  induction u generalizing c a with
  | ground => simp [fill,dep]
  | var i =>
    simp only [fill,dep]
    split
    · split <;> simp [dep]
    · simp [dep]
  | arr x y i l =>
    have := i c a; have := l c a
    rw [fill,dep,dep]; omega
  | all k x i =>
    have e := i (raised j c k) (op j k a)
    rw [op_dep] at e
    rw [fill,dep,dep]; omega
  | app k f x i =>
    have e := i (localCut j c k) (argOp j a k)
    rw [argOp_dep] at e
    simp only [fill,dep]
    split
    · split <;> rw [dep] <;> omega
    · rw [dep]; omega
  | cut k x y i l =>
    have e := i (raised j c k) (op j k a)
    have b := l (localCut j c k) (argOp j a k)
    rw [op_dep] at e
    rw [argOp_dep] at b
    rw [fill,dep,dep]; omega

theorem fill_rank {m : Nat} (hj : j ≤ m) (ha : rank a ≤ m) (hu : rank u ≤ m) :
    rank (fill j c a u) ≤ m := by
  induction u generalizing c a with
  | ground => exact Nat.zero_le _
  | var i =>
    simp only [fill]
    split
    · split <;> first | exact ha | exact Nat.zero_le _
    · exact Nat.zero_le _
  | arr x y i l =>
    rw [rank] at hu
    rw [fill,rank]
    exact Nat.max_le.mpr ⟨i ha (Nat.max_le.mp hu).1,l ha (Nat.max_le.mp hu).2⟩
  | all k x i =>
    rw [fill,rank]; exact i (by simpa using ha) hu
  | app k f x i =>
    have e := i (c := localCut j c k) (a := argOp j a k) (by simpa using ha) hu
    simp only [fill]
    split
    · split
      · rw [rank]; omega
      · exact e
    · exact e
  | cut k x y i l =>
    rw [rank] at hu
    rw [fill,rank]
    exact Nat.max_le.mpr ⟨(Nat.max_le.mp hu).1,Nat.max_le.mpr
      ⟨i (by simpa using ha) (by omega),l (by simpa using ha) (by omega)⟩⟩

def pass (j : Nat) : Raw → Raw
  | .ground => .ground
  | .var i => .var i
  | .arr u v => .arr (pass j u) (pass j v)
  | .all k u => .all k (pass j u)
  | .app k f u => .app k f (pass j u)
  | .cut k b u => if k = j then fill k 0 (pass j u) (pass j b)
      else .cut k (pass j b) (pass j u)

theorem pass_ev (j : Nat) (u : Raw) : ev (pass j u) = ev u := by
  induction u with
  | ground | var => rfl
  | arr a b i l => funext Γ; rw [pass,ev,ev,i,l]
  | all k u i => funext Γ; rw [pass,ev,ev,i]
  | app k f u i => funext Γ; rw [pass,ev,ev,i]
  | cut k b u l i =>
    funext Γ; rw [pass]
    split
    · rw [fill_ev (place Γ k _),l,i]; rfl
    · rw [ev,ev,l,i]

theorem pass_rank (h : rank u ≤ j+1) : rank (pass j u) ≤ j := by
  induction u with
  | ground | var => exact Nat.zero_le _
  | arr a b i l =>
    rw [rank] at h
    rw [pass,rank]
    exact Nat.max_le.mpr ⟨i (by omega),l (by omega)⟩
  | all _ _ i | app _ _ _ i => exact i h
  | cut k b u l i =>
    rw [rank] at h
    have x := i (by omega)
    have y := l (by omega)
    rw [pass]
    split
    · exact fill_rank (by omega) x y
    · rw [rank]; omega

/-- One-pass cost ignoring names. The contraction case charges the sum of
the two depths; this upper is invariant under every renaming. -/
def work (j : Nat) : Raw → Nat
  | .ground | .var _ => 0
  | .arr u v => max (work j u) (work j v) + 1
  | .all _ u | .app _ _ u => work j u + 1
  | .cut k b u =>
      if k = j then work j b + work j u else max (work j b) (work j u) + 1

@[simp] theorem work_ren (j : Nat) (u : Raw) (r : Rename) : work j (ren r u) = work j u := by
  induction u generalizing r <;> simp_all [ren,work]

@[simp] theorem work_op (j i k : Nat) (a : Raw) : work j (op i k a) = work j a :=
  work_ren _ _ _

@[simp] theorem work_argOp (j i k : Nat) (a : Raw) : work j (argOp i a k) = work j a := by
  cases k <;> simp [argOp]

theorem pass_dep (j : Nat) (u : Raw) : dep (pass j u) ≤ work j u := by
  induction u with
  | ground | var => exact Nat.le_refl _
  | arr _ _ i l => rw [pass,dep,work]; omega
  | all _ _ i | app _ _ _ i => rw [pass,dep,work]; omega
  | cut k b u l i =>
    rw [pass,work]
    split
    · have := fill_dep k 0 (pass j u) (pass j b); omega
    · rw [dep]; omega

theorem work_exp (j : Nat) (u : Raw) : work j u ≤ 2 ^ dep u := by
  induction u with
  | ground | var => exact Nat.zero_le _
  | arr a b i l =>
    have x := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left (dep a) (dep b))
    have y := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right (dep a) (dep b))
    have z := Nat.pow_pos (n := dep a) (a := 2) (by decide)
    rw [work,dep,Nat.pow_succ]; omega
  | all _ u i | app _ _ u i =>
    have z := Nat.pow_pos (n := dep u) (a := 2) (by decide)
    rw [work,dep,Nat.pow_succ]; omega
  | cut k a b i l =>
    have x := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left (dep a) (dep b))
    have y := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right (dep a) (dep b))
    have z := Nat.pow_pos (n := dep a) (a := 2) (by decide)
    rw [work,dep,Nat.pow_succ]; split <;> omega

/-- One substitution into a normal body: each written edge crosses at most
one copy of the operand after the top contraction pass. -/
theorem work_fill (j c : Nat) (a : Raw) (v : Ty) :
    work j (fill (j+1) c a (embed v)) ≤ (work j a + 1) * (dep (embed v) + 1) := by
  induction v generalizing c a with
  | ground => exact Nat.zero_le _
  | var i => simp [embed,fill,work]
  | arr x y i l =>
    have s := i c a; have t := l c a
    have L := Nat.mul_le_mul_left (work j a + 1)
      (Nat.succ_le_succ (Nat.le_max_left (dep (embed x)) (dep (embed y))))
    have R := Nat.mul_le_mul_left (work j a + 1)
      (Nat.succ_le_succ (Nat.le_max_right (dep (embed x)) (dep (embed y))))
    simp only [Nat.succ_eq_add_one] at L R
    rw [embed,fill,work,dep,Nat.mul_succ]
    omega
  | all k x i =>
    have s := i (raised (j+1) c k) (op (j+1) k a)
    rw [work_op] at s
    rw [embed,fill,work,dep,Nat.mul_succ]; omega
  | app k f x i =>
    have s := i (localCut (j+1) c k) (argOp (j+1) a k)
    rw [work_argOp] at s
    rw [embed,dep,Nat.mul_succ]
    simp only [fill]
    split
    · rename_i e
      have m : k = j := (Nat.succ.inj e).symm
      split
      · rw [work,ite_eq_left m]; omega
      · rw [work]; omega
    · rw [work]; omega

theorem emb_ren (r : Rename) (a : Ty) : embed (rename r a) = ren r (embed a) := by
  induction a generalizing r <;> simp_all [rename,ren,embed]

theorem emb_op (i k : Nat) (a : Ty) : embed (operand i k a) = op i k (embed a) :=
  emb_ren _ _

theorem emb_argOp (i k : Nat) (a : Ty) :
    embed (argOperand i a k) = argOp i (embed a) k := by
  cases k
  · rfl
  · exact emb_op _ _ _

@[simp] theorem pass_embed (j : Nat) (a : Ty) : pass j (embed a) = embed a := by
  induction a <;> simp_all [pass,embed]

@[simp] theorem work_embed (j : Nat) (a : Ty) : work j (embed a) = dep (embed a) := by
  induction a <;> simp_all [work,dep,embed]

theorem grow {x m b : Nat} (p : 2 ≤ b) (h : x + 1 ≤ b^m) : x+1+1 ≤ b^(m+1) := by
  rw [Nat.pow_succ]
  have := Nat.mul_le_mul_left (b^m) p
  omega

/-- Combining the first two ranks replaces the quadratic initial exponent
by a power with written depth as exponent and operand depth as base. -/
theorem combined (j c : Nat) (a v : Ty) :
    work j (pass (j+1) (fill (j+2) c (embed a) (embed v))) + 1 ≤
      (dep (embed a) + 2) ^ dep (embed v) := by
  induction v generalizing c a with
  | ground => simp [embed,dep,fill,pass,work]
  | var i => simp [embed,dep,fill,pass,work]
  | arr x y i l =>
    have p : 0 < dep (embed a) + 2 := by omega
    have L := Nat.le_trans (i c a) (Nat.pow_le_pow_right p
      (Nat.le_max_left (dep (embed x)) (dep (embed y))))
    have R := Nat.le_trans (l c a) (Nat.pow_le_pow_right p
      (Nat.le_max_right (dep (embed x)) (dep (embed y))))
    rw [embed,dep,fill,pass,work]
    apply grow (by omega); omega
  | all k x i =>
    have e := i (raised (j+2) c k) (operand (j+2) k a)
    rw [emb_op,op_dep] at e
    rw [embed,dep,fill,pass,work]
    exact grow (by omega) e
  | app k f x i =>
    have e := i (localCut (j+2) c k) (argOperand (j+2) a k)
    rw [emb_argOp,argOp_dep] at e
    rw [embed,dep]
    simp only [fill]
    split
    · rename_i h
      have g : k = j+1 := (Nat.succ.inj h).symm
      subst k
      split
      · rw [pass,ite_eq_left rfl,pass_embed,Nat.pow_succ]
        have w := work_fill j 0 (pass (j+1)
          (fill (j+2) (localCut (j+2) c (j+1)) (argOp (j+2) (embed a) (j+1)) (embed x))) a
        have m := Nat.mul_le_mul_right (dep (embed a) + 1) e
        rw [Nat.mul_succ _ (dep (embed a) + 1)]
        have r := Nat.pow_pos (n := dep (embed x)) (a := dep (embed a) + 2) (by omega)
        omega
      · rw [pass,work]; exact grow (by omega) e
    · rw [pass,work]; exact grow (by omega) e

def tower : Nat → Nat → Nat
  | 0, b => b
  | m+1, b => tower m (2^b)

theorem inc {x y : Nat} (j : Nat) (h : x ≤ y) : tower j x ≤ tower j y := by
  induction j generalizing x y with
  | zero => exact h
  | succ j i => exact i (Nat.pow_le_pow_right (by decide) h)

theorem here (b : Nat) : b ≤ 2^b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b i =>
    have := Nat.pow_pos (n := b) (a := 2) (by decide)
    rw [Nat.pow_succ]; omega

theorem up {i j : Nat} (e : i ≤ j) (x : Nat) : tower i x ≤ tower j x := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ h => exact Nat.le_trans h (inc _ (here x))

theorem initial (j x : Nat) : x ≤ tower j x := up (Nat.zero_le j) x

theorem norm (j : Nat) (u : Raw) (h : rank u ≤ j) :
    ev u init ≤ 5 * tower j (dep u) := by
  induction j generalizing u with
  | zero => exact normal_ev u (Nat.eq_zero_of_le_zero h)
  | succ j i =>
    have e := i _ (pass_rank h)
    rw [pass_ev] at e
    exact Nat.le_trans e (Nat.mul_le_mul_left _ (inc j
      (Nat.le_trans (pass_dep j u) (work_exp j u))))

def insert (Γ : Env) (j c : Nat) (y : Obj Nat j) : Env :=
  fun k i => if e : j = k then e ▸ (if c = i then y else Γ j (lower c i)) else Γ k i

theorem placed (Γ : Env) (j c : Nat) (y : Obj Nat j) : Place (insert Γ j c y) Γ j c y := by
  constructor
  · intro i; simp [insert]
  · intro k e; funext i; simp [insert,e]

theorem inst_ev {Γ Δ : Env} {a : Ty} (h : Place Γ Δ j c (arg (sem weights a) Δ j)) (u : Ty) :
    sem weights (inst j c a u) Δ = sem weights u Γ := by
  cases j with
  | zero =>
    rw [inst]
    exact semSplice strict (fun k h => by contradiction) h _
  | succ j =>
    rw [inst]
    apply semSplice strict _ h _
    intro k e a v Δ
    have m := Nat.succ.inj e
    subst k; exact semInst strict j v a Δ

theorem first_ev (j c : Nat) (a u : Ty) :
    ht (inst j c a u) = ev (fill j c (embed a) (embed u)) init := by
  have p := placed init j c (arg (sem weights a) init j)
  rw [← read,inst_ev p]
  rw [← emb_ev a] at p
  rw [fill_ev p,emb_ev a,emb_ev u]

theorem first_rank (j c : Nat) (a u : Ty) :
    rank (fill j c (embed a) (embed u)) ≤ j :=
  fill_rank (Nat.le_refl _) (by simp) (by simp)

/-- An untuned small-grade envelope; the tower starts only after grade 2. -/
def price (j H : Nat) : Nat :=
  tower (j-2) ((H+2) ^ (if j ≤ 1 then 2 else H+2))

theorem square (j H : Nat) : (H+2)^2 ≤ price j H := by
  apply Nat.le_trans _ (initial _ _)
  apply Nat.pow_le_pow_right (by omega)
  split <;> omega

theorem cheap {m H : Nat} {a u : Ty} (ha : dep (embed a) ≤ H)
    (hu : dep (embed u) ≤ H) (e : j ≤ m) :
    ht (inst j c a u) ≤ 5 * price m H := by
  rw [first_ev]
  have r := first_rank j c a u
  cases j with
  | zero =>
    have b := normal_ev _ (Nat.eq_zero_of_le_zero r)
    refine Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_trans (fill_dep _ _ _ _) ?_))
    apply Nat.le_trans _ (square m H)
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_left (H+2) (show 2 ≤ H+2 by omega)
    omega
  | succ j =>
    have r' := pass_rank r
    cases j with
    | zero =>
      have b := normal_ev _ (Nat.eq_zero_of_le_zero r')
      rw [pass_ev] at b
      refine Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_trans (pass_dep _ _) ?_))
      apply Nat.le_trans (work_fill 0 _ _ _) (Nat.le_trans _ (square m H))
      rw [work_embed,Nat.pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    | succ j =>
      have b := norm j _ (pass_rank r')
      rw [pass_ev,pass_ev] at b
      refine Nat.le_trans b (Nat.mul_le_mul_left _ ?_)
      have p := combined j c a u
      have w := pass_dep j (pass (j+1) (fill (j+2) c (embed a) (embed u)))
      apply Nat.le_trans (inc j (Nat.le_trans w (Nat.le_of_succ_le p)))
      unfold price
      rw [ite_eq_right (show ¬m ≤ 1 by omega)]
      apply Nat.le_trans (up (show j ≤ m-2 by omega) _)
      apply inc
      exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (by omega))

theorem dep_paint (u : Ty) : dep (embed (paint u)) ≤ ht u := by
  induction u with
  | app k f u i =>
    cases k <;> simp only [paint,shadow,embed,dep,ht] <;> omega
  | _ => simp only [paint,embed,dep,ht] <;> omega

def budget (m H : Nat) : Nat := 5 * price m H

theorem base {m H : Nat} : 2 * H ≤ budget m H := by
  have r := square m H
  rw [Nat.pow_two] at r
  have q := Nat.mul_le_mul_left (H+2) (show 2 ≤ H+2 by omega)
  unfold budget; omega

theorem scan_bound {m H : Nat} {a u : Ty} (ha : ht a ≤ H) (hu : ht u ≤ H) (e : j ≤ m) :
    scan j c a u ≤ budget m H := by
  apply Nat.le_trans (scan_le _ _ _ _)
  have b : 2 * H ≤ budget m H := base
  have := paint_le a; have := paint_le u
  exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr ⟨by omega,cheap
    (Nat.le_trans (dep_paint a) ha) (Nat.le_trans (dep_paint u) hu) e⟩⟩

open Aperture.Pure

/-- Authored data. Specializations use the written operand and the
pre-specialization body; no request tree or emitted program is inspected. -/
def authored {Γ m a} : Deriv Γ m a → Nat
  | .var (a := t) _ => ht t
  | .lam (a := t) (u := b) d => max (ht (.arr t b)) (authored d)
  | .app (b := t) d e => max (ht t) (max (authored d) (authored e))
  | .z => 0
  | .q d => authored d
  | .gen (j := l) (a := t) d => max (ht (.all l t)) (authored d)
  | .spec (a := t) x d => max (ht x) (max (ht t) (authored d))

theorem pre {Γ t a m H} (d : Deriv Γ t a) (hj : Factor.used d ≤ m) (h : authored d ≤ H) :
    height d ≤ budget m H := by
  have b : 2 * H ≤ budget m H := base
  induction d with
  | var => rw [authored] at h; rw [height]; omega
  | z => exact Nat.zero_le _
  | lam _ i | gen _ i =>
    rw [authored] at h
    rw [height]; exact Nat.max_le.mpr ⟨by omega,i hj (by omega)⟩
  | app d e i l =>
    rw [Factor.used] at hj
    rw [authored] at h
    rw [height]
    exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr
      ⟨i (by omega) (by omega),l (by omega) (by omega)⟩⟩
  | q d i => exact i hj h
  | spec x d i =>
    rw [Factor.used] at hj
    rw [authored] at h
    rw [height]
    exact Nat.max_le.mpr ⟨scan_bound (by omega) (by omega) (by omega),
      i (by omega) (by omega)⟩

theorem total {Γ t a} (d : Deriv Γ t a) :
    height d ≤ budget (Factor.used d) (authored d) :=
  pre d (Nat.le_refl _) (Nat.le_refl _)

end Aperture.Tier.Scan.Tower
