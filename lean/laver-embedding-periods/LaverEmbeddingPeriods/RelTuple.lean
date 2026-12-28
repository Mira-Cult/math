import LaverEmbeddingPeriods.RelSyntax

/-! Arbitrary finite tuples are right-nested pairs with a resident
terminal. Projecting a used slot recovers its value exactly. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {A B t x : V}
    {F : V → V} {σ : Nat → V} {n : Nat}

def Pack (m : Rel V) (d : V → V → V) (A : V) : Nat → (Nat → V) → V → Prop
  | 0,_,t => m t A
  | n+1,σ,t => m t A ∧ m (σ 0) A ∧
      ∃ r, t=pair d (σ 0) r ∧ Pack m d A n (fun i => σ (i+1)) r

theorem Pack.resident (h : Pack m d A n σ t) : m t A := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Pack.cons (pa : Paired m d A) (xa : m x A) (h : Pack m d A n σ t) :
    Pack m d A (n+1) (push x σ) (pair d x t) :=
  ⟨pa _ _ xa h.resident,xa,t,rfl,h⟩

theorem pack_exists (pa : Paired m d A) (valid : ∀ i, m (σ i) A) (n : Nat) :
    ∃ t, Pack m d A n σ t := by
  induction n generalizing σ with
  | zero => exact ⟨_,valid 0⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih (σ:=fun i => σ (i+1)) (fun _ => valid _)
    exact ⟨_,pa _ _ (valid 0) h.resident,valid 0,r,rfl,h⟩

theorem Pack.map (h : Pack m d A n σ t) (dbl : Double m d) (pa : Paired m d A)
    (maps : ∀ x, m x A → m (F x) B) (com : Commutes m d A B F) :
    Pack m d B n (fun i => F (σ i)) (F t) := by
  induction n generalizing σ t with
  | zero => exact maps _ h.resident
  | succ n ih =>
    obtain ⟨ta,a,r,rfl,rest⟩ := h
    exact ⟨maps _ ta,maps _ a,F r,com.pair_map dbl pa a rest.resident,ih rest⟩

def slot : Nat → Expr
  | 0 => .base .fst
  | i+1 => .node .comp (.base .snd) (slot i)

theorem Pack.get (h : Pack m d A n σ t) (dbl : Double m d) (i : Nat) (hi : i<n) (y : V) :
    eval m d A (slot i) t y ↔ y=σ i := by
  induction n generalizing σ i t with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,a,r,rfl,rest⟩ := h
    cases i with
    | zero =>
      constructor
      · rintro ⟨z,_,eq⟩
        exact (pair_inj dbl eq).1.symm
      · rintro rfl
        exact ⟨r,rest.resident,rfl⟩
    | succ i =>
      constructor
      · rintro ⟨w,_,⟨z,_,eq⟩,here⟩
        have ww := (pair_inj dbl eq).2
        subst w
        exact (ih rest i (by omega)).mp here
      · intro yv
        exact ⟨r,rest.resident,⟨_,a,rfl⟩,(ih rest i (by omega)).mpr yv⟩

def compareAt (p : Leaf) (i j : Nat) : Expr :=
  .node .comp (slot i)
    (.node .comp (.base p) (.node .swap (slot j) (slot j)))

theorem compare_code (h : Pack m d A n σ t) (dbl : Double m d)
    (valid : ∀ i, m (σ i) A) (i j : Nat) (hi : i<n) (hj : j<n) (p : Leaf) :
    eval m d A (compareAt p i j) t t ↔ atom m d A p (σ i) (σ j) := by
  constructor
  · rintro ⟨x,_,u,y,_,e,v⟩
    have a := (h.get dbl i hi x).mp u
    have b := (h.get dbl j hj y).mp v
    exact a ▸ b ▸ e
  · intro h₀
    exact ⟨_,valid i,(h.get dbl i hi _).mpr rfl,_,valid j,h₀,(h.get dbl j hj _).mpr rfl⟩

#print axioms Pack.map
#print axioms Pack.get
#print axioms compare_code

def someOver (p : Expr) : Expr :=
  .node .comp (.node .swap (.base .snd) (.base .snd))
    (.node .comp (.node .and (.base .eq) p) (.base .snd))

def negate (p : Expr) : Expr := .node .imp p (.base .mem)

theorem someOver_code (pa : Paired m d A) (ta : m t A) (p : Expr) :
    eval m d A (someOver p) t t ↔
      ∃ x, m x A ∧ eval m d A p (pair d x t) (pair d x t) := by
  constructor
  · rintro ⟨z,_,⟨x,xa,eq⟩,z',_,⟨zz,hp⟩,_⟩
    change z=z' at zz
    subst z'
    exact ⟨x,xa,eq ▸ hp⟩
  · rintro ⟨x,xa,hp⟩
    have y := pa _ _ xa ta
    exact ⟨_,y,⟨x,xa,rfl⟩,_,y,⟨rfl,hp⟩,⟨x,xa,rfl⟩⟩

theorem negate_code (wf : WellFounded m) (p : Expr) :
    eval m d A (negate p) t t ↔ ¬ eval m d A p t t :=
  ⟨fun h q => no_self wf t (h q),fun h q => False.elim (h q)⟩

def compile : Form → Expr
  | .mem i j => compareAt .mem i j
  | .eq i j => compareAt .eq i j
  | .and a b => .node .and (compile a) (compile b)
  | .imp a b => .node .imp (compile a) (compile b)
  | .bi a b => .node .and (.node .imp (compile a) (compile b))
                              (.node .imp (compile b) (compile a))
  | .or a b => .node .imp (negate (compile a)) (compile b)
  | .ex a => someOver (compile a)
  | .all a => negate (someOver (negate (compile a)))

theorem compile_code (wf : WellFounded m) (dbl : Double m d)
    (pa : Paired m d A) (valid : ∀ i, m (σ i) A)
    (p : Form) (h : Pack m d A n σ t) (bound : arity p ≤ n) :
    eval m d A (compile p) t t ↔ Sat m A σ p := by
  induction p generalizing n σ t with
  | mem i j | eq i j =>
    simp only [arity] at bound
    exact compare_code h dbl valid i j (by omega) (by omega) _
  | and a b ih jh | imp a b ih jh | bi a b ih jh | or a b ih jh =>
    simp only [arity] at bound
    have l := ih valid h (by omega)
    have r := jh valid h (by omega)
    first
    | exact and_congr l r
    | exact imp_congr l r
    | change ((_ → _) ∧ (_ → _)) ↔ (_ ↔ _)
      exact ⟨fun s => ⟨fun x => r.mp (s.1 (l.mpr x)),fun x => l.mp (s.2 (r.mpr x))⟩,
        fun s => ⟨fun x => r.mpr (s.mp (l.mp x)),fun x => l.mpr (s.mpr (r.mp x))⟩⟩
    | change (eval m d A (negate (compile a)) t t → eval m d A (compile b) t t) ↔
        Sat m A σ a ∨ Sat m A σ b
      rw [negate_code wf,l,r]
      exact ⟨fun h => Classical.or_iff_not_imp_left.mpr h,
        fun h => h.resolve_left⟩
  | ex p ih | all p ih =>
    have body (x : V) (xa : m x A) :
        eval m d A (compile p) (pair d x t) (pair d x t) ↔ Sat m A (push x σ) p := by
      have ok (i : Nat) : m (push x σ i) A := by
        cases i with
        | zero => exact xa
        | succ j => exact valid j
      exact ih ok (h.cons pa xa) (Nat.le_succ_of_le bound)
    first
    | change eval m d A (someOver (compile p)) t t ↔ _
      rw [someOver_code pa h.resident]
      exact ⟨fun ⟨x,xa,e⟩ => ⟨x,xa,(body x xa).mp e⟩,
        fun ⟨x,xa,e⟩ => ⟨x,xa,(body x xa).mpr e⟩⟩
    | change eval m d A (negate (someOver (negate (compile p)))) t t ↔ _
      rw [negate_code wf,someOver_code pa h.resident]
      constructor
      · intro none x xa
        apply Classical.byContradiction
        intro bad
        exact none ⟨x,xa,(negate_code wf _).mpr (fun hit => bad ((body x xa).mp hit))⟩
      · rintro every ⟨x,xa,n⟩
        exact (negate_code wf _).mp n ((body x xa).mpr (every x xa))

theorem Commutes.elementary (h : Commutes m d A B F) (wf : WellFounded m)
    (dbl : Double m d) (pa : Paired m d A) (pb : Paired m d B)
    (maps : ∀ x, m x A → m (F x) B) : Elementary m A B F := by
  refine ⟨maps,fun p σ valid => ?_⟩
  obtain ⟨t,w⟩ := pack_exists pa valid (arity p)
  have left := compile_code wf dbl pa valid p w (Nat.le_refl _)
  have right := compile_code wf dbl pb (σ:=fun i => F (σ i))
    (fun i => maps _ (valid i)) p (w.map dbl pa maps h) (Nat.le_refl _)
  exact left.symm.trans ((h (compile p) t t w.resident w.resident).trans right)

#print axioms compile_code
#print axioms Commutes.elementary

end LaverCopy.Traces.Binary
