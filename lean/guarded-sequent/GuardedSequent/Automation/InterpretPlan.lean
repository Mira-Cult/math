import ArithmeticCalculus.Embedding

/-! A declaration plan for the per-sort environment and scoped source
evaluation transport, elaborated separately over the actual semantic
operations of each named namespace. No equivalence between the carriers
is assumed. The names (Env, ins, nv, tv, ev and their original theorem
names) intentionally belong to the namespace supplied by the caller,
as in Lean's own UInt theorem declaration macros. -/
set_option hygiene false in
macro "declare_guarded_interpretation " ns:ident : command => `(
namespace $ns
open Z3Source

abbrev Env (k : Nat) := (s : S) → Nat → V k s
variable {k : Nat} {s t : S} {ρ : Env k} {u : V k s}

def ins (ρ : Env k) (s : S) (d : Nat) (v : V k s) : Env k :=
  fun t i => if e : t = s then
    if i = d then e.symm ▸ v else if d < i then ρ t (i-1) else ρ t i
  else ρ t i

@[simp] theorem ins_here (ρ : Env k) (s : S) (d : Nat) (v : V k s) :
    ins ρ s d v s d = v := by simp [ins]
@[simp] theorem ins_tail (ρ : Env k) (s : S) (i : Nat) (v : V k s) :
    ins ρ s 0 v s (i+1) = ρ s i := by simp [ins]
theorem ins_ne (ρ : Env k) (s : S) (d : Nat) (v : V k s) (t : S) (e : t ≠ s) (i : Nat) :
    ins ρ s d v t i = ρ t i := by simp [ins,e]

theorem ins_weave (ρ : Env k) (s : S) (d : Nat) (v : V k s) (t : S) (w : V k t) :
    ins (ins ρ s d v) t 0 w = ins (ins ρ t 0 w) s (under s t d) v := by
  funext a i
  by_cases b : s = t
  · subst t
    by_cases e : a = s
    · subst a; cases i <;> simp [ins,under]
      split
      · rfl
      · split <;> grind
    · simp [ins,e]
  · by_cases e : a = s
    · subst a; simp [ins,under,b]
    · by_cases f : a = t
      · subst a; simp [ins,e]
      · simp [ins,e,f]

def nv (ρ : Env k) : NumTm → V k .nat
  | .var i => ρ .nat i
  | .zero => z k
  | .succ x => su (nv ρ x)
  | .add x y => plus (nv ρ x) (nv ρ y)
  | .mul x y => times (nv ρ x) (nv ρ y)

def tv (ρ : Env k) (s : S) : Tm → V k s
  | .num x => if e : s = .nat then e.symm ▸ nv ρ x else fresh k s 0
  | .setVar t i => if s = .set t then ρ s i else fresh k s 0

def ev (ρ : Env k) : Fm → Fact k
  | .bot => Fact.bot k
  | .eq s x y => Rel s (tv ρ s x) (tv ρ s y)
  | .mem s x y => action (tv ρ (.set s) y) (tv ρ s x)
  | .neg a => (ev ρ a).dual
  | .and a b => (ev ρ a).conj (ev ρ b)
  | .or a b => (ev ρ a).disj (ev ρ b)
  | .imp a b => (ev ρ a).arr (ev ρ b)
  | .all s a => Fact.all (fun v => (Good s v).arr (ev (ins ρ s 0 v) a))
  | .ex s a => Fact.ex (fun v => (Good s v).conj (ev (ins ρ s 0 v) a))

@[simp] theorem tv_var0 (ρ : Env k) (s : S) : tv ρ s (Tm.var0 s) = ρ s 0 := by
  cases s <;> simp [tv,Tm.var0,nv]

@[simp] theorem tv_var (ρ : Env k) (s : S) (i : Nat) : tv ρ s (Tm.var s i) = ρ s i := by
  cases s <;> simp [tv,Tm.var,nv]

theorem nv_away (ρ : Env k) (s : S) (d : Nat) (v : V k s) (x : NumTm) (h : SortTy.nat ≠ s) :
    nv (ins ρ s d v) x = nv ρ x := by induction x <;> simp_all [nv,ins]

theorem nv_lift (ρ : Env k) (d : Nat) (v : V k .nat) (x : NumTm) :
    nv (ins ρ .nat d v) (x.lift d) = nv ρ x := by
  induction x with
  | var i =>
    by_cases h : d ≤ i
    · simp [NumTm.lift,h,nv,ins,show i+1 ≠ d by omega,show d < i+1 by omega]
    · simp [NumTm.lift,h,nv,ins,show i ≠ d by omega,show ¬d < i by omega]
  | _ => simp_all [NumTm.lift,nv]

theorem nv_subst (ρ : Env k) (d : Nat) (w x : NumTm) :
    nv ρ (NumTm.subst d w x) = nv (ins ρ .nat d (nv ρ w)) x := by
  induction x with
  | var i => unfold NumTm.subst; split <;> simp_all [nv,ins] <;> split <;> simp_all [nv]
  | _ => simp_all [NumTm.subst,nv]

theorem tv_lift (ρ : Env k) (s : S) (d : Nat) (v : V k s) (t : S) (x : Tm) :
    tv (ins ρ s d v) t (x.lift s d) = tv ρ t x := by
  cases x with
  | num a =>
    cases s <;> cases t <;> simp [Tm.lift,tv,nv_lift,nv_away]
  | setVar r i =>
    by_cases b : s = .set r
    · subst s
      by_cases h : d ≤ i
      · by_cases c : t = .set r
        · subst t; simp [Tm.lift,tv,h,ins,show i+1 ≠ d by omega,show d < i+1 by omega]
        · simp [Tm.lift,tv,h,c]
      · simp [Tm.lift,tv,h,ins,show i ≠ d by omega,show ¬d < i by omega]
    · by_cases h : t = .set r
      · subst t; simp [Tm.lift,tv,ins,b,Ne.symm b]
      · simp [Tm.lift,tv,b,h]

theorem tv_subst (ρ : Env k) (s : S) (d : Nat) (w : Tm) (hw : w.ty = s)
    (t : S) (x : Tm) : tv ρ t (Tm.subst s d w x) = tv (ins ρ s d (tv ρ s w)) t x := by
  subst s
  cases x with
  | num a =>
    cases w <;> cases t <;> simp [Tm.ty,Tm.subst,tv,nv_subst,nv_away]
  | setVar r i =>
    cases w with
    | num a => cases t <;> simp [Tm.ty,Tm.subst,tv,ins]
    | setVar j l =>
      by_cases h : j = r
      · subst j
        by_cases b : t = .set r
        · subst t; by_cases c : i = d <;> by_cases g : d < i <;> simp [Tm.ty,Tm.subst,tv,ins,c,g]
        · by_cases c : i = d <;> by_cases g : d < i <;> simp [Tm.ty,Tm.subst,tv,b,c,g]
      · by_cases b : t = .set r
        · subst t; simp [Tm.ty,Tm.subst,tv,ins,h,Ne.symm h]
        · simp [Tm.ty,Tm.subst,tv,h,b]

theorem ev_lift (ρ : Env k) (s : S) (d : Nat) (v : V k s) (a : Fm) :
    ev (ins ρ s d v) (a.lift s d) = ev ρ a := by
  induction a generalizing ρ d with
  | all t a ih | ex t a ih =>
    simp only [Fm.lift,ev]
    congr 1; funext w; rw [ins_weave,ih]
  | _ => simp_all [Fm.lift,ev,tv_lift]

theorem ev_subst (ρ : Env k) (s : S) (d : Nat) (w : Tm) (hw : w.ty = s)
    (a : Fm) : ev ρ (a.subst s d w) = ev (ins ρ s d (tv ρ s w)) a := by
  induction a generalizing ρ d w with
  | all t a ih | ex t a ih =>
    simp only [Fm.subst,ev]
    congr 1; funext v
    have hg : (w.lift t 0).ty = s := by
      cases w with
      | num => cases t <;> exact hw
      | setVar => simp only [Tm.lift]; split <;> exact hw
    rw [ih _ _ _ hg,tv_lift,ins_weave]
  | _ => simp_all [Fm.subst,ev,tv_subst]

end $ns
)
