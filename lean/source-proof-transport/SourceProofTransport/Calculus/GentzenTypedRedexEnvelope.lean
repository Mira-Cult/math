import Std

namespace Aperture.Gentzen.TypedRedexEnvelope

inductive Ty where
  | atom
  | arr (a b : Ty)
  deriving DecidableEq

def Ty.depth : Ty → Nat
  | .atom => 0
  | .arr a b => max a.depth b.depth + 1

inductive Expr : List Ty → Ty → Type where
  | var {Γ : List Ty} {i : Nat} {a : Ty} : Γ[i]? = some a → Expr Γ a
  | inert {Γ a} (token : Nat) : Expr Γ a
  | lam {Γ a b} : Expr (a::Γ) b → Expr Γ (.arr a b)
  | app {Γ a b} : Expr Γ (.arr a b) → Expr Γ a → Expr Γ b

variable {Γ Δ : List Ty} {a b : Ty} {k : Nat}
def Ren (Γ Δ : List Ty) (r : Nat → Nat) :=
  ∀ {i : Nat} {a : Ty}, Γ[i]? = some a → Δ[r i]? = some a

def lift (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i+1

theorem Ren.lift {r : Nat → Nat} (h : Ren Γ Δ r) : Ren (a::Γ) (a::Δ) (lift r) := by
  intro i t e
  cases i with
  | zero => exact e
  | succ j => exact h (i:=j) e

def Expr.ren : {Γ Δ : List Ty} → {a : Ty} → {r : Nat → Nat} → Ren Γ Δ r →
    Expr Γ a → Expr Δ a
  | _,_,_,_,h,.var e => .var (h e)
  | _,_,_,_,_,.inert q => .inert q
  | _,_,_,_,h,.lam u => .lam (u.ren h.lift)
  | _,_,_,_,h,.app f x => .app (f.ren h) (x.ren h)

def Env (Γ Δ : List Ty) := ∀ {i : Nat} {a : Ty}, Γ[i]? = some a → Expr Δ a

def Env.lift (σ : Env Γ Δ) : Env (a::Γ) (a::Δ) := by
  intro i t h
  cases i with
  | zero => exact .var (i:=0) h
  | succ j => exact (σ (i:=j) h).ren (r:=Nat.succ) (fun e => e)

def Expr.sub : {Γ Δ : List Ty} → {a : Ty} → Env Γ Δ → Expr Γ a → Expr Δ a
  | _,_,_,σ,.var e => σ e
  | _,_,_,_,.inert q => .inert q
  | _,_,_,σ,.lam u => .lam (u.sub σ.lift)
  | _,_,_,σ,.app f x => .app (f.sub σ) (x.sub σ)

def single (x : Expr Γ a) : Env (a::Γ) Γ := by
  intro i t h
  cases i with
  | zero =>
    have e : a=t := Option.some.inj h
    exact e ▸ x
  | succ j => exact .var (i:=j) h

def Expr.headSmall (k : Nat) : Expr Γ a → Prop
  | .lam _ => a.depth < k
  | _ => True

def Expr.safe (k : Nat) : {Γ : List Ty} → {a : Ty} → Expr Γ a → Prop
  | _,_,.var _ | _,_,.inert _ => True
  | _,_,.lam u => u.safe k
  | _,_,.app f x => f.headSmall k ∧ f.safe k ∧ x.safe k

def Expr.size : {Γ : List Ty} → {a : Ty} → Expr Γ a → Nat
  | _,_,.var _ | _,_,.inert _ => 1
  | _,_,.lam u => u.size+1
  | _,_,.app f x => f.size + x.size + 1

theorem Expr.size_pos (e : Expr Γ a) : 0 < e.size := by cases e <;> simp [Expr.size]

theorem Expr.ren_headSmall {r : Nat → Nat} (h : Ren Γ Δ r) (t : Expr Γ a) :
    (t.ren h).headSmall k ↔ t.headSmall k := by cases t <;> rfl

theorem Expr.ren_safe {r : Nat → Nat} (h : Ren Γ Δ r) (t : Expr Γ a) :
    t.safe k → (t.ren h).safe k := by
  induction t generalizing Δ r with
  | var e => exact id
  | inert v => exact id
  | lam u ih => exact ih h.lift
  | app f x ih jh => exact fun w =>
    ⟨(f.ren_headSmall h).mpr w.1, ih h w.2.1, jh h w.2.2⟩

theorem Expr.ren_size {r : Nat → Nat} (h : Ren Γ Δ r) (t : Expr Γ a) :
    (t.ren h).size = t.size := by
  induction t generalizing Δ r with
  | var _ => rfl
  | inert _ => rfl
  | lam u ih => exact congrArg (·+1) (ih h.lift)
  | app f x ih jh => simp only [Expr.ren,Expr.size,ih h,jh h]

def Env.Safe (k : Nat) (σ : Env Γ Δ) :=
  ∀ {i : Nat} {a : Ty} (h : Γ[i]? = some a), (σ h).headSmall k ∧ (σ h).safe k

theorem Env.Safe.lift {σ : Env Γ Δ} (H : σ.Safe k) :
    Env.Safe k (Env.lift (a:=a) σ) := by
  intro i t h
  cases i with
  | zero => exact ⟨True.intro,True.intro⟩
  | succ j =>
    have q := H (i:=j) h
    exact ⟨((σ (i:=j) h).ren_headSmall (r:=Nat.succ) (fun e => e)).mpr q.1,
      (σ (i:=j) h).ren_safe (r:=Nat.succ) (fun e => e) q.2⟩

theorem Expr.sub_headSmall (t : Expr Γ a) {σ : Env Γ Δ} (H : σ.Safe k) :
    t.headSmall k → (t.sub σ).headSmall k := by
  cases t with
  | var h => exact fun _ => (H h).1
  | inert _ => exact id
  | lam _ => exact id
  | app _ _ => exact id

theorem Expr.sub_safe (t : Expr Γ a) {σ : Env Γ Δ} (H : σ.Safe k) :
    t.safe k → (t.sub σ).safe k := by
  induction t generalizing Δ with
  | var h => exact fun _ => (H h).2
  | inert _ => exact id
  | lam u ih =>
    exact ih H.lift
  | app f x ih jh =>
    exact fun q => ⟨f.sub_headSmall H q.1, ih H q.2.1, jh H q.2.2⟩

theorem Expr.headSmall_of_type (t : Expr Γ a) (H : a.depth<k) :
    t.headSmall k := by cases t <;> first | exact True.intro | exact H

theorem single_safe (x : Expr Γ a) (hf : x.safe k) (ht : a.depth<k) :
    Env.Safe k (single x) := by
  intro i v h
  cases i with
  | zero =>
    have e : a=v := Option.some.inj h
    cases e
    exact ⟨x.headSmall_of_type ht,hf⟩
  | succ j => exact ⟨True.intro,True.intro⟩

theorem maximal_innermost_contract (u : Expr (a::Γ) b) (x : Expr Γ a)
    (hu : u.safe (.arr a b : Ty).depth) (hx : x.safe (.arr a b : Ty).depth) :
    (u.sub (single x)).safe (.arr a b : Ty).depth ∧
    (u.sub (single x)).headSmall (.arr a b : Ty).depth := by
  have left : a.depth < (.arr a b : Ty).depth :=
    Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have result : b.depth < (.arr a b : Ty).depth :=
    Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact ⟨u.sub_safe (single_safe x hx left) hu, (u.sub (single x)).headSmall_of_type result⟩

def Env.Sized (σ : Env Γ Δ) (M : Nat) :=
  ∀ {i : Nat} {a : Ty} (h : Γ[i]? = some a), (σ h).size ≤ M

theorem Env.Sized.lift {σ : Env Γ Δ} {M : Nat} (H : σ.Sized M) (hM : 1≤M) :
    Env.Sized (Env.lift (a:=a) σ) M := by
  intro i t h
  cases i with
  | zero => exact hM
  | succ j =>
    let sh : Ren Δ (a::Δ) Nat.succ := fun e => e
    change ((σ (i:=j) h).ren sh).size ≤ M
    rw [Expr.ren_size sh]
    exact H h

theorem Expr.sub_size (t : Expr Γ a) {σ : Env Γ Δ} {M : Nat}
    (H : σ.Sized M) (hM : 1≤M) : (t.sub σ).size ≤ M*t.size := by
  induction t generalizing Δ with
  | var h => simpa only [Expr.sub,Expr.size,Nat.mul_one] using H h
  | inert _ => simpa only [Expr.sub,Expr.size,Nat.mul_one] using hM
  | lam u ih =>
    have s := ih (H.lift hM)
    simp only [Expr.sub,Expr.size,Nat.mul_add,Nat.mul_one]
    omega
  | app f x ih jh =>
    have p := ih H
    have q := jh H
    simp only [Expr.sub,Expr.size,Nat.mul_add,Nat.mul_one]
    omega

theorem single_sized (x : Expr Γ a) : Env.Sized (single x) x.size := by
  intro i t h
  cases i with
  | zero =>
    have e : a=t := Option.some.inj h
    cases e
    exact Nat.le_refl _
  | succ j => exact x.size_pos

theorem beta_size (u : Expr (a::Γ) b) (x : Expr Γ a) :
    (u.sub (single x)).size ≤ x.size*u.size :=
  Expr.sub_size u (single_sized x) x.size_pos

#print axioms maximal_innermost_contract
#print axioms beta_size

def Expr.headMark (d : Nat) : Expr Γ a → Nat
  | .lam _ => if a.depth=d then 1 else 0
  | _ => 0

def Expr.degreeCount (d : Nat) : {Γ : List Ty} → {a : Ty} → Expr Γ a → Nat
  | _,_,.var _ | _,_,.inert _ => 0
  | _,_,.lam u => u.degreeCount d
  | _,_,.app f x => f.headMark d + f.degreeCount d + x.degreeCount d

theorem Expr.zeroMark {d : Nat} (t : Expr Γ a) (h : t.headSmall d) :
    t.headMark d = 0 := by
  cases t with
  | lam u =>
    simp only [Expr.headSmall] at h
    exact ite_eq_right (Nat.ne_of_lt h)
  | _ => rfl

theorem Expr.noCount {d : Nat} (t : Expr Γ a) (h : t.safe d) :
    t.degreeCount d = 0 := by
  induction t with
  | lam u ih => exact ih h
  | app f x ih jh =>
    simp only [Expr.degreeCount, f.zeroMark h.1, ih h.2.1, jh h.2.2]
  | _ => rfl

theorem Expr.monoHead {d e : Nat} (t : Expr Γ a) (h : d ≤ e) :
    t.headSmall d → t.headSmall e := by
  cases t with
  | lam u => exact fun p => Nat.lt_of_lt_of_le p h
  | _ => exact id

theorem Expr.monoSafe {d e : Nat} (t : Expr Γ a) (h : d ≤ e) :
    t.safe d → t.safe e := by
  induction t with
  | lam _ ih => exact ih
  | app f x ih jh => exact fun p => ⟨f.monoHead h p.1,ih p.2.1,jh p.2.2⟩
  | _ => exact id

inductive Hole (Γ : List Ty) (a : Ty) : List Ty → Ty → Type where
  | here : Hole Γ a Γ a
  | lam {Δ c b} : Hole Γ a (c::Δ) b → Hole Γ a Δ (.arr c b)
  | appL {Δ c b} : Hole Γ a Δ (.arr c b) → Expr Δ c → Hole Γ a Δ b
  | appR {Δ c b} : Expr Δ (.arr c b) → Hole Γ a Δ c → Hole Γ a Δ b

def Hole.plug (x : Expr Γ a) : {Δ : List Ty} → {b : Ty} → Hole Γ a Δ b → Expr Δ b
  | _,_,.here => x
  | _,_,.lam h => .lam (h.plug x)
  | _,_,.appL h z => .app (h.plug x) z
  | _,_,.appR f h => .app f (h.plug x)

theorem Hole.headMark_same {d : Nat} (h : Hole Γ a Δ b) (x y : Expr Γ a)
    (heads : x.headMark d = y.headMark d) : (h.plug x).headMark d = (h.plug y).headMark d := by
  cases h with
  | here => exact heads
  | _ => rfl

theorem Hole.head_forward {d : Nat} (h : Hole Γ a Δ b) (x y : Expr Γ a)
    (heads : x.headSmall d → y.headSmall d) : (h.plug x).headSmall d → (h.plug y).headSmall d := by
  cases h with
  | here => exact heads
  | _ => exact id

theorem Hole.safe_forward {d : Nat} (h : Hole Γ a Δ b) (x y : Expr Γ a)
    (heads : x.headSmall d → y.headSmall d) (Y : y.safe d) :
    (h.plug x).safe d → (h.plug y).safe d := by
  induction h with
  | here => exact fun _ => Y
  | lam _ ih => exact ih
  | appL h z ih =>
    exact fun q => ⟨h.head_forward x y heads q.1,ih q.2.1,q.2.2⟩
  | appR _ _ ih =>
    exact fun q => ⟨q.1,q.2.1,ih q.2.2⟩

theorem Hole.count_balance {d : Nat} (h : Hole Γ a Δ b) (x y : Expr Γ a)
    (heads : x.headMark d = y.headMark d) :
    (h.plug x).degreeCount d + y.degreeCount d =
    (h.plug y).degreeCount d + x.degreeCount d := by
  induction h with
  | here =>
    change x.degreeCount d + y.degreeCount d = y.degreeCount d + x.degreeCount d
    omega
  | lam _ ih => exact ih
  | appL h z ih =>
    simp only [Hole.plug, Expr.degreeCount, h.headMark_same x y heads]
    omega
  | appR _ _ ih =>
    simp only [Hole.plug, Expr.degreeCount]
    omega

theorem Hole.size_balance (h : Hole Γ a Δ b) (x y : Expr Γ a) :
    (h.plug x).size + y.size = (h.plug y).size + x.size := by
  induction h with
  | here => change x.size + y.size = y.size + x.size; omega
  | lam _ ih => simp only [Hole.plug,Expr.size]; omega
  | appL _ _ ih | appR _ _ ih => simp only [Hole.plug,Expr.size]; omega

theorem Hole.included_size (h : Hole Γ a Δ b) (x : Expr Γ a) :
    x.size ≤ (h.plug x).size := by
  induction h with
  | here => exact Nat.le_refl _
  | lam _ ih => simp only [Hole.plug,Expr.size]; omega
  | appL _ _ ih | appR _ _ ih => simp only [Hole.plug,Expr.size]; omega

def betaRedex (u : Expr (a::Γ) b) (v : Expr Γ a) : Expr Γ b := .app (.lam u) v

theorem whole_maximal_step {Δ : List Ty} {c : Ty} (h : Hole Γ b Δ c)
    (u : Expr (a::Γ) b) (v : Expr Γ a)
    (hu : u.safe (.arr a b : Ty).depth) (hv : v.safe (.arr a b : Ty).depth)
    (root : (h.plug (betaRedex u v)).safe ((.arr a b : Ty).depth+1)) :
    (h.plug (u.sub (single v))).safe ((.arr a b : Ty).depth+1) ∧
    (h.plug (betaRedex u v)).degreeCount (.arr a b : Ty).depth =
      (h.plug (u.sub (single v))).degreeCount (.arr a b : Ty).depth+1 ∧
    (h.plug (u.sub (single v))).size ≤
      2*(h.plug (betaRedex u v)).size*(h.plug (betaRedex u v)).size := by
  let d := (.arr a b : Ty).depth
  let red := betaRedex u v
  let ctr := u.sub (single v)
  have low := maximal_innermost_contract u v hu hv
  have dc0 : ctr.degreeCount d = 0 := ctr.noCount low.1
  have dc1 : red.degreeCount d = 1 := by
    simp only [red,betaRedex,Expr.degreeCount,Expr.headMark,d,ite_true,u.noCount hu,v.noCount hv]
  have lift : d ≤ d+1 := Nat.le_succ _
  have heads : red.headMark d = ctr.headMark d := Eq.symm (ctr.zeroMark low.2)
  have cnt := h.count_balance red ctr heads
  have sz := h.size_balance red ctr
  have inc := h.included_size red
  have uSmall : u.size ≤ (h.plug red).size := by
    change u.size + 1 + v.size + 1 ≤ _ at inc
    omega
  have vSmall : v.size ≤ (h.plug red).size := by
    change u.size + 1 + v.size + 1 ≤ _ at inc
    omega
  have ctrSmall : ctr.size ≤ (h.plug red).size*(h.plug red).size := Nat.le_trans (beta_size u v) (Nat.mul_le_mul vSmall uSmall)
  have rootPos : 1 ≤ (h.plug red).size := (h.plug red).size_pos
  have sqInfl : (h.plug red).size ≤ (h.plug red).size * (h.plug red).size := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (h.plug red).size rootPos
  refine ⟨h.safe_forward red ctr (fun _ => ctr.monoHead lift low.2)
    (ctr.monoSafe lift low.1) root, ?_,?_⟩
  · change (h.plug red).degreeCount d = (h.plug ctr).degreeCount d + 1
    omega
  · change (h.plug ctr).size ≤ 2*(h.plug red).size*(h.plug red).size
    have q : (h.plug ctr).size ≤ (h.plug red).size + (h.plug red).size*(h.plug red).size := by
      omega
    exact Nat.le_trans q (by
      simpa only [Nat.mul_assoc,Nat.two_mul,Nat.add_mul] using Nat.add_le_add_right sqInfl
        ((h.plug red).size*(h.plug red).size))

#print axioms whole_maximal_step


theorem Expr.smallOfNoMark {d : Nat} (t : Expr Γ a) (h : t.headSmall (d+1))
    (zero : t.headMark d = 0) : t.headSmall d := by
  cases t with
  | @lam _ A B u =>
    simp only [Expr.headSmall] at h ⊢
    by_cases e : (Ty.arr A B).depth = d
    · simp only [Expr.headMark,e,ite_true] at zero
      contradiction
    · omega
  | _ => exact True.intro

theorem Expr.safeOfNoCount {d : Nat} (t : Expr Γ a) (h : t.safe (d+1))
    (zero : t.degreeCount d = 0) : t.safe d := by
  induction t with
  | lam u ih => exact ih h zero
  | app f x ih jh =>
    have z : f.headMark d + f.degreeCount d + x.degreeCount d = 0 := zero
    exact ⟨f.smallOfNoMark h.1 (by omega),ih h.2.1 (by omega),jh h.2.2 (by omega)⟩
  | _ => exact True.intro

theorem Expr.maxAt {d : Nat} (t : Expr Γ a) (h : t.safe (d+1)) (pos : 0<t.degreeCount d) :
    ∃ (F : List Ty) (A B : Ty) (q : Hole F B Γ a) (u : Expr (A::F) B) (v : Expr F A),
      (Ty.arr A B).depth = d ∧ t = q.plug (betaRedex u v) ∧ u.safe d ∧ v.safe d := by
  induction t with
  | var _ | inert _ => contradiction
  | lam u ih =>
    obtain ⟨F,A,B,q,m,v,e,eq,hu,hv⟩ := ih h pos
    exact ⟨F,A,B,.lam q,m,v,e,congrArg Expr.lam eq,hu,hv⟩
  | @app Γ a b f x ih jh =>
    by_cases l : 0<f.degreeCount d
    · obtain ⟨F,A,B,q,m,v,e,eq,hu,hv⟩ := ih h.2.1 l
      exact ⟨F,A,B,.appL q x,m,v,e,congrArg (fun z => Expr.app z x) eq,hu,hv⟩
    · by_cases r : 0<x.degreeCount d
      · obtain ⟨F,A,B,q,m,v,e,eq,hu,hv⟩ := jh h.2.2 r
        exact ⟨F,A,B,.appR f q,m,v,e,congrArg (Expr.app f) eq,hu,hv⟩
      · have z : 0 < f.headMark d := by
          change 0 < f.headMark d + f.degreeCount d + x.degreeCount d at pos
          omega
        have fx : f.degreeCount d = 0 := by omega
        have xx : x.degreeCount d = 0 := by omega
        cases f with
        | lam u =>
          have eq : (Ty.arr a b).depth = d := by
            by_cases ne : (Ty.arr a b).depth = d
            · exact ne
            · simp only [Expr.headMark,ite_eq_right ne] at z
              contradiction
          exact ⟨Γ,a,b,.here,u,x,eq,rfl,u.safeOfNoCount h.2.1 fx,x.safeOfNoCount h.2.2 xx⟩
        | _ => contradiction

inductive Beta {Γ : List Ty} {a : Ty} : Expr Γ a → Expr Γ a → Prop where
  | step {F : List Ty} {A B : Ty} (h : Hole F B Γ a)
      (u : Expr (A::F) B) (x : Expr F A) :
      Beta (h.plug (betaRedex u x)) (h.plug (u.sub (single x)))

inductive Steps {Γ : List Ty} {a : Ty} : Expr Γ a → Nat → Expr Γ a → Prop where
  | nil {t} : Steps t 0 t
  | cons {s t u n} : Beta s t → Steps t n u → Steps s (n+1) u

theorem Steps.append {s t u : Expr Γ a} {m n : Nat} (j : Steps s m t) (k' : Steps t n u) :
    Steps s (m+n) u := by
  induction j with
  | nil => simpa using k'
  | cons q _ ih => simpa only [Nat.succ_add] using Steps.cons q (ih k')

theorem Expr.count_le_size (d : Nat) (t : Expr Γ a) : t.degreeCount d ≤ t.size := by
  induction t with
  | var _ | inert _ => exact Nat.zero_le _
  | lam u ih => exact Nat.le_trans ih (Nat.le_succ _)
  | app f x ih jh =>
    have q : f.headMark d ≤ 1 := by
      cases f <;> simp [Expr.headMark]
      split <;> omega
    simp only [Expr.size,Expr.degreeCount]
    omega

def G (n : Nat) := 2*n*n
def it (f : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => f (it f n x)
def H (n : Nat) := it G n n
def envelope (d n : Nat) := it H d n

theorem it_shift (f : Nat → Nat) (n x : Nat) : it f n (f x) = it f (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem it_monotone {f : Nat → Nat} (mono : ∀ {a b}, a≤b → f a≤f b)
    (n : Nat) {x y : Nat} (h : x≤y) : it f n x ≤ it f n y := by
  induction n with
  | zero => exact h
  | succ n ih => exact mono ih

theorem it_more {f : Nat → Nat} (inflates : ∀ x, x≤f x) {m n : Nat}
    (h : m≤n) (x : Nat) : it f m x ≤ it f n x := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le h
  rw [eq]
  clear h eq
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (inflates _)

theorem Gmono {a b : Nat} (h : a≤b) : G a≤G b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h

theorem Ggrows (a : Nat) : a≤G a := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    have p := Nat.mul_le_mul_right (a+1) (show 1≤2*(a+1) by omega)
    simpa [G] using p

theorem Hmono {a b : Nat} (h : a≤b) : H a≤H b :=
  Nat.le_trans (it_monotone Gmono a h) (it_more Ggrows h b)

theorem finiteStageN (d n : Nat) (t : Expr Γ a) (h : t.safe (d+1))
    (nmark : t.degreeCount d = n) :
    ∃ u, Steps t n u ∧ u.safe d ∧ u.size≤it G n t.size := by
  induction n generalizing t with
  | zero => exact ⟨t,.nil,t.safeOfNoCount h nmark,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨F,A,B,k',v,x,eq,shape,hv,hx⟩ := t.maxAt h (by omega)
    subst t
    let new := k'.plug (v.sub (single x))
    rw [← eq] at h hv hx
    obtain ⟨safe',count,size⟩ := whole_maximal_step k' v x hv hx h
    rw [eq] at safe' count
    have nextCount : new.degreeCount d = n := by
      change (k'.plug (betaRedex v x)).degreeCount d = new.degreeCount d+1 at count
      omega
    obtain ⟨u,r,ku,small⟩ := ih new safe' nextCount
    have tail : it G n new.size ≤ it G n (G (k'.plug (betaRedex v x)).size) :=
      it_monotone Gmono n size
    refine ⟨u,.cons (.step k' v x) r,ku,Nat.le_trans small ?_⟩
    rw [← it_shift G]
    exact tail

theorem finiteDegree (d : Nat) (t : Expr Γ a) (h : t.safe (d+1)) :
    ∃ n u, Steps t n u ∧ u.safe d ∧ u.size≤H t.size := by
  obtain ⟨u,r,g,s⟩ := finiteStageN d (t.degreeCount d) t h rfl
  exact ⟨_,u,r,g,Nat.le_trans s (it_more Ggrows (t.count_le_size d) t.size)⟩

theorem normalEnvelope (d : Nat) (t : Expr Γ a) (h : t.safe (d+1)) :
    ∃ n u, Steps t n u ∧ u.safe 1 ∧ u.size≤envelope d t.size := by
  induction d generalizing t with
  | zero => exact ⟨0,t,.nil,h,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨k',u,legs,h',small⟩ := finiteDegree (d+1) t h
    obtain ⟨j,v,r,p,q⟩ := ih u h'
    have upper := it_monotone Hmono d small
    refine ⟨k'+j,v,legs.append r,p,Nat.le_trans q ?_⟩
    unfold envelope at *
    rw [← it_shift H]
    exact upper

#print axioms finiteDegree
#print axioms normalEnvelope


def Expr.maxType : {Γ : List Ty} → {a : Ty} → Expr Γ a → Nat
  | _,a,.var _ | _,a,.inert _ => a.depth
  | _,_,@Expr.lam _ A B u => max (Ty.arr A B).depth u.maxType
  | _,_,@Expr.app _ _ B f x => max B.depth (max f.maxType x.maxType)

theorem Expr.type_le_max (t : Expr Γ a) : a.depth≤t.maxType := by
  cases t with
  | var _ | inert _ => exact Nat.le_refl _
  | lam _ | app _ _ => exact Nat.le_max_left _ _

theorem Expr.safeAtMax (t : Expr Γ a) : t.safe (t.maxType+1) := by
  induction t with
  | var _ | inert _ => exact True.intro
  | lam u ih => exact u.monoSafe (Nat.succ_le_succ (Nat.le_max_right _ _)) ih
  | @app Γ A B f x ih jh =>
    have hf : f.maxType ≤ (.app f x : Expr Γ B).maxType :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hx : x.maxType ≤ (.app f x : Expr Γ B).maxType :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    exact ⟨f.headSmall_of_type (Nat.lt_succ_of_le (Nat.le_trans f.type_le_max hf)),
      f.monoSafe (Nat.succ_le_succ hf) ih,x.monoSafe (Nat.succ_le_succ hx) jh⟩

theorem normalFromTypeDepth (t : Expr Γ a) {D : Nat} (q : t.maxType≤D) :
    ∃ n u, Steps t n u ∧ u.safe 1 ∧ u.size≤envelope D t.size :=
  normalEnvelope D t (t.monoSafe (Nat.succ_le_succ q) t.safeAtMax)

#print axioms normalFromTypeDepth

end Aperture.Gentzen.TypedRedexEnvelope
