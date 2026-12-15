import ApertureDiagramSoundMaps

/-! Total assignments for interpreting arbitrary names, including
nonvariable natural terms. Positive names are always variables.
No injectivity, term normal form or syntactic equality is required. -/
namespace Z3Source.Diagram.Assign

structure Map where
  nv : Nat → NumTm
  pos : SortTy → Nat → Nat

def raised (n : Nat → NumTm) : Nat → NumTm
  | 0 => .var 0
  | j+1 => (n j).lift 0

def num (n : Nat → NumTm) : NumTm → NumTm
  | .zero => .zero
  | .var i => n i
  | .succ t => .succ (num n t)
  | .add x y => .add (num n x) (num n y)
  | .mul x y => .mul (num n x) (num n y)

def up (r : Map) (s : SortTy) : Map :=
  ⟨if s = .nat then raised r.nv else r.nv,
    fun a => if s = .set a then Ren.raised (r.pos a) else r.pos a⟩

def tm (r : Map) : Tm → Tm
  | .num x => .num (num r.nv x)
  | .setVar s i => .setVar s (r.pos s i)

def fm (r : Map) : Fm → Fm
  | .bot => .bot
  | .eq s x y => .eq s (tm r x) (tm r y)
  | .mem s x y => .mem s (tm r x) (tm r y)
  | .neg x => .neg (fm r x)
  | .imp x y => .imp (fm r x) (fm r y)
  | .and x y => .and (fm r x) (fm r y)
  | .or x y => .or (fm r x) (fm r y)
  | .all s x => .all s (fm (up r s) x)
  | .ex s x => .ex s (fm (up r s) x)

def comp (r q : Map) : Map :=
  ⟨fun i => num r.nv (q.nv i), fun s i => r.pos s (q.pos s i)⟩

def embed (r : Ren.Map) : Map :=
  ⟨fun i => .var (r .nat i),fun s => r (.set s)⟩

def bump (s : SortTy) (k : Nat) := embed (Ren.bump s k)

theorem ext {r q : Map} (dn : ∀ i, r.nv i = q.nv i)
    (dp : ∀ t i, r.pos t i = q.pos t i) : r = q := by
  cases r; cases q
  congr
  · exact funext dn
  · exact funext fun t => funext (dp t)

theorem up_comm (r : Map) (s t : SortTy) : up (up r s) t = up (up r t) s := by
  apply ext
  · intro i
    by_cases a : s = .nat <;> by_cases b : t = .nat <;> simp [up,a,b]
  · intro u i
    by_cases a : s = .set u <;> by_cases b : t = .set u <;> simp [up,a,b]

theorem num_shift (n : Nat → NumTm) (x : NumTm) :
    num (raised n) (x.lift 0) = (num n x).lift 0 := by
  induction x <;> simp_all [num,raised,NumTm.lift]

theorem num_comp (r q : Map) (x : NumTm) :
    num (comp r q).nv x = num r.nv (num q.nv x) := by
  induction x <;> simp_all [num,comp]

theorem up_comp (r q : Map) (s : SortTy) :
    up (comp r q) s = comp (up r s) (up q s) := by
  apply ext
  · intro i; cases i <;> cases s <;> simp [up,comp,raised,num_shift,num]
  · intro t i; cases i <;> by_cases e : s = .set t <;> simp [up,comp,e,Ren.raised]

theorem tm_comp (r q : Map) (x : Tm) : tm (comp r q) x = tm r (tm q x) := by
  cases x with
  | num x => exact congrArg Tm.num (num_comp r q x)
  | setVar => rfl

theorem fm_comp (r q : Map) (x : Fm) : fm (comp r q) x = fm r (fm q x) := by
  induction x generalizing r q <;> simp_all [fm,up_comp,tm_comp]

theorem up_embed (r : Ren.Map) (s : SortTy) :
    up (embed r) s = embed (Ren.up r s) := by
  apply ext
  · intro i; cases i <;> cases s <;> simp [up,embed,Ren.up,raised,NumTm.lift,Ren.raised]
  · intro t i; rfl

theorem num_embed (r : Ren.Map) (x : NumTm) :
    num (embed r).nv x = Ren.num r x := by
  induction x <;> simp_all [num,embed,Ren.num]

theorem tm_embed (r : Ren.Map) (x : Tm) : tm (embed r) x = Ren.tm r x := by
  cases x with
  | num x => exact congrArg Tm.num (num_embed r x)
  | setVar => rfl

theorem fm_embed (r : Ren.Map) (x : Fm) : fm (embed r) x = Ren.fm r x := by
  induction x generalizing r <;> simp_all [fm,Ren.fm,tm_embed,up_embed]

theorem up_bump (s t : SortTy) (k : Nat) :
    up (bump s k) t = bump s (under s t k) := by
  rw [bump,up_embed,Ren.up_bump]; rfl

theorem fm_bump (s : SortTy) (k : Nat) (x : Fm) : fm (bump s k) x = x.lift s k := by
  rw [bump,fm_embed,Ren.fm_bump]

theorem bump0 (r : Map) (s : SortTy) :
    comp (up r s) (bump s 0) = comp (bump s 0) r := by
  apply ext
  · intro i
    change num (up r s).nv (.var (Ren.bump s 0 .nat i)) =
      num (embed (Ren.bump s 0)).nv (r.nv i)
    rw [num_embed,Ren.num_bump]
    cases s <;> simp [up,num,raised,Ren.bump]
  · intro t i
    by_cases e : s = .set t <;> simp [up,comp,bump,embed,Ren.bump,Ren.raised,e]

theorem fm_lift (r : Map) (s : SortTy) (x : Fm) :
    fm (up r s) (x.lift s 0) = (fm r x).lift s 0 := by
  rw [←fm_bump,←fm_bump,←fm_comp,←fm_comp,bump0]

theorem tm_ty (r : Map) (x : Tm) : (tm r x).ty = x.ty := by cases x <;> rfl

end Z3Source.Diagram.Assign
