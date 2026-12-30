import ArithmeticSemantics.Diagram.SoundMaps

/-! Consolidated total assignments and opening by correctly sorted terms. Existing declarations and proof bodies retained. -/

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


/-! Opening at an arbitrary correctly sorted term is itself a total
assignment. Composition handles later binders; in particular a fresh
numeric witness may be *any* model term and need not be a variable. -/
namespace Z3Source.Diagram.Assign
variable {s : SortTy} {u : Tm}

def pick (k : Nat) : Tm → Map
  | .num t => ⟨fun i => NumTm.subst k t (.var i), fun _ i => i⟩
  | .setVar a j => ⟨NumTm.var,fun t i =>
      if a = t then if i = k then j else if k < i then i-1 else i else i⟩

theorem num_id (x : NumTm) : num NumTm.var x = x := by
  induction x <;> simp_all [num]

theorem num_pick (k : Nat) (w x : NumTm) :
    num (pick k (.num w)).nv x = NumTm.subst k w x := by
  induction x <;> simp_all [num,pick,NumTm.subst]

theorem tm_pick (e : u.ty = s) (k : Nat) (x : Tm) :
    tm (pick k u) x = Tm.subst s k u x := by
  subst s
  cases u with
  | num w =>
    cases x with
    | num t => exact congrArg Tm.num (num_pick _ _ _)
    | setVar => simp [Tm.subst,Tm.ty,tm,pick]
  | setVar a j =>
    cases x with
    | num t => simp [tm,pick,Tm.subst,Tm.ty,num_id]
    | setVar b i =>
      by_cases h : a = b
      · subst b; simp [tm,pick,Tm.subst,Tm.ty]; repeat' first | rfl | split | contradiction
      · simp [tm,pick,Tm.subst,Tm.ty,h]

theorem up_pick (e : u.ty = s) (k : Nat) (t : SortTy) :
    up (pick k u) t = pick (under s t k) (u.lift t 0) := by
  subst s
  apply ext
  · intro i
    cases u with
    | num w =>
      cases t <;> cases i <;>
        simp [up,pick,under,Tm.ty,Tm.lift,raised,NumTm.subst] <;>
        (repeat' first | rfl | split | contradiction | (simp only [NumTm.lift,Nat.zero_le,ite_true]; congr 1; omega) | omega)
    | setVar a j =>
      by_cases e : t = .set a <;> by_cases g : t = .nat <;> cases i <;>
        simp_all [up,pick,Tm.lift,raised,NumTm.lift]
  · intro a i
    cases u with
    | num w =>
      by_cases g : t = .set a <;> cases t <;> cases i <;> simp_all [up,pick,Tm.lift,Ren.raised]
    | setVar b j =>
      by_cases h : a = b
      · subst b
        by_cases e : t = .set a
        · subst t; cases i <;> simp [up,pick,under,Tm.ty,Tm.lift,Ren.raised] <;>
            (repeat' first | rfl | split | contradiction | omega)
        · simp [up,pick,under,Tm.ty,Tm.lift,e,Ne.symm e]
      · by_cases l : t = .set b <;> by_cases g : t = .set a <;> cases i <;>
          simp_all [up,pick,Tm.lift,Ren.raised,Ne.symm h]

theorem fm_pick (e : u.ty = s) (k : Nat) (x : Fm) :
    fm (pick k u) x = x.subst s k u := by
  induction x generalizing k u with
  | eq | mem => simp only [Fm.subst,fm,tm_pick e]
  | ex a x i | all a x i =>
    simp only [Fm.subst,fm]
    rw [up_pick e,i ((Ren.lift_ty a 0 u).trans e)]
  | neg _ p => exact congrArg Fm.neg (p e _)
  | and _ _ p z | imp _ _ p z | or _ _ p z => simp only [Fm.subst,fm,p e,z e]
  | bot => rfl

theorem num_strip (x y : NumTm) : NumTm.subst 0 y (x.lift 0) = x := by
  induction x <;> simp_all [NumTm.lift,NumTm.subst]

theorem pickMaps (r : Map) (e : u.ty = s) :
    comp (pick 0 (tm r u)) (up r s) = comp r (pick 0 u) := by
  subst s
  apply ext
  · intro i
    cases u with
    | num x =>
      cases i with
      | zero => simp [comp,tm,up,pick,num,Tm.ty,raised,NumTm.subst]
      | succ i =>
        change num (pick 0 (.num (num r.nv x))).nv ((r.nv i).lift 0) = _
        rw [num_pick,num_strip]
        simp [comp,pick,NumTm.subst,num]
    | setVar => simp [comp,tm,up,pick,Tm.ty,num_id,num]
  · intro a i
    cases u with
    | num => rfl
    | setVar b j =>
      by_cases e : b = a <;> cases i <;> simp [comp,tm,pick,up,e,Tm.ty,Ren.raised]

theorem subst0 (r : Map) (e : u.ty = s) (x : Fm) :
    fm r (x.subst s 0 u) = (fm (up r s) x).subst s 0 (tm r u) := by
  rw [←fm_pick e,←fm_pick ((tm_ty r u).trans e),←fm_comp,←fm_comp,pickMaps r e]

theorem cancel (e : u.ty = s) (x : Fm) :
    (x.lift s 0).subst s 0 u = x := by
  have g : comp (pick 0 u) (bump s 0) = embed Ren.idMap := by
    subst s
    apply ext
    · intro i; cases u <;>
        simp [comp,pick,bump,embed,num,Ren.bump,Tm.ty,Ren.idMap,NumTm.subst]
    · intro t i
      cases u with
      | num => simp [comp,pick,bump,embed,Ren.bump,Tm.ty,Ren.idMap]
      | setVar b =>
        by_cases h : b = t <;> simp [comp,pick,bump,embed,Ren.bump,Tm.ty,Ren.idMap,h]
  rw [←fm_pick e,←fm_bump,←fm_comp,g,fm_embed,Ren.id_fm]

end Z3Source.Diagram.Assign

