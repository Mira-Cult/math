import ApertureDiagramAssign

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
