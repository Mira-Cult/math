import GuardedSequent.Semantics.Translate

/-! Private unrun syntactic lemmas. No reflection by concrete decision
and no semantic interpretation. -/
namespace StockGroundTarget
open Z3Source RichGentzen

def ClosedAt (d : Nat) : E → Prop
  | .slot j => j < d
  | .p _ _ | .zero | .bot => True
  | .succ a | .neg a => ClosedAt d a
  | .add a b | .mul a b | .eq a b | .ap a b | .conj a b =>
      ClosedAt d a ∧ ClosedAt d b
  | .abs _ a | .all _ a => ClosedAt (d+1) a

theorem closedOfOK {k Γ a K} (h : OK k Γ a K) : ClosedAt Γ.length a := by
  induction h with
  | @slot Γ j s h _ => exact (List.getElem?_eq_some_iff.mp h).choose
  | p | zero | bot => trivial
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => exact ih
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh
  | conj _ _ ih jh => exact ⟨ih,jh⟩

theorem closedUp {a : E} {d : Nat} (h : ClosedAt d a) : a.up d = a := by
  induction a generalizing d with
  | slot j => simp [E.up, show j < d from h]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.up, ih (d := d) h]
  | abs _ _ ih | all _ _ ih => simp [E.up, ih (d := d+1) h]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh
  | conj _ _ ih jh => simp [E.up, ih (d := d) h.1, jh (d := d) h.2]

theorem closedPlug {a : E} {d : Nat} (h : ClosedAt d a) (w : E) :
    E.plug w d a = a := by
  induction a generalizing d with
  | slot j =>
    have hn : j < d := h
    simp [E.plug,Nat.ne_of_lt hn]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.plug, ih (d := d) h]
  | abs _ _ ih | all _ _ ih => simp [E.plug, ih (d := d+1) h]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh
  | conj _ _ ih jh => simp [E.plug, ih (d := d) h.1, jh (d := d) h.2]

theorem closedMono {d e : Nat} {a : E} (h : ClosedAt d a) (he : d ≤ e) :
    ClosedAt e a := by
  induction a generalizing d e with
  | slot j => exact Nat.lt_of_lt_of_le h he
  | p | zero | bot => trivial
  | succ _ ih | neg _ ih => exact ih (d := d) (e := e) h he
  | abs _ _ ih | all _ _ ih => exact ih (d := d+1) (e := e+1) h (Nat.succ_le_succ he)
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh
  | conj _ _ ih jh => exact ⟨ih (d := d) (e := e) h.1 he,jh (d := d) (e := e) h.2 he⟩

theorem upUp (a : E) (c d : Nat) (le : c ≤ d) :
    (a.up c).up (d+1) = (a.up d).up c := by
  induction a generalizing c d with
  | slot j =>
    by_cases h : j < c
    · simp [E.up,h,show j < d by omega,show j < d+1 by omega]
    · by_cases g : j < d
      · simp [E.up,h,g,show j+1 < d+1 by omega]
      · simp [E.up,h,g,show ¬ j+1 < d+1 by omega,show ¬ j+1 < c by omega]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.up,ih c d le]
  | abs _ _ ih | all _ _ ih => simp [E.up,ih (c+1) (d+1) (Nat.succ_le_succ le)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh
  | conj _ _ ih jh => simp [E.up,ih c d le,jh c d le]

theorem plugUp {w : E} (hw : ClosedAt 0 w) (a : E) (c d : Nat) (le : c ≤ d) :
    E.plug w (d+1) (a.up c) = (E.plug w d a).up c := by
  induction a generalizing c d with
  | slot j =>
    by_cases h : j < c
    · simp [E.up,E.plug,h,show j ≠ d by omega,show j ≠ d+1 by omega]
    · by_cases e : j = d
      · subst j
        simp [E.up,E.plug,h,closedUp (closedMono hw (Nat.zero_le c))]
      · simp [E.up,E.plug,h,e]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.up,E.plug,ih c d le]
  | abs _ _ ih | all _ _ ih =>
    simp [E.up,E.plug,ih (c+1) (d+1) (Nat.succ_le_succ le)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh
  | conj _ _ ih jh => simp [E.up,E.plug,ih c d le,jh c d le]

/-- Fixed algebra of syntactic slot actions, not a request callback. -/
structure SlotAction where
  act : Nat → E → E
  slot_lt : ∀ d j, j < d → act d (.slot j) = .slot j
  cross : ∀ d x, act (d+1) (x.up 0) = (act d x).up 0
  param : ∀ d s i, act d (.p s i) = .p s i
  zero : ∀ d, act d .zero = .zero
  bot : ∀ d, act d .bot = .bot
  succ : ∀ d x, act d (.succ x) = .succ (act d x)
  neg : ∀ d x, act d (.neg x) = .neg (act d x)
  add : ∀ d x y, act d (.add x y) = .add (act d x) (act d y)
  mul : ∀ d x y, act d (.mul x y) = .mul (act d x) (act d y)
  eq : ∀ d x y, act d (.eq x y) = .eq (act d x) (act d y)
  ap : ∀ d x y, act d (.ap x y) = .ap (act d x) (act d y)
  conj : ∀ d x y, act d (.conj x y) = .conj (act d x) (act d y)
  abs : ∀ d s x, act d (.abs s x) = .abs s (act (d+1) x)
  all : ∀ d s x, act d (.all s x) = .all s (act (d+1) x)

def upAction : SlotAction where
  act d x := x.up d
  slot_lt := by intro d j h; simp [E.up,h]
  cross := fun d x => upUp x 0 d (Nat.zero_le d)
  param := by intros; rfl
  zero := by intros; rfl
  bot := by intros; rfl
  succ := by intros; rfl
  neg := by intros; rfl
  add := by intros; rfl
  mul := by intros; rfl
  eq := by intros; rfl
  ap := by intros; rfl
  conj := by intros; rfl
  abs := by intros; rfl
  all := by intros; rfl

def plugAction (w : E) (hw : ClosedAt 0 w) : SlotAction where
  act d x := E.plug w d x
  slot_lt := by intro d j h; simp [E.plug,Nat.ne_of_lt h]
  cross := fun d x => plugUp hw x 0 d (Nat.zero_le d)
  param := by intros; rfl
  zero := by intros; rfl
  bot := by intros; rfl
  succ := by intros; rfl
  neg := by intros; rfl
  add := by intros; rfl
  mul := by intros; rfl
  eq := by intros; rfl
  ap := by intros; rfl
  conj := by intros; rfl
  abs := by intros; rfl
  all := by intros; rfl

def mapNames (M : SlotAction) (d : Nat) (ν : Names) : Names :=
  fun s i => M.act d (ν s i)

theorem slotZero (M : SlotAction) (d : Nat) : M.act (d+1) (.slot 0) = .slot 0 :=
  M.slot_lt (d+1) 0 (Nat.zero_lt_succ d)

theorem mapUp2 (M : SlotAction) (d : Nat) (q : E) :
    M.act (d+1+1) q.up2 = (M.act d q).up2 := by
  simp only [E.up2,M.cross]

theorem mapInv (M : SlotAction) (d : Nat) (w : E) :
    M.act d (E.invariant w) = E.invariant (M.act d w) := by
  have h0 := M.slot_lt (d+1+1) 0 (by omega)
  have h1 := M.slot_lt (d+1+1) 1 (by omega)
  simp only [E.invariant,M.all,E.arr,E.iff,M.neg,M.conj,M.eq,M.ap,h0,h1,mapUp2]

theorem mapInd (M : SlotAction) (d : Nat) (w : E) :
    M.act d (E.induct w) = E.induct (M.act d w) := by
  simp only [E.induct,M.conj,M.ap,M.zero,M.all,E.arr,M.neg,M.succ,M.cross,slotZero]

theorem mapNumber (M : SlotAction) (d : Nat) (x : E) :
    M.act d (E.number x) = E.number (M.act d x) := by
  simp only [E.number,M.all,E.arr,M.neg,M.conj,M.ap,M.cross,mapInv,mapInd,slotZero]

theorem mapEquality (M : SlotAction) (s : SortTy) (d : Nat) (x y : E) :
    M.act d (E.equality s x y) = E.equality s (M.act d x) (M.act d y) := by
  induction s generalizing d x y with
  | nat => simp only [E.equality,M.conj,M.eq,mapNumber]
  | set t ih =>
    have h0 := M.slot_lt (d+1+1) 0 (by omega)
    have h1 := M.slot_lt (d+1+1) 1 (by omega)
    simp only [E.equality,M.all,E.arr,E.iff,M.neg,M.conj,M.ap,ih,h0,h1,mapUp2]

theorem mapGuard (M : SlotAction) (s : SortTy) (d : Nat) (x : E) :
    M.act d (E.guard s x) = E.guard s (M.act d x) := by
  cases s <;> simp only [E.guard,mapEquality,mapNumber]

theorem mapEnter (M : SlotAction) (ν : Names) (d : Nat) (s : SortTy) :
    mapNames M (d+1) (enter ν s) = enter (mapNames M d ν) s := by
  funext t i
  by_cases h : t = s
  · subst t
    cases i with
    | zero => simpa [mapNames,enter] using slotZero M d
    | succ i => simpa [mapNames,enter] using M.cross d (ν s i)
  · simpa [mapNames,enter,h] using M.cross d (ν t i)

theorem mapNum (M : SlotAction) (ν : Names) (d : Nat) (a : NumTm) :
    M.act d (num ν a) = num (mapNames M d ν) a := by
  induction a with
  | var i => rfl
  | zero => exact M.zero d
  | succ a ih => simp only [num,M.succ,ih]
  | add a b ih jh => simp only [num,M.add,ih,jh]
  | mul a b ih jh => simp only [num,M.mul,ih,jh]

theorem mapObj (M : SlotAction) (ν : Names) (d : Nat) (a : Tm) :
    M.act d (obj ν a) = obj (mapNames M d ν) a := by
  cases a with
  | num a => exact mapNum M ν d a
  | setVar s i => rfl

theorem mapForm (M : SlotAction) (ν : Names) (d : Nat) (a : Fm) :
    M.act d (form ν a) = form (mapNames M d ν) a := by
  induction a generalizing d ν with
  | bot => exact M.bot d
  | eq s x y => simp only [form,mapEquality,mapObj]
  | mem s x y => simp only [form,M.ap,mapObj]
  | neg a ih => simp only [form,M.neg,ih]
  | imp a b ih jh => simp only [form,E.arr,M.neg,M.conj,ih,jh]
  | and a b ih jh => simp only [form,M.conj,ih,jh]
  | or a b ih jh => simp only [form,E.disj,M.neg,M.conj,ih,jh]
  | all s a ih =>
    simp only [form,M.all,E.arr,M.neg,M.conj,mapGuard,slotZero,ih,mapEnter]
  | ex s a ih =>
    simp only [form,E.ex,M.all,M.neg,M.conj,mapGuard,slotZero,ih,mapEnter]

theorem objUp (ν : Names) (d : Nat) (a : Tm) :
    (obj ν a).up d = obj (fun t i => (ν t i).up d) a :=
  mapObj upAction ν d a

theorem formUp (ν : Names) (d : Nat) (a : Fm) :
    (form ν a).up d = form (fun t i => (ν t i).up d) a :=
  mapForm upAction ν d a

theorem formPlug (ν : Names) (w : E) (hw : ClosedAt 0 w) (d : Nat) (a : Fm) :
    E.plug w d (form ν a) = form (fun t i => E.plug w d (ν t i)) a :=
  mapForm (plugAction w hw) ν d a

end StockGroundTarget
