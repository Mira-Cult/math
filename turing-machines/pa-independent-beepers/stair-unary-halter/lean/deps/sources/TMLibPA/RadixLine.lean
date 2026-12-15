import TMLib.Generic.Core

/-! Integer-line finite-palette arithmetic simulation. The codes are local to
the current head. Event time is exact (not a retiming). -/
namespace TMLibPA.RadixLine

open TMLib.Generic
open TMLib.Generic.Geometry
set_option autoImplicit false

def inkCode {k : Nat} (blank a : Fin k) : Nat :=
  if a = blank then 0 else a.val + 1

def readInk {k : Nat} (blank : Fin k) (d : Nat) : Option (Fin k) :=
  if d = 0 then some blank
  else if h : d - 1 < k then
    let a : Fin k := ⟨d - 1,h⟩
    if a = blank then none else some a
  else none

@[simp] theorem inkCode_blank {k : Nat} (blank : Fin k) : inkCode blank blank = 0 := by
  simp [inkCode]

theorem inkCode_lt {k : Nat} (blank a : Fin k) : inkCode blank a < k + 1 := by
  have := a.isLt
  unfold inkCode
  split <;> omega

@[simp] theorem readInk_code {k : Nat} (blank a : Fin k) : readInk blank (inkCode blank a) = some a := by
  by_cases e : a = blank
  · subst a
    simp [readInk]
  · simp [inkCode,e,readInk,a.isLt]

def stateCode {n : Nat} : Option (Fin n) → Nat
  | none => 0
  | some q => q.val + 1

def readState {n : Nat} (s : Nat) : Option (Fin n) :=
  if s = 0 then none else if h : s-1 < n then some ⟨s-1,h⟩ else none

@[simp] theorem readState_code {n : Nat} (q : Option (Fin n)) : readState (stateCode q) = q := by
  cases q with
  | none => simp [stateCode,readState]
  | some q => simp [stateCode,readState,q.isLt]

structure Row where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def push (radix digit tail : Nat) : Nat := digit + radix * tail

def atDigit (radix r : Nat) : Nat → Nat
  | 0 => r % radix
  | j+1 => atDigit radix (r/radix) j

@[simp] theorem atDigit_zero (b j : Nat) : atDigit b 0 j = 0 := by
  induction j with
  | zero => simp [atDigit]
  | succ j ih => simpa [atDigit] using ih

theorem push_mod {b d r : Nat} (h : d < b) : push b d r % b = d := by
  simp [push, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem push_div {b d r : Nat} (h : d < b) : push b d r / b = r := by
  rw [push,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]

theorem atDigit_push_zero {b d r : Nat} (h : d < b) : atDigit b (push b d r) 0 = d :=
  push_mod h

theorem atDigit_push_succ {b d r : Nat} (h : d < b) (j : Nat) :
    atDigit b (push b d r) (j+1) = atDigit b r j := by
  simp [atDigit,push_div h]

def founder {n k : Nat} (M : Machine n k Int LR) : Row :=
  ⟨stateCode (some M.start),0,0⟩

def fire {n k : Nat} (M : Machine n k Int LR) (r : Row) : Row × Tick :=
  match readState r.state with
  | none => (r,.inactive)
  | some q =>
    match (readInk M.blank (r.right % (k+1))).bind (M.transition q) with
    | none => ({r with state := 0},.missing)
    | some a =>
      let d := inkCode M.blank a.write
      let s := stateCode a.next
      let radix := k+1
      let r' : Row := match a.move with
        | .right => ⟨s,push radix d r.left,r.right/radix⟩
        | .left => ⟨s,r.left/radix,push radix (r.left % radix) (push radix d (r.right/radix))⟩
      (r',.executed a.marked a.next.isNone)

def run {n k : Nat} (M : Machine n k Int LR) : Nat → Row
  | 0 => founder M
  | t+1 => (fire M (run M t)).1

def Represents {n k : Nat} (blank : Fin k) (c : Config n k Int) (r : Row) : Prop :=
  r.state = stateCode c.state ∧
  (∀ j : Nat, atDigit (k+1) r.left j = inkCode blank (c.tape (c.head - ((j : Int)+1)))) ∧
  (∀ j : Nat, atDigit (k+1) r.right j = inkCode blank (c.tape (c.head + (j : Int))))

theorem decode_left {n k : Nat} {blank : Fin k} {c : Config n k Int} {r : Row}
    (h : Represents blank c r) (j : Nat) :
    readInk blank (atDigit (k+1) r.left j) = some (c.tape (c.head - ((j : Int)+1))) := by
  rw [h.2.1 j,readInk_code]

theorem decode_right {n k : Nat} {blank : Fin k} {c : Config n k Int} {r : Row}
    (h : Represents blank c r) (j : Nat) :
    readInk blank (atDigit (k+1) r.right j) = some (c.tape (c.head + (j : Int))) := by
  rw [h.2.2 j,readInk_code]

theorem represents_read {n k : Nat} {blank : Fin k} {c : Config n k Int} {r : Row}
    (h : Represents blank c r) :
    readInk blank (r.right % (k+1)) = some (c.tape c.head) := by
  have he := h.2.2 0
  simp only [atDigit, Int.natCast_zero, Int.add_zero] at he
  rw [he,readInk_code]

private theorem represents_left {n k : Nat} {blank : Fin k} {c : Config n k Int} {r : Row}
    (hr : Represents blank c r) (a : Arm n k LR) :
    Represents blank ⟨a.next,c.head - 1,c.write a.write⟩
      ⟨stateCode a.next, r.left/(k+1),
       push (k+1) (r.left % (k+1)) (push (k+1) (inkCode blank a.write) (r.right/(k+1)))⟩ := by
  refine ⟨rfl,?_,?_⟩
  · intro j
    change atDigit (k+1) (r.left/(k+1)) j = _
    have h := hr.2.1 (j+1)
    have e : c.head - 1 - ((j : Int)+1) = c.head - (((j+1 : Nat) : Int)+1) := by omega
    rw [show atDigit (k+1) (r.left/(k+1)) j = atDigit (k+1) r.left (j+1) from rfl,h]
    change _ = inkCode blank (c.write a.write (c.head - 1 - ((j : Int)+1)))
    rw [e]
    simp [Config.write,show c.head - ((j : Int)+1+1) ≠ c.head by omega]
  · intro j
    have hd := inkCode_lt blank a.write
    have hl : r.left % (k+1) < k+1 := Nat.mod_lt _ (by omega)
    cases j with
    | zero =>
      rw [atDigit_push_zero hl]
      have h := hr.2.1 0
      simpa [atDigit,Config.write,show c.head - 1 ≠ c.head by omega] using h
    | succ j =>
      rw [atDigit_push_succ hl]
      cases j with
      | zero => simp [atDigit_push_zero hd,Config.write,show c.head - 1 + 1 = c.head by omega]
      | succ j =>
        rw [atDigit_push_succ hd]
        have h := hr.2.2 (j+1)
        rw [show atDigit (k+1) (r.right/(k+1)) j = atDigit (k+1) r.right (j+1) from rfl,h]
        change _ = inkCode blank (c.write a.write (c.head - 1 + ((j+1+1 : Nat) : Int)))
        rw [show c.head - 1 + ((j+1+1 : Nat) : Int) = c.head + ((j+1 : Nat) : Int) by omega]
        simp [Config.write,show c.head + ((j : Int)+1) ≠ c.head by omega]

private theorem represents_right {n k : Nat} {blank : Fin k} {c : Config n k Int} {r : Row}
    (hr : Represents blank c r) (a : Arm n k LR) :
    Represents blank ⟨a.next,c.head + 1,c.write a.write⟩
      ⟨stateCode a.next, push (k+1) (inkCode blank a.write) r.left,r.right/(k+1)⟩ := by
  refine ⟨rfl,?_,?_⟩
  · intro j
    have hd := inkCode_lt blank a.write
    cases j with
    | zero => simp [atDigit_push_zero hd,Config.write,show c.head + 1 - 1 = c.head by omega]
    | succ j =>
      rw [atDigit_push_succ hd,hr.2.1 j]
      change _ = inkCode blank (c.write a.write (c.head + 1 - (((j+1 : Nat) : Int)+1)))
      rw [show c.head + 1 - (((j+1 : Nat) : Int)+1) = c.head - ((j : Int)+1) by omega]
      simp [Config.write,show c.head - ((j : Int)+1) ≠ c.head by omega]
  · intro j
    rw [show atDigit (k+1) (r.right/(k+1)) j = atDigit (k+1) r.right (j+1) from rfl,hr.2.2 (j+1)]
    change _ = inkCode blank (c.write a.write (c.head + 1 + (j : Int)))
    rw [show c.head + 1 + (j : Int) = c.head + ((j+1 : Nat) : Int) by omega]
    simp [Config.write,show c.head + ((j : Int)+1) ≠ c.head by omega]

theorem fire_exact {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    {c : Config n k Int} {r : Row} (h : Represents M.blank c r) :
    Represents M.blank (M.step c).1 (fire M r).1 ∧ (fire M r).2 = (M.step c).2 := by
  have hd := represents_read h
  have hs := h.1
  unfold fire
  rw [hs,readState_code]
  cases e : c.state with
  | none => exact ⟨by simpa [Machine.step,e] using h, by simp [Machine.step,e]⟩
  | some q =>
    rw [hd]
    cases a : M.transition q (c.tape c.head) with
    | none => exact ⟨by simpa [Machine.step,e,a,Represents,stateCode] using h.2, by simp [Machine.step,e,a]⟩
    | some act =>
      cases m : act.move with
      | left =>
        exact ⟨by simpa [Machine.step,e,a,geom,Geometry.line,m] using represents_left h act,
          by simp [Machine.step,e,a,m]⟩
      | right =>
        exact ⟨by simpa [Machine.step,e,a,geom,Geometry.line,m] using represents_right h act,
          by simp [Machine.step,e,a,m]⟩

theorem run_represents {n k : Nat} (M : Machine n k Int LR)
    (geom : M.geometry = Geometry.line) (t : Nat) :
    Represents M.blank (M.run t) (run M t) := by
  induction t with
  | zero => simp [Machine.run, Machine.advance, Machine.initial,run,founder,Represents]
  | succ t ih =>
    rw [Machine.run,Machine.advance_succ_end,← Machine.run, run]
    exact (fire_exact M geom ih).1

theorem run_tick {n k : Nat} (M : Machine n k Int LR)
    (geom : M.geometry = Geometry.line) (t : Nat) :
    (fire M (run M t)).2 = (M.step (M.run t)).2 :=
  (fire_exact M geom (run_represents M geom t)).2

end TMLibPA.RadixLine
