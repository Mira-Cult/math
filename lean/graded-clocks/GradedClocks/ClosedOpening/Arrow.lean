import GradedClocks.Internal.ApertureGraded

/-! Closed-interface restriction: Arrow. -/


/-!
A first-order restriction of Graded.step. The positive Build menu is the
only change. The forbidden digits are consumed; they are not skipped.
-/
namespace Aperture.Arrow
open Graded

abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev S := State Nat Nat

def select : Nat → Nat → Nat → Action Nat Nat
  | 0, l, a => .pick (a % l)
  | n+1, l, a => match a % 5 with
    | 0 => .pick (a / 5 % l)
    | 1 => .bind n
    | 2 => .feed n n
    | _ => .pick l

def board (d : Nat) : Rules Nat Nat :=
  { clock 0 d with select := select }

theorem miss (l : List V) (k : List I) : pick l l.length k = .blocked := by
  simp [pick]

theorem breach (d n a : Nat) (l : List V) (x : V) (k : List I)
    (e : a % 5 = 3 ∨ a % 5 = 4) :
    step (board d) x k a (.build (n+1) l) = .blocked := by
  rcases e with e|e <;> simp [board,step,select,e,miss]

theorem same (d a : Nat) (x : V) (k : List I) (i : I) :
    step (board d) x k a i = step (clock 0 d) x k a i ∨
    step (board d) x k a i = .blocked := by
  cases i <;> try exact Or.inl rfl
  case loop n f => cases n <;> exact Or.inl rfl
  case build n l =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ (a%5=3 ∨ a%5=4) by omega with e|e|e|e
      · left; simp [board,step,select,clock,e]
      · left; simp [board,step,select,clock,e]
      · left; simp [board,step,select,clock,e]
      · exact Or.inr (breach d n a l x k e)

/-- A last failing digit is legal; a further digit is not. -/
def play (R : Rules Nat Nat) : S → List Nat → Option S
  | s, [] => some s
  | .run x (i::k), a::w => play R (step R x k a i) w
  | _, _::_ => none

theorem shadow (d : Nat) (s t : S) (w : List Nat)
    (e : play (board d) s w = some t) :
    ∃ t', play (clock 0 d) s w = some t' ∧ (t = t' ∨ t = .blocked) := by
  induction w generalizing s with
  | nil => exact ⟨t,e,Or.inl rfl⟩
  | cons a w ih =>
    cases s with
    | blocked => contradiction
    | run x k =>
      cases k with
      | nil => contradiction
      | cons i k =>
        rw [play] at e ⊢
        rcases same d a x k i with r|r
        · rw [r] at e; exact ih _ e
        · rw [r] at e
          cases w with
          | nil => exact ⟨_,rfl,Or.inr (Option.some.inj e).symm⟩
          | cons => contradiction

/-! The following invariant excludes opening and wire operations, nontrivial
shifts, and hidden unused operator constructors, including inside old pools. -/
inductive Clean : V → Prop where
  | dot : Clean .dot
  | tag {f} : Clean f → Clean (.tag 0 0 (.gate f))
  | clos {n l} : (∀ y ∈ l, Clean y) → Clean (.clos n l)
  | num {n} : Clean (.num n true)
  | iter {n f} : Clean f → Clean (.iter n f)
  | guard {h r f} : Clean f → Clean (.guard h (.shift 0) r f)

inductive Plain : I → Prop where
  | launch : Plain .launch
  | build {n l} : (∀ y ∈ l, Clean y) → Plain (.build n l)
  | second {n l} : (∀ y ∈ l, Clean y) → Plain (.second n l)
  | call {f} : Clean f → Plain (.call f)
  | transport {h r} : Plain (.transport h (.shift 0) r)
  | loop {n f} : Clean f → Plain (.loop n f)
  | observe : Plain .observe
  | ask {f} : Clean f → Plain (.ask f)

def Stack (k : List I) := ∀ i ∈ k, Plain i

def OnBoard : S → Prop
  | .blocked => True
  | .run x k => Clean x ∧ Stack k

theorem initial : OnBoard start :=
  ⟨.dot,by intro i hi; obtain rfl := List.mem_singleton.mp hi; exact .launch⟩

theorem Stack.push {i k} (hi : Plain i) (hk : Stack k) : Stack (i::k) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|v
  · exact hi
  · exact hk j v

theorem identityAtom (h : Nat) (r : Bool) (f u : V) :
    atom (.guard h (.shift 0) r f) = some (0,0,u) ↔ atom f = some (0,0,u) := by
  cases a : atom f with
  | none => simp [atom,a]
  | some w =>
    obtain ⟨c,i,v⟩ := w
    cases c <;> cases r <;> simp [atom,a,Link.get]

theorem gate_clean {x f : V} (hx : Clean x) (e : atom x = some (0,0,.gate f)) :
    Clean f := by
  induction hx with
  | dot | clos | num | iter => simp [atom] at e
  | tag h => simp [atom] at e; subst f; exact h
  | guard h ih => exact ih ((identityAtom _ _ _ _).mp e)

theorem pick_clean {l : List V} (hl : ∀ y ∈ l, Clean y) (i : Nat)
    {k : List I} (hk : Stack k) : OnBoard (pick l i k) := by
  unfold pick
  cases e : l[i]? with
  | none => trivial
  | some y => exact ⟨hl y (List.mem_of_getElem? e),hk⟩

theorem stays (d a : Nat) {x k i} (hx : Clean x) (hk : Stack k) (hi : Plain i) :
    OnBoard (step (board d) x k a i) := by
  cases hi with
  | launch =>
    exact ⟨hx,Stack.push (.build (by
      intro y h; obtain rfl := List.mem_singleton.mp h; exact .guard .dot))
      (Stack.push .observe hk)⟩
  | @build n l hl =>
    cases n with
    | zero => exact pick_clean hl _ hk
    | succ n =>
      rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ (a%5=3 ∨ a%5=4) by omega with e|e|e|e
      · simp only [step,board,select,e]; exact pick_clean hl _ hk
      · simp only [step,board,select,e]; exact ⟨.guard (.clos hl),hk⟩
      · simp only [step,board,select,e]; exact ⟨hx,Stack.push (.build hl) (Stack.push (.second hl) hk)⟩
      · rw [breach d n a l x k e]; trivial
  | second hl =>
    exact ⟨hx,Stack.push (.build hl) (Stack.push (.call (.guard hx)) hk)⟩
  | call hf =>
    cases hf with
    | dot => exact ⟨.guard (.tag hx),hk⟩
    | tag => trivial
    | clos hl =>
      exact ⟨hx,Stack.push (.build (by
        intro y hy; rcases List.mem_cons.mp hy with rfl|e
        · exact hx
        · exact hl _ e)) hk⟩
    | num => exact ⟨.guard (.iter hx),hk⟩
    | iter hy => exact ⟨hx,Stack.push (.loop hy) hk⟩
    | @guard h r f hy =>
      cases h with
      | zero => trivial
      | succ => exact ⟨.guard hx,Stack.push (.call hy) (Stack.push .transport hk)⟩
  | transport => exact ⟨.guard hx,hk⟩
  | @loop n f hf =>
    cases n with
    | zero => exact ⟨hx,hk⟩
    | succ => exact ⟨hx,Stack.push (.call (.guard hf)) (Stack.push (.loop hf) hk)⟩
  | observe =>
    simp only [step,board,clock]
    cases e : atom (wrap d x) with
    | none => trivial
    | some v =>
      obtain ⟨c,j,u⟩ := v
      cases c with
      | succ => trivial
      | zero =>
        cases j with
        | succ => trivial
        | zero =>
          cases u with
          | endMark => exact ⟨hx,by simp [Stack]⟩
          | gate f => exact ⟨hx,Stack.push (.ask (gate_clean (.guard hx) e)) hk⟩
          | _ => trivial
  | ask hf => exact ⟨.guard .num,Stack.push (.call (.guard hf)) (Stack.push .observe hk)⟩

theorem legal (d : Nat) (s t : S) (w : List Nat) (h : OnBoard s)
    (e : play (board d) s w = some t) : OnBoard t := by
  induction w generalizing s with
  | nil => obtain rfl := Option.some.inj e; exact h
  | cons a w ih =>
    cases s with
    | blocked => contradiction
    | run x k =>
      cases k with
      | nil => contradiction
      | cons i k =>
        obtain ⟨hx,hk⟩ := h
        exact ih _ (stays d a hx (fun j hj => hk j (List.mem_cons_of_mem _ hj))
          (hk i (List.mem_cons_self ..))) e

theorem reachable (d : Nat) (t : S) (w : List Nat)
    (e : play (board d) start w = some t) : OnBoard t :=
  legal d start t w initial e

end Aperture.Arrow
