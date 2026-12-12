import ApertureArrow

/-!
Closure proof for arbitrary backward predicates on physical states.
There is no candidate indexed by fresh sets. For a fixed guard d the
only family used here consists of d+2 finite unary formulas.
-/
namespace Aperture.Arrow
open Graded

structure Front (d : Nat) (R : S → Prop) : Prop where
  blocked : R .blocked
  done (x : V) : R (.run x [])
  next {x : V} {i : I} {k : List I} :
    (∀ a, R (step (board d) x k a i)) → R (.run x (i::k))

def Good (R : S → Prop) (i : I) (x : V) (Q : V → Prop) :=
  ∀ k : List I, (∀ y, Q y → R (.run y k)) → R (.run x (i::k))

def Ground (R : S → Prop) : V → Prop
  | .endMark => True
  | .gate f => ∀ x k, R (.run x (.ask f :: k))
  | _ => False

def Atomic (R : S → Prop) (v : V) := ∀ u, atom v = some (0,0,u) → Ground R u

def Safe (R : S → Prop) : Nat → V → Prop
  | 0, v => Atomic R v
  | h+1, v => Atomic R v ∧ ∀ x, Safe R h x → Good R (.call v) x (Safe R h)

def Pool (R : S → Prop) (d : Nat) (l : List V) := ∀ y ∈ l, Safe R d y

variable {R : S → Prop} {d s t : Nat} {v : V}

theorem checkAtom (e : Safe R s v) : Atomic R v := by
  cases s with
  | zero => exact e
  | succ => exact e.1

theorem guard (p : Front d R) (h : Nat) (r : Bool) (hs : h ≤ s) (ht : h ≤ t)
    (e : Safe R s v) : Safe R t (.guard h (.shift 0) r v) := by
  induction h generalizing s t r v with
  | zero =>
    have keep : Atomic R (.guard 0 (.shift 0) r v) :=
      fun u a => checkAtom e u ((identityAtom _ _ _ _).mp a)
    cases t with
    | zero => exact keep
    | succ => exact ⟨keep,fun _ _ _ _ => p.next fun _ => p.blocked⟩
  | succ h ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        refine ⟨fun u a => checkAtom e u ((identityAtom _ _ _ _).mp a),?_⟩
        intro x hx k post
        have a := Nat.le_of_succ_le_succ hs
        have b := Nat.le_of_succ_le_succ ht
        exact p.next fun _ => e.2 _ (ih (!r) b a hx)
          (.transport h (.shift 0) r :: k) fun y hy =>
            p.next fun _ => post _ (ih r a b hy)

theorem install (p : Front d R) (e : Safe R (d+1) v) : Safe R d (wrap d v) :=
  guard p d false (Nat.le_succ _) (Nat.le_refl _) e

theorem inspect (p : Front d R) (e : Safe R d v) : Safe R (d+1) (wrap d v) :=
  guard p d false (Nat.le_refl _) (Nat.le_succ _) e

theorem choice (p : Front d R) {l : List V} (hl : Pool R d l) (i : Nat) (k : List I)
    (post : ∀ y, Safe R d y → R (.run y k)) : R (pick l i k) := by
  unfold pick
  cases e : l[i]? with
  | none => exact p.blocked
  | some y => exact post y (hl y (List.mem_of_getElem? e))

theorem build (p : Front d R) (n : Nat) {l : List V} (hl : Pool R d l) (x : V) :
    Good R (.build n l) x (Safe R d) := by
  induction n generalizing l x with
  | zero =>
    intro k post
    exact p.next fun a => choice p hl (a%l.length) k post
  | succ n ih =>
    intro k post
    apply p.next
    intro a
    rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ (a%5=3 ∨ a%5=4) by omega with e|e|e|e
    · simp only [board,step,select,e]
      exact choice p hl (a/5%l.length) k post
    · simp only [board,step,select,e]
      apply post
      apply install p
      refine ⟨by intro u eq; contradiction,?_⟩
      intro y hy j cont
      have ext : Pool R d (y::l) := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl|h'
        · exact hy
        · exact hl _ h'
      exact p.next fun _ => ih ext y j cont
    · simp only [board,step,select,e]
      exact ih hl x (.second n l :: k) fun y hy => p.next fun _ =>
        ih hl y (.call (wrap d y) :: k) fun w hw => (inspect p hy).2 w hw k post
    · rw [breach d n a l x k e]; exact p.blocked

theorem loop (p : Front d R) (n : Nat) {x f : V} (hf : Safe R d f) (hx : Safe R d x) :
    Good R (.loop n f) x (Safe R d) := by
  induction n generalizing x with
  | zero =>
    intro k post
    exact p.next fun _ => post x hx
  | succ n ih =>
    intro k post
    exact p.next fun _ => (inspect p hf).2 x hx (.loop n f :: k) fun _ hy => ih hy k post

theorem number (p : Front d R) (n : Nat) : Safe R d (wrap d (.num n true)) := by
  apply install p
  refine ⟨by intro u eq; contradiction,?_⟩
  intro f hf k post
  apply p.next
  intro _
  apply post
  apply install p
  refine ⟨by intro u eq; contradiction,?_⟩
  intro x hx j cont
  exact p.next fun _ => loop p n hf hx j cont

theorem observe (p : Front d R) (hv : Safe R d v) (k : List I) :
    R (.run v (.observe :: k)) := by
  apply p.next
  intro _
  simp only [step,board,clock]
  cases a : atom (wrap d v) with
  | none => exact p.blocked
  | some w =>
    obtain ⟨c,i,u⟩ := w
    cases c with
    | succ => exact p.blocked
    | zero =>
      cases i with
      | succ => exact p.blocked
      | zero =>
        have h0 : Ground R u := (inspect p hv).1 u a
        cases u with
        | endMark => exact p.done _
        | gate g => exact h0 v k
        | _ => exact p.blocked

theorem dot (p : Front d R) : Safe R d (wrap d .dot) := by
  apply install p
  refine ⟨?_,?_⟩
  · intro u eq
    simp only [atom,Option.some.injEq,Prod.mk.injEq,true_and] at eq
    subst u; trivial
  · intro g hg k post
    apply p.next
    intro _
    apply post
    apply install p
    refine ⟨?_,fun _ _ _ _ => p.next fun _ => p.blocked⟩
    intro u eq
    simp only [atom,Option.some.injEq,Prod.mk.injEq,true_and] at eq
    subst u
    change Ground R (.gate g)
    intro x j
    exact p.next fun n => (inspect p hg).2 _ (number p n) (.observe :: j)
      fun _ hy => observe p hy j

theorem launch (p : Front d R) : R start := by
  have pool : Pool R d [wrap d .dot] := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact dot p
  exact p.next fun n => build p n pool .dot [.observe] fun _ hy => observe p hy []

theorem stops (d : Nat) : Stops (board d) start :=
  launch (d:=d) (R:=Stops (board d)) ⟨.blocked,.done,fun h => .next h⟩

end Aperture.Arrow
