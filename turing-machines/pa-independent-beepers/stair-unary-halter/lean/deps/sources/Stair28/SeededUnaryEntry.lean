import Stair28.TwoProtectorPositive

/-! Literal unary input entry for the separately authored 30-arm
moving halter. This module does not claim the termination of subsequent
positive battles or object-PA totality. -/
namespace Stair28.SeededUnaryEntry

open TMLib.Generic
open Geometry (LR)
open TwoProtectorReturn TwoProtectorRestart TwoProtectorCut
set_option autoImplicit false

def guardTrans (q : Q) (r : I) : Option (Arm 6 6 LR) :=
  match q.val,r.val with
  | 1,0 => some ⟨4,.left,none,false⟩
  | 1,5 => none
  | 2,0 => arm 4 .right 5
  | 5,0 => arm 4 .left 0
  | _,_ => trans6 q r

def guard : Machine 6 6 Int LR := ⟨Geometry.line,guardTrans,0,0,0⟩

/-- Actual finite input shape: the left root is blank, followed only
by n X, with blank on both exterior rays. -/
def inputAtGuard (n : Nat) : C6 := atR 0 0 [] (G::run X n)

def prepared (n : Nat) : C6 := atR 0 0 [] (G::run X n++[P,P])

/-- These are the only changed defined slots; all positive interior
comparisons and paid/unpaid actors can be reused when their reads
are independently known to avoid these four slot keys. -/
theorem guardAgrees (q : Q) (r : I)
    (h : (q.val,r.val) ≠ (1,0) ∧ (q.val,r.val) ≠ (1,5) ∧
         (q.val,r.val) ≠ (2,0) ∧ (q.val,r.val) ≠ (5,0)) :
    guardTrans q r = trans6 q r := by
  unfold guardTrans
  split <;> rename_i he1 he2 <;> first
  | rfl
  | exact False.elim (h.1 (Prod.ext he1 he2))
  | exact False.elim (h.2.1 (Prod.ext he1 he2))
  | exact False.elim (h.2.2.1 (Prod.ext he1 he2))
  | exact False.elim (h.2.2.2 (Prod.ext he1 he2))

private theorem stepG (q q' : Q) (z : Z) (w : Ink) (d : LR)
    (rule : guardTrans q (shade z.read) = arm (shade w) d q') :
    guard.step (view q z) = (view q' (z.move w d z.state),.executed false false) := by
  have tape : (view q z).write (shade w) = fun x => shade ((z.move w d z.state).cells x) := by
    funext x
    rw [Z.cells_move]
    by_cases hx : x = z.head <;> simp [Config.write,view,Z.view,hx]
  cases d <;> simp [guard,Machine.step,view,Z.cells_here,rule,arm,Z.move,Geometry.line] at *
  · exact tape
  · exact tape

/-- A native primitive unmarked/active path segment. -/
inductive Flight (M : Machine 6 6 Int LR) : C6 → Nat → C6 → Prop
  | done (c : C6) : Flight M c 0 c
  | next {a b endC : C6} {n : Nat}
      (tick : M.step a = (b,.executed false false)) (later : Flight M b n endC) :
      Flight M a (n+1) endC

namespace Flight

theorem append {M : Machine 6 6 Int LR} {a b c : C6} {m n : Nat}
    (first : Flight M a m b) (second : Flight M b n c) : Flight M a (m+n) c := by
  induction first with
  | done => simpa using second
  | next tick _ ih =>
    rw [Nat.succ_add]
    exact .next tick (ih second)

theorem exact {M : Machine 6 6 Int LR} {c endC : C6} {n : Nat} (p : Flight M c n endC) :
    M.advance n c = endC ∧
      ∀ i, i < n → (M.step (M.advance i c)).2 = .executed false false := by
  induction p with
  | done => simp [Machine.advance]
  | @next a b endC n tick tail ih =>
    constructor
    · simpa only [Machine.advance,tick] using ih.1
    · intro i hi
      cases i with
      | zero => simp only [Machine.advance,tick]
      | succ i =>
        rw [Machine.advance,tick]
        exact ih.2 i (by omega)

theorem ofPath6 {a b : C6} {n : Nat} (p : Path6 a (off n) b) : Flight target a n b := by
  have v := p.exec
  have conv (a b : C6) (n : Nat) (out : target.advance n a = b)
      (ticks : ∀ i, i < n → (target.step (target.advance i a)).2 = .executed false false) :
      Flight target a n b := by
    induction n generalizing a with
    | zero => subst b; exact .done _
    | succ n ih =>
      have head : target.step a = ((target.step a).1,.executed false false) :=
        Prod.ext rfl (ticks 0 (by omega))
      exact .next head (ih _ out (fun i hi => ticks (i+1) (by omega)))
  exact conv a b n (off_len n ▸ v.1) (fun i h => by
    have hh : i < (off n).length := by simpa using h
    simpa only [off_get n i hh] using v.2 i hh)

end Flight

private theorem goR {q p : Q} {h : Int} {l r : List Ink} {x w : Ink} {n : Nat} {out : C6}
    (armOK : guardTrans q (shade x) = arm (shade w) .right p)
    (rest : Flight guard (atR p (h+1) (w::l) r) n out) :
    Flight guard (atR q h l (x::r)) (n+1) out :=
  .next (stepG q p ⟨RESTORE,h,l,x::r⟩ w .right armOK) rest

private theorem goL {q p : Q} {h : Int} {l r : List Ink} {x w : Ink} {n : Nat} {out : C6}
    (armOK : guardTrans q (shade x) = arm (shade w) .left p)
    (rest : Flight guard (atL p (h-1) l (w::r)) n out) :
    Flight guard (atR q h l (x::r)) (n+1) out :=
  .next (stepG q p ⟨RESTORE,h,l,x::r⟩ w .left armOK) rest

private theorem pad_tail (q : Q) (h : Int) (l r : List Ink) (k : Nat) :
    atR q h l (r++run G k) = atR q h l r := by
  refine congrArg (fun f => Config.mk (some q) h f) ?_
  funext p
  change shade ((⟨RESTORE,h,l,r++run G k⟩ : Z).cells p) =
    shade ((⟨RESTORE,h,l,r⟩ : Z).cells p)
  by_cases hp : p < h <;> simp [Z.cells,hp,get_right_pad]

private theorem stripGuard (h : Int) (n : Nat) (l : List Ink) :
    Flight guard (atR 2 h l (run X n++[G,G])) n
      (atR 2 (h+n) (run O n++l) [G,G]) := by
  induction n generalizing h l with
  | zero => simpa using Flight.done (atR 2 h l [G,G])
  | succ n ih =>
    have rest := ih (h+1) (O::l)
    have step := goR (q:=2) (p:=2) (x:=X) (w:=O) rfl rest
    have eq : run O n ++ O::l = run O (n+1)++l := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun xs => xs++l) (run_snoc O n)
    rw [eq] at step
    simpa only [run_succ,List.cons_append,show h+1+(n:Int)=h+((n+1:Nat):Int) by omega] using step

/-- Exact paid seam after the new exterior delimiters were written.
Both have the same full physical tape, not just the same local marks. -/
def seamSucc (n : Nat) : C6 :=
  atR 0 (n+2) (run O n++[E,B]) [P,P]

theorem positive_guard (n : Nat) :
    Flight guard (inputAtGuard (n+1)) (n+4) (seamSucc n) := by
  have seek := stripGuard 2 n [E,B]
  have p : Flight guard (atR 2 (2+n) (run O n++[E,B]) [G,G]) 2 (seamSucc n) := by
    apply goR (q:=2) (p:=5) (x:=G) (w:=P) rfl
    apply goL (q:=5) (p:=0) (x:=G) (w:=P) rfl
    rw [atLR]
    have hh : (2:Int)+n+1-1=(n:Int)+2 := by omega
    rw [hh]
    exact .done _
  have rest := seek.append p
  have shelf := goR (q:=1) (p:=2) (h:=1) (l:=[B]) (x:=X) (w:=E) rfl rest
  have cold := goR (q:=0) (p:=1) (h:=0) (l:=[]) (x:=G) (w:=B) rfl shelf
  have hab : atR 0 0 [] (G::X::(run X n++[G,G])) = inputAtGuard (n+1) := by
    simpa only [inputAtGuard,run_succ,List.cons_append,run_zero] using
      pad_tail 0 0 [] (G::X::run X n) 2
  rw [hab] at cold
  simpa only [show n+2+1+1 = n+4 by omega] using cold

theorem positive_core (n : Nat) :
    Flight target (prepared (n+1)) (n+4) (seamSucc n) := by
  have strip := strip6 0 0 n [P] []
  have back : Path6 (atR 5 (0+0+(n:Int)+3) (P::run O n++[E,B]) [P]) [false] (seamSucc n) := by
    apply Path6.then_L (q:=5) (q':=0) (x:=P) (w:=P) rfl
    simp only [List.cons_append,atLR,show (0:Int)+0+n+3-1=(n:Int)+2 by omega]
    exact .done _
  have h := strip.append back
  have eq : off (0+n+3) ++ [false] = off (n+4) := by
    rw [show [false] = off 1 from rfl,off_sum]
    simp
  rw [eq] at h
  apply Flight.ofPath6 (n:=n+4)
  simpa only [prepared,run_succ,run_zero,List.nil_append,List.cons_append] using h

theorem positive_entry (n : Nat) (hn : 0 < n) :
    guard.advance (n+3) (inputAtGuard n) = target.advance (n+3) (prepared n) ∧
    ∀ i, i < n+3 → (guard.step (guard.advance i (inputAtGuard n))).2 =
      .executed false false := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  have a := (positive_guard k).exact
  have b := (positive_core k).exact
  exact ⟨a.1.trans b.1.symm,a.2⟩

/-- Positive entry targets h=n+1 in FETCH exactly after n+3 native
steps. This theorem also identifies the whole literal common tape. -/
theorem positiveSeam (n : Nat) (hn : 0 < n) :
    ∃ h : C6, guard.advance (n+3) (inputAtGuard n) = h ∧
      target.advance (n+3) (prepared n) = h ∧ h.head = n+1 ∧ h.state = some 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  exact ⟨seamSucc k,(positive_guard k).exact.1,(positive_core k).exact.1,
    by change (k:Int)+2 = ((k+1:Nat):Int)+1; omega,rfl⟩

/-- On empty input the second physical action is a real moving halt.
It is pretransition tick 1, not tick 2 in the zero-based event clock. -/
theorem empty_moving_halt :
    (guard.step (guard.advance 1 (inputAtGuard 0))).2 = .executed false true ∧
    (guard.advance 2 (inputAtGuard 0)).state = none ∧
    (guard.advance 2 (inputAtGuard 0)).head = 0 ∧
    (guard.advance 2 (inputAtGuard 0)).tape 1 = 4 := by
  have e : inputAtGuard 0 = atR 0 0 [] [G,G] := by
    exact (pad_tail 0 0 [] [G] 1).symm
  rw [e]
  simp only [Machine.advance]
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Exact blank-guard interpretation of the unary input on the
full signed line, with no hidden physical delimiter or scratch. -/
theorem input_tape (n : Nat) (x : Int) :
    (inputAtGuard n).tape x = (if 1 ≤ x ∧ x ≤ (n:Int) then 1 else 0) := by
  change shade ((⟨RESTORE,0,[],G::run X n⟩ : Z).cells x) = _
  unfold Z.cells
  by_cases hx : x < 0
  · have out : ¬ (1 ≤ x ∧ x ≤ (n:Int)) := by omega
    simp [hx,out,shade]
  · rw [if_neg hx]
    by_cases he : x=0
    · subst x; rfl
    · have hp : 0 < x := by omega
      rw [show (x-0).toNat = (x-1).toNat+1 by omega,get_cons_succ]
      by_cases inside : x ≤ (n:Int)
      · have ix : x.toNat-1 < n := by omega
        have cond : 1 ≤ x ∧ x ≤ (n:Int) := ⟨by omega,inside⟩
        simp [get,run,ix,cond,shade]
      · have ix : ¬ x.toNat-1 < n := by omega
        have cond : ¬ (1 ≤ x ∧ x ≤ (n:Int)) := fun h => inside h.2
        simp [get,run,ix,cond,shade]

theorem zero_blank : inputAtGuard 0 = guard.initial := by
  refine congrArg (fun f => Config.mk (some (0:Q)) (0:Int) f) ?_
  funext x
  change (inputAtGuard 0).tape x = 0
  have impossible : ¬ (1 ≤ x ∧ x ≤ (0:Int)) := by omega
  simpa only [Int.natCast_zero,if_neg impossible] using input_tape 0 x


def shiftState (q : Q) : Fin 7 := ⟨q.val+1,by have := q.isLt; omega⟩

def shiftArm (a : Arm 6 6 LR) : Arm 7 6 LR :=
  ⟨a.write,a.move,a.next.map shiftState,a.marked⟩

def wrapperTrans (q : Fin 7) (r : I) : Option (Arm 7 6 LR) :=
  if h : q.val=0 then
    if r.val = 0 ∨ r.val = 1 then some ⟨r,.left,some (shiftState 0),false⟩ else none
  else (guardTrans ⟨q.val-1,by have := q.isLt; omega⟩ r).map shiftArm

def wrapper : Machine 7 6 Int LR := ⟨Geometry.line,wrapperTrans,0,0,1⟩

def wrapperInput (n : Nat) : Config 7 6 Int :=
  ⟨some 0,1,(inputAtGuard n).tape⟩

def liftGuard (c : C6) : Config 7 6 Int :=
  ⟨c.state.map shiftState,c.head,c.tape⟩

/-- The actual first-cell entry has only unary or blank initial read.
The one shim move writes back the same physical symbol and goes left. -/
theorem wrapper_entry (n : Nat) :
    wrapper.step (wrapperInput n) = (liftGuard (inputAtGuard n),.executed false false) := by
  have moving (r : I) (h : r.val = 0 ∨ r.val = 1) :
      wrapperTrans 0 r = some ⟨r,.left,some (shiftState 0),false⟩ := by
    unfold wrapperTrans
    rw [dif_pos (show (0:Fin 7).val = 0 from rfl),if_pos h]
  have read : ((inputAtGuard n).tape 1).val = 0 ∨ ((inputAtGuard n).tape 1).val = 1 := by
    rw [input_tape]
    split <;> decide
  have write : (wrapperInput n).write ((inputAtGuard n).tape 1) = (inputAtGuard n).tape := by
    funext x
    by_cases h : x=1 <;> simp [Config.write,wrapperInput,h]
  simp only [wrapper,Machine.step,wrapperInput,liftGuard,
    moving _ read,Geometry.line]
  exact congrArg (fun tape => (Config.mk (some (shiftState 0)) (0:Int) tape,Tick.executed false false)) write

private theorem lift_slot (q : Q) (r : I) :
    wrapperTrans (shiftState q) r = (guardTrans q r).map shiftArm := by
  unfold wrapperTrans
  have nz : (shiftState q).val ≠ 0 := by simp [shiftState]
  rw [dif_neg nz]
  have same : (⟨(shiftState q).val-1,by have := (shiftState q).isLt; omega⟩ : Q) = q := by
    apply Fin.ext
    simp [shiftState]
  rw [same]

theorem wrapper_guard_step (c : C6) :
    wrapper.step (liftGuard c) = (liftGuard (guard.step c).1,(guard.step c).2) := by
  cases hs : c.state with
  | none => simp [Machine.step,liftGuard,hs]
  | some q =>
    have eq := lift_slot q (c.tape c.head)
    cases ha : guardTrans q (c.tape c.head) with
    | none => simp [wrapper,guard,Machine.step,liftGuard,hs,eq,ha]
    | some a =>
      simp [wrapper,guard,Machine.step,liftGuard,hs,eq,ha,shiftArm]
      rfl

theorem wrapper_after_entry (n fuel : Nat) :
    wrapper.advance (fuel+1) (wrapperInput n) = liftGuard (guard.advance fuel (inputAtGuard n)) := by
  rw [Machine.advance,wrapper_entry]
  change wrapper.advance fuel (liftGuard (inputAtGuard n)) = _
  generalize inputAtGuard n = c
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [Machine.advance,wrapper_guard_step]
    exact ih _

end Stair28.SeededUnaryEntry
