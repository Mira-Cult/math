import ClockNumericErase
set_option autoImplicit false
namespace NativeQuery.ClockSmallInvariant
open Aperture.Graded NativeQuery.ClockNumericErase
abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev S := State Nat Nat

-- c is the minimum depth of the guards still owed to the current box.
-- A numerical chain needs a guard of depth ≤1, an iterator a depth-zero guard.
-- Non-guard constructors reset this external resource for each hidden payload.
inductive Clean (d : Nat) : Nat → V → Prop
 | dot (c) : Clean d c .dot
 | endMark (c) : Clean d c .endMark
 | gate (c) {h : Nat} {m : Link} {r : Bool} {x : V} (hh : h<d) (hx : Clean d h x) :
     Clean d c (.gate (.guard h m r x))
 | tag (c) {b i : Nat} {x : V} (hx : Clean d (d+1) x) : Clean d c (.tag b i x)
 | clos (c) {p : Nat} {l : List V} (hl : ∀ y∈l,Clean d (d+1) y) : Clean d c (.clos p l)
 | arr (c) {u v z : Nat} {r : Bool} {x : V} (hx : Clean d (d+1) x) : Clean d c (.arr u v z r x)
 | pair (c) {u z : Nat} {r : Bool} {x : V} (hx : Clean d (d+1) x) : Clean d c (.pair u z r x)
 | num (c n : Nat) (b : Bool) (hc : c≤1) : Clean d c (.num n b)
 | iter (c n : Nat) {f : V} (hc : c=0) (hf : Clean d (d+1) f) : Clean d c (.iter n f)
 | guard (c) {h : Nat} {m : Link} {r : Bool} {x : V} (hh : h≤d) (hx : Clean d (min c h) x) :
     Clean d c (.guard h m r x)

abbrev GoodBox (d : Nat) (x : V) := Clean d (d+1) x

theorem weaken {d c k : Nat} {x : V} (h : Clean d c x) (he : k≤c) : Clean d k x := by
  induction h generalizing k with
  | dot => exact .dot _
  | endMark => exact .endMark _
  | gate c hh hx _ => exact .gate _ hh hx
  | tag c hx _ => exact .tag _ hx
  | clos c hl _ => exact .clos _ hl
  | arr c hx _ => exact .arr _ hx
  | pair c hx _ => exact .pair _ hx
  | num c n b hc => exact .num _ _ _ (he.trans hc)
  | iter c n hc hf _ => exact .iter _ _ (by omega) hf
  | guard c hh hx ih => exact .guard _ hh (ih (by omega))

theorem goodGuard {d h : Nat} {m : Link} {r : Bool} {x : V}
    (hh : h≤d) (hx : GoodBox d x) : GoodBox d (.guard h m r x) :=
  .guard _ hh (weaken hx (Nat.min_le_left _ _))

theorem goodWrap {d : Nat} {x : V} (hx : GoodBox d x) : GoodBox d (wrap d x) :=
  goodGuard (Nat.le_refl _) hx

theorem atomClean {d c : Nat} {x : V} (h : Clean d c x) (b i : Nat) (u : V)
    (e : atom x = some (b,i,u)) : GoodBox d u := by
  induction h generalizing b i u with
  | dot =>
    simp [atom] at e
    obtain ⟨rfl,rfl,rfl⟩:=e
    exact .endMark _
  | tag _ hx _ =>
    simp [atom] at e
    obtain ⟨rfl,rfl,rfl⟩:=e
    exact hx
  | @guard c h m r x hh hx ih =>
    simp only [atom] at e
    cases ha : atom x with
    | none => simp [ha] at e
    | some z =>
      obtain ⟨bb,j,w⟩:=z
      cases hg : m.get r bb j with
      | none => simp [ha,hg] at e
      | some q =>
        simp [ha,hg] at e
        obtain ⟨_,rfl,rfl,rfl⟩:=e
        exact ih _ _ _ ha
  | _ => contradiction

def retCredit (d : Nat) : List I → Nat
 | .transport h _ _::k => min h (retCredit d k)
 | _ => d+1
def callCredit (d : Nat) : List I → Nat
 | .transport h _ _::k => min (h+1) (callCredit d k)
 | _ => d+1

theorem retCreditLe (d : Nat) (k : List I) : retCredit d k≤d+1 := by
  induction k with
  | nil => rfl
  | cons o k ih => cases o <;> simp [retCredit]; exact Or.inr ih

theorem callCreditLe (d : Nat) (k : List I) : callCredit d k≤d+1 := by
  induction k with
  | nil => rfl
  | cons o k ih => cases o <;> simp [callCredit]; exact Or.inr ih

theorem callCreditPos (d : Nat) (k : List I) : 0<callCredit d k := by
  induction k with
  | nil => simp [callCredit]
  | cons o k ih => cases o <;> simp [callCredit,ih]

theorem callCreditSmall (d : Nat) (k : List I) (hd : 1≤d)
    (h : callCredit d k≤1) : retCredit d k=0 := by
  induction k with
  | nil => simp [callCredit] at h; omega
  | cons o k ih =>
    cases o <;> simp [callCredit,retCredit] at *
    all_goals omega

inductive OpGood (d : Nat) : I → Prop
 | build {p : Nat} {l : List V} (hl : ∀ y∈l,GoodBox d y) : OpGood d (.build p l)
 | second {p : Nat} {l : List V} (hl : ∀ y∈l,GoodBox d y) : OpGood d (.second p l)
 | call {f : V} (hf : GoodBox d f) (nd : f≠.dot) : OpGood d (.call f)
 | opening : OpGood d .opening
 | unseal : OpGood d .unseal
 | transport {h : Nat} {m : Link} {r : Bool} (hh : h≤d) : OpGood d (.transport h m r)
 | wire {w z : Nat} {r : Bool} : OpGood d (.wire w z r)
 | observe : OpGood d .observe
 | ask {f : V} (hf : GoodBox d (.gate f)) : OpGood d (.ask f)

def StackGood (d : Nat) (k : List I) : Prop := ∀ o∈k, OpGood d o
theorem stackCons {d : Nat} {o : I} {k : List I} (h : OpGood d o) (hk : StackGood d k) :
    StackGood d (o::k) := by intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact h; exact hk _ hz

def DotReady (d : Nat) (x f : V) : Prop :=
  f=.dot → ∃ h m r y, x=.guard h m r y ∧ h<d

inductive StateGood (d : Nat) : S → Prop
 | blocked : StateGood d .blocked
 | run {x : V} {k : List I} (hx : Clean d (retCredit d k) x) (hk : StackGood d k) :
     StateGood d (.run x k)
 | call {x f : V} {k : List I} (hx : GoodBox d x) (hf : Clean d (callCredit d k) f)
     (dot : DotReady d x f) (hk : StackGood d k) :
     StateGood d (.run x (.call f::k))
 | openTop {x : V} {k : List I} (hx : Clean d (callCredit d k) x) (hk : StackGood d k) :
     StateGood d (.run x (.opening::k))
 -- first and second private steps of ask, before a fresh numeral acquires guard protection.
 | askFirst {f : V} {k : List I} (n : Nat) (hf : GoodBox d (.gate f)) (hk : StackGood d k) :
     StateGood d (.run (wrap d (.num n true)) (.call (wrap d f)::.observe::k))
 | askSecond {f : V} {k : List I} (n : Nat) (hf : GoodBox d (.gate f)) (hk : StackGood d k) :
     StateGood d (.run (.guard (d-1) (.shift 0) true (wrap d (.num n true)))
         (.call f::.transport (d-1) (.shift 0) false::.observe::k))

theorem normal {d : Nat} {x : V} {k : List I} (hx : GoodBox d x) (hk : StackGood d k) :
    StateGood d (.run x k) := .run (weaken hx (retCreditLe d k)) hk

theorem pickGood {d : Nat} {l : List V} (hl : ∀ y∈l,GoodBox d y) (i : Nat) (k : List I) (hk : StackGood d k) :
    StateGood d (pick l i k) := by
  unfold pick
  cases e:l[i]? with
  | none => exact .blocked
  | some y => exact normal (hl y (List.mem_of_getElem? e)) hk

theorem hitGood (d z : Nat) (r : Bool) (c : Nat) (x : V) (k : List I)
    (hx : GoodBox d x) (hk : StackGood d k) : StateGood d (hit d z r c x k) := by
  cases r
  · unfold hit
    split
    · exact .blocked
    · simp only [Bool.false_eq_true,ite_false]
      cases e : atom (wrap d x) with
      | none => exact .blocked
      | some v =>
        obtain ⟨b,i,u⟩ := v
        by_cases hb : (b==c && i==z)=true
        · by_cases hs : saved u=true
          · simp only [hb,hs,ite_true]; exact normal (goodGuard (Nat.le_refl _) (atomClean (goodWrap hx) b i u e)) hk
          · simp only [hb,hs,ite_true]; exact .blocked
        · simp only [hb]; exact .blocked
  · unfold hit
    split
    · exact .blocked
    · exact normal (goodWrap (.tag _ (goodGuard (Nat.le_refl _) hx))) hk

theorem callStep (g d : Nat) (hd : 1≤d) (x f : V) (k : List I) (a : Nat)
    (hx : GoodBox d x) (hf : Clean d (callCredit d k) f)
    (dot : DotReady d x f) (hk : StackGood d k) :
    StateGood d (step (clock g d) x k a (.call f)) := by
  cases hf with
  | dot =>
    obtain ⟨h,m,r,y,rfl,hh⟩:=dot rfl
    cases hx with
    | guard _ hh' hy =>
      have em : min (d+1) h=h := by omega
      rw [em] at hy
      exact normal (goodWrap (.tag _ (.gate _ hh hy))) hk
  | clos _ hl =>
    exact normal hx (stackCons (.build (by intro y hy; rcases List.mem_cons.mp hy with rfl|hy; exact hx; exact hl _ hy)) hk)
  | arr _ hh =>
    exact normal hx (stackCons .wire (stackCons (.call (goodWrap hh) (by intro e; cases e)) (stackCons .wire hk)))
  | @guard c h m r f hh hf =>
    cases h with
    | zero => exact .blocked
    | succ h =>
      apply StateGood.call (goodGuard (by omega) hx)
      · simpa only [callCredit,min_comm] using hf
      · intro e; exact ⟨h,m,!r,x,rfl,by omega⟩
      · exact stackCons (.transport (by omega)) hk
  | num c n b hc =>
    have hr := callCreditSmall d k hd hc
    apply StateGood.run _ hk
    apply Clean.guard _ (Nat.le_refl _)
    exact Clean.iter _ _ (by rw [hr]; simp) hx
  | iter c n hc hf => exact False.elim (by have hp:=callCreditPos d k; omega)
  | _ => exact .blocked

theorem openStep (g d : Nat) (hd : 1≤d) (x : V) (k : List I) (a : Nat)
    (hx : Clean d (callCredit d k) x) (hk : StackGood d k) :
    StateGood d (step (clock g d) x k a .opening) := by
  cases hx with
  | @clos c p l hl =>
    refine normal (.clos _ hl) (stackCons (.build ?_) hk)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact goodGuard (Nat.le_refl _) (hl _ hz)
  | pair _ hh => exact normal (goodWrap hh) (stackCons .opening (stackCons .wire hk))
  | @guard c h m r f hh hf =>
    cases h with
    | zero => exact .blocked
    | succ h =>
      apply StateGood.openTop _ (stackCons (.transport (by omega)) hk)
      simpa only [callCredit,min_comm] using hf
  | num c n b hc =>
    cases b with
    | false => exact .blocked
    | true =>
      have hr := callCreditSmall d k hd hc
      exact .run (.guard _ (Nat.le_refl _) (.num _ _ _ (by rw [hr]; simp))) hk
  | _ => exact .blocked

theorem normalStep (g d : Nat) (hd : 1≤d) (x : V) (k : List I) (o : I) (a : Nat)
    (hx : Clean d (retCredit d (o::k)) x) (hk : StackGood d k) (ho : OpGood d o) :
    StateGood d (step (clock g d) x k a o) := by
  cases ho with
  | @build p l hl =>
    cases p with
    | zero => exact pickGood hl _ _ hk
    | succ p =>
      simp only [step,clock]
      rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with e|e|e|e|e <;> rw [e]
      · exact pickGood hl _ _ hk
      · exact normal (goodWrap (.clos _ hl)) hk
      · exact normal hx (stackCons (.build hl) (stackCons (.second hl) hk))
      · exact normal hx (stackCons (.build hl) (stackCons .unseal (stackCons .wire hk)))
      · exact normal hx (stackCons (.build hl) (stackCons .unseal (stackCons (.transport (Nat.le_refl _)) hk)))
  | second hl =>
    exact normal hx (stackCons (.build hl) (stackCons (.call (goodWrap hx) (by intro e; cases e)) hk))
  | «unseal» => exact normal (goodWrap hx) (stackCons .opening hk)
  | transport hh =>
    apply StateGood.run _ hk
    apply Clean.guard _ hh
    simpa only [retCredit,min_comm] using hx
  | @call f hf ne => exact callStep g d hd x f k a hx (weaken hf (callCreditLe d k)) (fun e=>False.elim (ne e)) hk
  | opening => exact openStep g d hd x k a (weaken hx (callCreditLe d k)) hk
  | @wire w z r =>
    simp only [step]
    rcases menu g d w a with e|⟨c,e⟩|⟨n,rfl,e⟩
    · rw [e]; exact normal (goodGuard (Nat.le_refl _) hx) hk
    · rw [e]; exact hitGood _ _ _ _ _ _ hx hk
    · rcases e with e|e <;> rw [e]
      · exact normal (goodWrap (.arr _ hx)) hk
      · exact normal (goodWrap (.pair _ hx)) hk
  | observe =>
    simp only [step,clock]
    cases e : atom (wrap d x) with
    | none => exact .blocked
    | some v =>
      obtain ⟨c,i,u⟩ := v
      have hu := atomClean (goodWrap hx) c i u e
      cases c <;> cases i <;> try exact .blocked
      cases hu <;> try exact .blocked
      · exact normal hx (by intro _ h; simp at h)
      · exact normal hx (stackCons (.ask (.gate _ ‹_› ‹_›)) hk)
  | ask hf => exact .askFirst a hf hk

theorem stepGood (g d : Nat) (hd : 1≤d) (hd' : d≤3) (x : V) (k : List I) (o : I) (a : Nat)
    (hs : StateGood d (.run x (o::k))) :
    StateGood d (step (clock g d) x k a o) := by
  cases hs with
  | run hx hk =>
    exact normalStep g d hd x k o a hx (fun z hz=>hk z (List.mem_cons_of_mem _ hz)) (hk _ List.mem_cons_self)
  | call hx hf hdot hk => exact callStep g d hd _ _ _ _ hx hf hdot hk
  | openTop hx hk => exact openStep g d hd _ _ _ hx hk
  | askFirst n hf hk =>
    cases d with
    | zero => contradiction
    | succ d => exact .askSecond n hf hk
  | askSecond n hf hk =>
    cases hf with
    | @gate c h m r y hh hy =>
      cases h with
      | zero => exact .blocked
      | succ h =>
        apply StateGood.call
        · apply Clean.guard _ (by omega)
          apply Clean.guard _ (by omega)
          apply Clean.guard _ (by omega)
          exact .num _ _ _ (by omega)
        · apply weaken hy
          simp [callCredit]
        · intro _; exact ⟨h,m,!r,_,rfl,by omega⟩
        · exact stackCons (.transport (by omega)) (stackCons (.transport (by omega)) (stackCons .observe hk))

#print axioms stepGood
end NativeQuery.ClockSmallInvariant
