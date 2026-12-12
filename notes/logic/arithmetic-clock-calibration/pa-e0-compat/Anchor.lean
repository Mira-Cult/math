import Ordinal
import ArrowLiteral
import ApertureKB

open BeeperPA.Ordinal BeeperPA.Ordinal.RawE0
namespace Aperture.Arrow.Pure.Anchor

abbrev R := RawE0
abbrev prior (a b : R) := a.ltb b = true
local infix:50 " ≺₀ " => prior
def mon (e : R) := RawE0.cons e .zero
def up (a e : R) := E0.rawAdd a (mon e)
def next (a : R) := up a .zero

theorem up0 (e : R) : up .zero e = mon e := by simp [up,E0.rawAdd]
theorem upCons (x v e : R) : up (.cons x v) e =
    if x ≺₀ e then mon e else .cons x (up v e) := by
  simp [up,mon,E0.rawAdd,prior]

theorem head {x y : R} (u v : R) (h : x ≺₀ y) :
    RawE0.cons x u ≺₀ .cons y v := by
  have ne : x ≠ y := fun g => by subst y; simp [prior,ltb_irrefl] at h
  simpa [prior,ltb,ne] using h

theorem tails {x u v : R} : RawE0.cons x u ≺₀ .cons x v ↔ u ≺₀ v := by
  simp [prior,ltb]

theorem split {x y u v : R} (h : RawE0.cons x u ≺₀ .cons y v) :
    x ≺₀ y ∨ (x = y ∧ u ≺₀ v) := by
  by_cases e : x = y
  · subst y; exact .inr ⟨rfl,tails.mp h⟩
  · left; simpa [prior,ltb,e] using h

theorem above {x y u : R} (h : RawE0.cons x u ≺₀ mon y) : x ≺₀ y := by
  rcases split h with h|⟨_,k⟩
  · exact h
  · simp [prior,ltb] at k

theorem tr {a b c : R} (h : a ≺₀ b) (k : b ≺₀ c) : a ≺₀ c :=
  ltb_trans _ _ _ h k

theorem bot (x v : R) : RawE0.zero ≺₀ .cons x v := rfl

theorem nextBelow {x b : R} (h : x ≺₀ next b) : x ≺₀ b ∨ x = b := by
  induction b generalizing x with
  | zero =>
    cases x with
    | zero => exact .inr rfl
    | cons x u => have q := above h; simp [prior,ltb] at q
  | cons b v _ ih =>
    have q : next (.cons b v) = .cons b (next v) := by
      simp [next,upCons,prior,ltb]
    rw [q] at h
    cases x with
    | zero => exact .inl (bot _ _)
    | cons a u =>
      rcases split h with h|⟨rfl,k⟩
      · exact .inl (head _ _ h)
      · rcases ih k with l|rfl
        · exact .inl (tails.mpr l)
        · exact .inr rfl

def Approaches (z : Nat → R) (e : R) : Prop :=
  ∀ x, x.isCNF = true → x ≺₀ e → ∀ N, ∃ n ≥ N, x ≺₀ z n

theorem monRaises {z e} (h : Approaches z e) :
    Approaches (fun n => mon (z n)) (mon e) := by
  intro x hx hx' N
  cases x with
  | zero => exact ⟨N,Nat.le_refl _,bot _ _⟩
  | cons a u =>
    obtain ⟨j,hj,q⟩ := h a (E0.isCNF_tail hx).1 (above hx') N
    exact ⟨j,hj,head _ _ q⟩

theorem lowHead {x y u v : R} (h : x ≺₀ y) (e : R) :
    RawE0.cons x u ≺₀ up (.cons y v) e := by
  rw [upCons]; split
  · rename_i p; exact head _ _ (tr h p)
  · exact head _ _ h

theorem liftTail {u v : R} (y e : R) (h : u ≺₀ up v e) :
    RawE0.cons y u ≺₀ up (.cons y v) e := by
  rw [upCons]; split
  · rename_i p; exact head _ _ p
  · exact tails.mpr h

theorem fromMon {x : R} (y v e : R) (h : x ≺₀ mon e) :
    x ≺₀ up (.cons y v) e := by
  rw [upCons]; split
  · exact h
  · rename_i p
    cases x with
    | zero => exact bot _ _
    | cons a u =>
      have q := above h
      have n : y.ltb e = false := Bool.eq_false_iff.mpr p
      cases h' : e.ltb y with
      | true => exact head _ _ (tr q h')
      | false =>
        have k := ltb_total _ _ n h'
        rw [k]; exact head _ _ q

theorem upRaises (b : R) {z e} (h : Approaches z e) :
    Approaches (fun n => up b (z n)) (up b e) := by
  induction b with
  | zero =>
    simp only [up0]
    exact monRaises h
  | cons b v _ ih =>
    intro x hx p N
    rw [upCons] at p
    split at p
    · obtain ⟨n,hn,r⟩ := monRaises h x hx p N
      exact ⟨n,hn,fromMon _ _ _ r⟩
    · cases x with
      | zero =>
        refine ⟨N,Nat.le_refl _,?_⟩
        change RawE0.zero ≺₀ up (.cons b v) (z N)
        rw [upCons]; split <;> exact bot _ _
      | cons a u =>
        rcases Anchor.split p with k|⟨rfl,k⟩
        · exact ⟨N,Nat.le_refl _,lowHead k _⟩
        · obtain ⟨n,hn,r⟩ := ih u (E0.isCNF_tail hx).2 k N
          exact ⟨n,hn,liftTail _ _ r⟩

def many (e b : R) (n : Nat) := iterate n (fun x => up x e) b

theorem tailsMany {y e : R} (p : ¬ y ≺₀ e) (v : R) (n : Nat) :
    many e (.cons y v) n = .cons y (many e v n) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change many e (up (.cons y v) e) n = .cons y (many e (up v e) n)
    rw [upCons, ite_eq_right p, ih]

theorem manyStep (e b : R) (n : Nat) :
    ∃ y v, ¬ y ≺₀ e ∧ many e b (n+1) = .cons y (many e v n) := by
  have aux : ∃ y v, ¬ y ≺₀ e ∧ up b e = .cons y v := by
    have p : ¬ e ≺₀ e := by simp [prior, ltb_irrefl]
    cases b with
    | zero => exact ⟨e,.zero,p,up0 _⟩
    | cons y v =>
      rw [upCons]; split
      · exact ⟨e,.zero,p,rfl⟩
      · rename_i h; exact ⟨y,up v e,h,rfl⟩
  obtain ⟨y,v,p,q⟩ := aux
  refine ⟨y,v,p,?_⟩
  change many e (up b e) n = _
  rw [q,tailsMany p]

theorem manyAbove (e x : R) (hx : allExpBelow (next e) x = true)
    (b : R) (n : Nat) (hn : sizeOf x < n) : x ≺₀ many e b n := by
  induction x generalizing b n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,v,p,q⟩ := manyStep e b n
      rw [q]; exact bot _ _
  | cons x u _ ih =>
    simp only [allExpBelow,Bool.and_eq_true] at hx
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,v,p,q⟩ := manyStep e b n
      rw [q]
      have h : x ≺₀ y ∨ x = y := by
        have g := nextBelow (x:=x) (b:=e) hx.1
        cases k : e.ltb y with
        | true =>
          rcases g with g|rfl
          · exact .inl (tr g k)
          · exact .inl k
        | false =>
          have h := ltb_total _ _ k (Bool.eq_false_iff.mpr p)
          rw [←h]; exact g
      rcases h with h|rfl
      · exact head _ _ h
      · apply tails.mpr
        apply ih hx.2
        simp only [RawE0.cons.sizeOf_spec] at hn
        omega

theorem after (e : R) : e ≺₀ next e := by
  induction e with
  | zero => exact bot _ _
  | cons a u _ hi =>
    have t : next (.cons a u) = .cons a (next u) := by simp [next,upCons,prior,ltb]
    rw [t]; exact tails.mpr hi

theorem blockMany (e b : R) : Approaches (many e b) (up b (next e)) := by
  have w : ∀ b, Approaches (many e b) (mon (next e)) := by
    intro b x hx p N
    refine ⟨sizeOf x + N + 1,by omega,manyAbove _ _ ?_ _ _ (by omega)⟩
    cases x with
    | zero => rfl
    | cons x u =>
      have g := above p
      simp only [allExpBelow,Bool.and_eq_true]
      exact ⟨g,cnf_tail_exp_le _ _ hx _ g⟩
  induction b with
  | zero => rw [up0]; exact w _
  | cons b v _ ih =>
    rw [upCons]; split
    · exact w _
    · rename_i p
      have pb : ¬ b ≺₀ e := by
        intro q
        exact p (tr q (after e))
      intro x hx k N
      cases x with
      | zero =>
        refine ⟨N,Nat.le_refl _,?_⟩
        rw [tailsMany pb]; exact bot _ _
      | cons a u =>
        rcases Anchor.split k with g|⟨rfl,g⟩
        · refine ⟨N,Nat.le_refl _,?_⟩
          rw [tailsMany pb]; exact head _ _ g
        · obtain ⟨n,hn,r⟩ := ih u (E0.isCNF_tail hx).2 g N
          refine ⟨n,hn,?_⟩
          rw [tailsMany pb]; exact tails.mpr r

def Rich : Tree Nat → R → Prop
  | .leaf, a => a = .zero
  | .node t, a =>
    ∀ b, b.isCNF = true → b ≺₀ a → ∀ N, ∃ i ≥ N, Rich (t i) b

theorem lowerRich (t : Tree Nat) {a b : R} (r : Rich t b) (p : a ≺₀ b) : Rich t a := by
  cases t with
  | leaf =>
    change b = .zero at r
    rw [r] at p
    simp [prior,ltb] at p
  | node t =>
    intro x hx h
    exact r x hx (tr h p)

def Carries : (m : Nat) → El (A m) → R → Prop
  | 0, t, a => Rich t a
  | m+1, f, e => ∀ b x, Carries m x b → Carries m (f x) (up b e)

theorem formProduct (m : Nat) (xs : Nat → El (A m)) {z e}
    (cover : Approaches z e) (live : ∀ n, Carries m (xs n) (z n)) :
    Carries m (product (A m) xs) e := by
  induction m generalizing z e with
  | zero =>
    intro b hb p N
    obtain ⟨n,hn,w⟩ := cover _ hb p N
    exact ⟨n,hn,lowerRich _ (live n) w⟩
  | succ m ih =>
    intro b x hx
    apply ih (fun n => xs n x) (upRaises b cover)
    intro n
    exact live n b x hx

theorem formed (m : Nat) : Carries (m+2) ((level m).den ()) .zero := by
  intro e f hf b x hx
  rw [levelDen]
  apply formProduct _ _ (blockMany e b)
  intro n
  induction n generalizing b x with
  | zero => exact hx
  | succ n ih => exact ih (up b e) (f x) (hf b x hx)

theorem oneTick : Carries 1 (tick.den ()) .zero := by
  intro b x hx a ha p N
  refine ⟨N,Nat.le_refl _,?_⟩
  rcases nextBelow (x:=a) (b:=b) p with g|rfl
  · exact lowerRich _ hx g
  · exact hx

theorem shiftDown (m n : Nat) (f : Tm [] (A (m+2)))
    (h : Carries (m+2) (f.den ()) (E0.tau n).val) :
    Rich ((applyDown m f).den ()) (E0.tau (n+m+2)).val := by
  induction m generalizing n with
  | zero =>
    exact h .zero _ oneTick .zero _ (show Rich .leaf .zero from rfl)
  | succ m ih =>
    rw [show n+(m+1)+2 = n+1+m+2 by omega]
    exact ih (n+1) (.app f (level m)) (h .zero _ (formed m))

theorem coversTau (m : Nat) :
    Rich ((ladder m).den ()) (E0.tau (m+2)).val := by
  simpa [ladder] using shiftDown m 0 (level m) (formed m)

open KB
variable {d : Nat} {s t : S}

theorem prefWith (p x y : Word) (a : before x y) :
    before (p++x) (p++y) := by
  induction p with
  | nil => exact a
  | cons i w ih => simpa [before] using ih

theorem propagate (full : Bool) (p : Walk d s t) (h : Acc (Graded.Edge (board d)) s) :
    ∃ j, ∃ front : Word, ∀ w, valid (price (d:=d) full t j) w →
      valid (price full s h) (front++w) := by
  induction p with
  | nil => exact ⟨h,[], fun _ e => e⟩
  | @go x i k u a _ _ ih =>
    let hs (n : Nat) := h.inv (Graded.Edge.move x k i n)
    obtain ⟨j,p,hp⟩ := ih (hs a)
    refine ⟨j,?_⟩
    unfold price
    rw [Graded.unfoldBranch]
    simp only
    split
    · exact ⟨a::p,fun w hw => hp w hw⟩
    · rename_i z
      have ui : Graded.prompt i = false := by cases b : Graded.prompt i <;> simp_all
      have heq {u v : S} (eq : u = v) (hu : Acc (Graded.Edge (board d)) u)
          (hv : Acc (Graded.Edge (board d)) v) :
          price full u hu = price full v hv := by cases eq; rfl
      exact ⟨p,fun w hw => by
        change valid (price full _ (hs 0)) _
        rw [←heq (erased ui x k d a) (hs a) (hs 0)]
        exact hp w hw⟩

def addr : R → Nat
  | .zero => 0
  | .cons x t => Batch.encode (addr x) (addr t) + 1

theorem uniqueAddr {x y : R} (eq : addr x = addr y) : x = y := by
  induction x generalizing y with
  | zero => cases y <;> simp_all [addr]
  | cons x u ihx ihu =>
    cases y with
    | zero => simp [addr] at eq
    | cons y v =>
      simp only [addr,Nat.add_right_cancel_iff] at eq
      have p := congrArg Batch.decode eq
      rw [Batch.decoded,Batch.decoded] at p
      injection p with h1 h2
      rw [ihx h1,ihu h2]

theorem topExists (α : E0) (ha : (0:E0) < α) (n : Nat) :
    ∃ p : E0, p < α ∧ ∀ x : E0, x < α → addr x.val ≤ n → x ≤ p := by
  induction n with
  | zero =>
    refine ⟨0,ha,?_⟩
    intro x _ q
    have : x = 0 := Subtype.ext (uniqueAddr (Nat.eq_zero_of_le_zero q))
    exact E0.le_iff_lt_or_eq.mpr (.inr this)
  | succ n ih =>
    obtain ⟨p,hp,m⟩ := ih
    by_cases h : ∃ x : E0, x < α ∧ addr x.val = n+1 ∧ p < x
    · obtain ⟨x,hx,q,r⟩ := h
      refine ⟨x,hx,?_⟩
      intro y hy ky
      apply E0.le_iff_lt_or_eq.mpr
      by_cases p' : addr y.val = n+1
      · exact .inr (Subtype.ext (uniqueAddr (p'.trans q.symm)))
      · left
        rcases E0.le_iff_lt_or_eq.mp (m y hy (by omega)) with g|g
        · exact E0.lt_trans g r
        · rw [g]; exact r
    · refine ⟨p,hp,?_⟩
      intro y hy ky
      by_cases g : addr y.val ≤ n
      · exact m y hy g
      · exact Bool.eq_false_iff.mpr (fun l => h ⟨y,hy,by omega,l⟩)

theorem firstWitness (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ j, p j ∧ ∀ i, p i → j ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i < n ∧ p i
    · obtain ⟨i,hi,hp⟩ := h
      exact ih i hi hp
    · exact ⟨n,hn,fun i pi => Nat.le_of_not_gt (fun k => h ⟨i,k,pi⟩)⟩

theorem selectLate (ok : Nat → Nat → Prop)
    (h : ∀ n N, ∃ j ≥ N, ok n j) :
    ∃ i : Nat → Nat, (∀ n, ok n (i n)) ∧ ∀ n m, n < m → i n < i m := by
  let g (n N) := Classical.choose (h n N)
  have hg (n N) : N ≤ g n N ∧ ok n (g n N) := Classical.choose_spec (h n N)
  let i : Nat → Nat := Nat.rec (g 0 0) (fun n j => g (n+1) (j+1))
  refine ⟨i,?_,?_⟩
  · intro n
    cases n with
    | zero => exact (hg 0 0).2
    | succ n => exact (hg _ (i n+1)).2
  · have step (n : Nat) : i n < i (n+1) := (hg _ (i n+1)).1
    intro n m p
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases q : n = m
      · subst m; exact step n
      · exact Nat.lt_trans (ih (by omega)) (step m)

def Copies (t : Tree Nat) (a : E0) : Prop :=
  ∃ f : E0 → Word, (∀ u, u ≤ a → valid t (f u)) ∧
    (∀ u v, u < v → v ≤ a → before (f u) (f v))

theorem graft {a : E0} {t v : Tree Nat} (p : Word)
    (ok : ∀ w, valid t w → valid v (p++w)) (base : Copies t a) :
    Copies v a := by
  obtain ⟨f,hf,step⟩ := base
  exact ⟨fun x => p ++ f x,fun x h => ok _ (hf _ h),
    fun x y h k => prefWith p _ _ (step x y h k)⟩

theorem cross {i j : Nat} (hi : i < j) (p q : Word) :
    before (i::p) (j::q) := by simp [before, hi]

theorem collect (a : E0) (ha : (0:E0) < a) (k : Nat → Tree Nat)
    (grow : ∀ b : E0, b < a → ∀ N : Nat, ∃ n ≥ N, Copies (k n) b) :
    Copies (.node k) a := by
  classical
  let p := fun n => Classical.choose (topExists _ ha n)
  have kp (n) : p n < a ∧ ∀ x : E0, x < a → addr x.val ≤ n → x ≤ p n :=
    Classical.choose_spec (topExists _ ha n)
  obtain ⟨i,hi,incr⟩ := selectLate (fun n j => Copies (k j) (p n))
    (fun n => grow _ (kp n).1)
  let F := fun n => Classical.choose (hi n)
  have hf (n) : (∀ u, u ≤ p n → valid (k (i n)) (F n u)) ∧
      (∀ u v, u < v → v ≤ p n → before (F n u) (F n v)) :=
    Classical.choose_spec (hi n)
  have firstAt (x : E0) (hx : x < a) :=
    firstWitness (fun n => x ≤ p n) (addr x.val) ((kp _).2 x hx (Nat.le_refl _))
  let rank (x : E0) := if h : x < a then Classical.choose (firstAt x h) else 0
  have rk (x : E0) (hx : x < a) : x ≤ p (rank x) ∧ ∀ j, x ≤ p j → rank x ≤ j := by
    unfold rank; rw [dite_eq_left hx]
    exact Classical.choose_spec (firstAt x hx)
  refine ⟨fun x => if x < a then i (rank x) :: F (rank x) x else [],?_,?_⟩
  · intro x _
    simp only
    split
    · rename_i q
      exact (hf _).1 x (rk x q).1
    · exact rfl
  · intro x y xy ya
    have xa : x < a := by
      rcases E0.le_iff_lt_or_eq.mp ya with q|rfl
      · exact E0.lt_trans xy q
      · exact xy
    simp only [xa, ↓reduceIte]
    split
    · rename_i q
      have xp : x ≤ p (rank y) := by
        rcases E0.le_iff_lt_or_eq.mp (rk y q).1 with r|r
        · exact E0.le_iff_lt_or_eq.mpr (.inl (E0.lt_trans xy r))
        · rw [← r]; exact E0.le_iff_lt_or_eq.mpr (.inl xy)
      have cmp := (rk x xa).2 _ xp
      rcases Nat.lt_or_eq_of_le cmp with l|l
      · exact cross (incr _ _ l) _ _
      · rw [l]
        exact prefWith [i (rank y)] _ _ ((hf _).2 x y xy (rk y q).1)
    · exact rfl

theorem trivialCopy (t : Tree Nat) : Copies t 0 := by
  refine ⟨fun _ => [],fun _ _ => by cases t <;> rfl,?_⟩
  intro x y xy ya
  rcases E0.le_iff_lt_or_eq.mp ya with p|p
  · exact False.elim (E0.not_lt_zero _ p)
  · rw [p] at xy; exact False.elim (E0.not_lt_zero _ xy)

theorem realize (full : Bool) (tree : Tree Nat) (a : E0)
    (r : Rich tree a.val) {x : V} (view : View d tree x)
    (h : Acc (Graded.Edge (board d)) (.run x [.observe])) :
    Copies (price full _ h) a := by
  induction tree generalizing x a with
  | leaf =>
    have p : a = 0 := Subtype.ext r
    rw [p]; exact trivialCopy _
  | node t ih =>
    by_cases p : a = 0
    · rw [p]; exact trivialCopy _
    obtain ⟨f,q,z⟩ := view
    have w : Walk d (.run x [.observe]) (.run x [.ask f]) := by
      apply Walk.go 0
      · exact True.intro
      simp only [Graded.step,board,Graded.clock,(identityAtom d false x (.gate f)).mpr q,Graded.wrap]
      exact .nil
    obtain ⟨h',pr,hpr⟩ := propagate full w h
    apply graft pr hpr
    unfold price
    rw [Graded.unfoldBranch]
    simp only [Graded.prompt, Bool.or_true, ite_true]
    apply collect a (E0.pos_of_ne_zero p)
    intro b hb n
    obtain ⟨i,hi,v⟩ := r b.val b.property hb n
    refine ⟨i,hi,?_⟩
    obtain ⟨y,xy,vy⟩ := z i [.observe]
    obtain ⟨hy,pr',pp⟩ := propagate full xy (h'.inv (Graded.Edge.move x [] (.ask f) i))
    exact graft pr' pp (ih i b v vy hy)

theorem copyCut (m : Nat) (full : Bool) : Copies (block (m+4) full) (E0.tau (m+2)) := by
  obtain ⟨v,p,hv⟩ := evaluate (ladder m) (ladderWidth m) (e:=())
    (l:=[Graded.wrap (m+4) .dot]) rfl (Nat.le_refl _) .dot [.observe]
  have w : Walk (m+4) Graded.start (.run v [.observe]) :=
    .go (ladder m).launch True.intro p
  obtain ⟨h,pr,hp⟩ := propagate full w (Graded.accessible (stops (m+4)))
  exact graft pr hp (realize full _ _ (coversTau m) hv h)

/-- Both full and prompt trees retain strictly increasing *public* answer splits.
    The embedding need not respect the canonical fundamental-sequence index. -/
theorem concrete (m : Nat) (full : Bool) :
    ∃ f : E0 → Nat,
      (∀ u, u ≤ E0.tau (m+2) → valid (block (m+4) full) (unpack (f u))) ∧
      (∀ u v, u ≤ E0.tau (m+2) → v ≤ E0.tau (m+2) →
       ((KB.order (block (m+4) full)).lt (f u) (f v) ↔ u < v)) := by
  obtain ⟨f,hf,cmp⟩ := copyCut m full
  refine ⟨fun x => pack (f x),?_,?_⟩
  · intro x hx
    rw [unpack_pack]; exact hf x hx
  · intro u v hu hv
    change earlier _ (pack _) (pack _) = true ↔ _
    simp only [earlier,unpack_pack,hf u hu,hf v hv,ite_true,Bool.true_and]
    constructor
    · intro p
      rcases E0.lt_trichotomy u v with q|q|q
      · exact q
      · subst v; simp [KB.irr] at p
      · have c := KB.chain p (cmp v u q hu)
        simp [KB.irr] at c
    · intro uv; exact cmp u v uv hv

def height : R → Nat
  | .zero => 0
  | .cons a _ => height a + 1

theorem belowTower (x : R) (n : Nat) (h : height x < n) : x ≺₀ (E0.tau n).val := by
  induction x generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact bot _ _
  | cons a u iha _ =>
    cases n with
    | zero => omega
    | succ n =>
      rw [height] at h
      exact head _ _ (iha n (by omega))

/-- An explicit guard bound, independent of answers or runtime. -/
theorem concreteBelow (a : E0) (full : Bool) :
    ∃ f : E0 → Nat,
      (∀ u, u ≤ a → valid (block (height a.val + 4) full) (unpack (f u))) ∧
      (∀ u v, u ≤ a → v ≤ a →
       ((KB.order (block (height a.val+4) full)).lt (f u) (f v) ↔ u < v)) := by
  have lift (u : E0) (h : u ≤ a) : u ≤ E0.tau (height a.val + 2) := by
    have h' : a < E0.tau (height a.val + 2) := belowTower _ _ (by omega)
    apply E0.le_iff_lt_or_eq.mpr
    rcases E0.le_iff_lt_or_eq.mp h with p|p
    · exact .inl (E0.lt_trans p h')
    · rw [p]; exact .inl h'
  obtain ⟨f,hf,cmp⟩ := concrete (height a.val) full
  exact ⟨f,fun x hx => hf x (lift _ hx),fun x y hx hy => cmp x y (lift _ hx) (lift _ hy)⟩

#print axioms concrete
#print axioms concreteBelow
end Aperture.Arrow.Pure.Anchor
