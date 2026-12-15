import TMLib.Sparse

/-!
Fixed-width binary blocks for arbitrary positive widths. Every move
outside the current patch must be transparent on both physical digits, with the
same successor, direction and no mark. This proves an arbitrary-exterior
certificate without testing a particular neighboring word.
-/
namespace Z2BinaryBlock
open TMLib.Sparse TMLib.Stream

abbrev Tape := Int → Nat

structure Layout where
  width : Nat
  limit : Nat
  positive : 0 < width
  code : Nat → Int → Nat
  pos : Nat → Int
  ticks : Nat → Nat → Nat

def Well (g : Layout) : Prop :=
  g.pos 0 = 0 ∧ (∀ j : Int, 0 ≤ j → j < g.width → g.code 0 j = 0) ∧
  ∀ a (j : Int), 0 ≤ j → j < g.width → g.code a j < 2

def Aligned (g : Layout) (a b : Config) : Prop :=
  b.status = .running ∧ b.state = a.state ∧
  b.head = (g.width : Int)*a.head + g.pos a.state ∧
  ∀ i j : Int, 0 ≤ j → j < g.width → b.tape ((g.width : Int)*i+j) = g.code (a.tape i) j

structure Frame where
  q : Nat
  x : Int
  digits : Tape
  out : List Nat

def inside (k : Nat) (i : Int) : Prop := 0 ≤ i ∧ i < k

instance (k : Nat) (i : Int) : Decidable (inside k i) := by unfold inside; infer_instance

def Agrees (k : Nat) (u : Tape) (h : Int) (f : Frame) (c : Config) : Prop :=
  c.status = .running ∧ c.state = f.q ∧ c.head = h + f.x ∧
  ∀ i, c.tape (h+i) = if inside k i then f.digits i else u (h+i)

def localWrite (f : Frame) (a : Arm) (q : Nat) : Frame :=
  ⟨q, a.dir.move f.x, fun i => if i = f.x then a.write else f.digits i,
    f.out ++ a.pre.toList⟩

def probe (k : Nat) (T : Table) (f : Frame) : Option Frame :=
  if inside k f.x then
    match T f.q (f.digits f.x) with
    | none => none
    | some a => match a.next with
      | .halt => none
      | .work q => some (localWrite f a q)
  else
    match T f.q 0 with
    | some ⟨0,d,.work q,none⟩ =>
      if T f.q 1 = some ⟨1,d,.work q,none⟩ then
        some ⟨q,d.move f.x,f.digits,f.out⟩
      else none
    | _ => none

def path (k : Nat) (T : Table) (f : Frame) : Nat → Option Frame
  | 0 => some f
  | n+1 => (path k T f n).bind (probe k T)

def beginAt (g : Layout) (e : Entry) : Frame :=
  ⟨e.state,g.pos e.state,g.code e.read,[]⟩

def Exit (g : Layout) (a : Arm) (q : Nat) (f : Frame) : Prop :=
  f.q = q ∧ f.x = (g.width : Int) * a.dir.move 0 + g.pos q ∧ f.out = a.pre.toList ∧
  ∀ j ∈ List.range g.width, f.digits j = g.code a.write j

instance (g : Layout) (a : Arm) (q : Nat) (f : Frame) : Decidable (Exit g a q f) := by
  unfold Exit
  infer_instance

def checkOne (T : Table) (g : Layout) (e : Entry) : Bool :=
  match e.arm.next with
  | .halt => false
  | .work q =>
    match path g.width T (beginAt g e) (g.ticks e.state e.read) with
    | none => false
    | some f => decide (Exit g e.arm q f)

def Checks (L : List Entry) (T : Table) (g : Layout) : Prop :=
  ∀ e ∈ L, g.width ≤ g.ticks e.state e.read ∧ g.ticks e.state e.read ≤ g.limit ∧ checkOne T g e = true

instance (L : List Entry) (T : Table) (g : Layout) : Decidable (Checks L T g) := by
  unfold Checks
  infer_instance

section Proof
variable {k : Nat} {T : Table} {f f' : Frame} {c : Config} {u : Tape} {h : Int}

theorem move_add (d : Direction) (p x : Int) :
    d.move (p + x) = p + d.move x := by
  cases d <;> simp [Direction.move] <;> omega

theorem physicalProbe (binary : ∀ i, u i < 2) (align : Agrees k u h f c) (hp : probe k T f = some f') :
    Agrees k u h f' (step T c).1 ∧ f.out ++ (step T c).2 = f'.out := by
  obtain ⟨live,state,head,tape⟩ := align
  unfold probe at hp
  split at hp
  next hx =>
    cases he : T f.q (f.digits f.x) with
    | none => simp [he] at hp
    | some a =>
      cases hn : a.next with
      | halt => simp [he,hn] at hp
      | work q =>
        have E : localWrite f a q = f' := by simpa [he,hn] using hp
        subst f'
        have paid : T c.state (c.tape c.head) = some a := by
          rw [head,tape,if_pos hx,state]
          exact he
        rw [step_paid T live paid]
        refine ⟨?_,rfl⟩
        simp only [Agrees,applyArm,localWrite,hn,head,move_add]
        refine ⟨True.intro,True.intro,True.intro,?_⟩
        intro i
        by_cases hi : i=f.x
        · subst i; simp [hx]
        · simp only [if_neg hi,if_neg (show h+i ≠ h+f.x by omega)]
          exact tape i
  next outside =>
    split at hp
    next d q h0 =>
      split at hp
      next h1 =>
        cases hp
        have bit : c.tape c.head = 0 ∨ c.tape c.head = 1 := by
          rw [head,tape,if_neg outside]
          have := binary (h+f.x)
          omega
        have paid : T c.state (c.tape c.head) = some ⟨c.tape c.head,d,.work q,none⟩ := by
          rw [state]
          rcases bit with hz|ho
          · rw [hz]; exact h0
          · rw [ho]; exact h1
        rw [step_paid T live paid]
        refine ⟨?_,List.append_nil _⟩
        simp only [Agrees,applyArm,head,move_add]
        refine ⟨True.intro,True.intro,True.intro,?_⟩
        intro i
        split
        next hi => rw [←hi];exact tape i
        next => exact tape i
      next => contradiction
    next => contradiction

theorem physicalPath (binary : ∀ i, u i < 2) (align : Agrees k u h f c) {n : Nat}
    (hp : path k T f n = some f') :
    Agrees k u h f' ((system T 0).advance c n) ∧
    f.out ++ (system T 0).wordFrom c n = f'.out := by
  induction n generalizing f' with
  | zero =>
    change some f = some f' at hp
    cases hp
    exact ⟨align,List.append_nil _⟩
  | succ n ih =>
    obtain ⟨mid,p,r⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨a,b⟩ := ih p
    obtain ⟨x,y⟩ := physicalProbe binary a r
    rw [WordEventSystem.advance,WordEventSystem.wordFrom,← List.append_assoc,b]
    exact ⟨x,y⟩

end Proof

section Run
variable {T : Table} {L : List Entry} {g : Layout} {a b c : Config} {f : Frame}

theorem move_delta (d : Direction) (p : Int) : d.move p = p+d.move 0 := by
  simpa using move_add d p 0

theorem bounded (w : Well g) (r : Aligned g a b) : ∀ i, b.tape i < 2 := by
  intro i
  have pos : 0 < (g.width : Int) := by have := g.positive; omega
  have low := Int.emod_nonneg i (Int.ne_of_gt pos)
  have high := Int.emod_lt_of_pos i pos
  have eq := r.2.2.2 (i / g.width) (i % g.width) low high
  rw [Int.mul_ediv_add_emod] at eq
  rw [eq]
  exact w.2.2 _ _ low high

theorem atStart (r : Aligned g a b) (x : Arm) :
    Agrees g.width b.tape ((g.width : Int)*a.head) (beginAt g ⟨a.state,a.tape a.head,x⟩) b := by
  obtain ⟨st,q,p,t⟩ := r
  refine ⟨st,q,p,?_⟩
  intro i
  split
  next hi => exact t _ _ hi.1 hi.2
  next => rfl

theorem atEnd (r : Aligned g a b) {x : Arm} {q : Nat}
    (nxt : x.next = .work q) (passed : Agrees g.width b.tape ((g.width : Int)*a.head) f c)
    (ex : Exit g x q f) : Aligned g (applyArm a x).1 c := by
  obtain ⟨st,state,head,inner⟩ := passed
  obtain ⟨s,h,_,written⟩ := ex
  simp only [Aligned,applyArm,nxt]
  refine ⟨st,state.trans s,?_,?_⟩
  · rw [head,h,move_delta x.dir a.head,Int.mul_add]
    omega
  · intro i j lo hi
    by_cases same : i = a.head
    · subst i
      rw [if_pos rfl,inner,if_pos (show inside g.width j from ⟨lo,hi⟩)]
      have dig := written j.toNat (List.mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg lo] at dig
      exact dig
    · rw [if_neg same]
      have out : ¬ inside g.width ((g.width : Int)*i+j-(g.width : Int)*a.head) := by
        unfold inside
        have nn : 0 ≤ (g.width : Int) := by omega
        by_cases rel : i < a.head
        · have hle := Int.mul_le_mul_of_nonneg_left
            (show i + 1 ≤ a.head by omega) nn
          rw [Int.mul_add,Int.mul_one] at hle
          omega
        · have hle := Int.mul_le_mul_of_nonneg_left
            (show a.head + 1 ≤ i by omega) nn
          rw [Int.mul_add,Int.mul_one] at hle
          omega
      have old := inner ((g.width : Int)*i+j-(g.width : Int)*a.head)
      rw [if_neg out,show (g.width : Int)*a.head+((g.width : Int)*i+j-(g.width : Int)*a.head) = (g.width : Int)*i+j by omega] at old
      exact old.trans (r.2.2.2 _ _ lo hi)

theorem rowMem (L : List Entry) {q x : Nat} {a : Arm}
    (row : ofEntries L q x = some a) : (⟨q,x,a⟩ : Entry) ∈ L := by
  unfold ofEntries at row
  obtain ⟨e,h,rfl⟩ := Option.map_eq_some_iff.mp row
  have he := List.find?_some h
  have em := List.mem_of_find?_eq_some h
  cases e
  simp at he
  obtain ⟨rfl,rfl⟩ := he
  exact em


/-- Every paying source read on an aligned tape has a bounded simulation.
    Every step off the written block is transparent for both digits. -/
theorem one (w : Well g) (law : Checks L T g) (r : Aligned g a b) (p : Paid (ofEntries L) a) :
    ∃ t, g.width ≤ t ∧ t ≤ g.limit ∧
      Aligned g (step (ofEntries L) a).1 ((system T 0).advance b t) ∧
      (system T 0).wordFrom b t = (step (ofEntries L) a).2 := by
  obtain ⟨live,paid⟩ := p
  cases row : ofEntries L a.state (a.tape a.head) with
  | none => simp [row] at paid
  | some x =>
    let e : Entry := ⟨a.state,a.tape a.head,x⟩
    let m := g.ticks e.state e.read
    obtain ⟨lo,hi,pass⟩ := law _ (rowMem L row)
    unfold checkOne at pass
    match hx : x.next with
    | .halt => simp [hx] at pass
    | .work q =>
      simp only [hx] at pass
      change (match path g.width T (beginAt g e) m with
        | none => false
        | some z => decide (Exit g x q z)) = true at pass
      cases heval : path g.width T (beginAt g e) m with
      | none => rw [heval] at pass; contradiction
      | some z =>
        have ex : Exit g x q z := by
          rw [heval] at pass
          exact of_decide_eq_true pass
        obtain ⟨cert,event⟩ := physicalPath (bounded w r) (atStart r x) heval
        refine ⟨m,lo,hi,?_⟩
        rw [step_paid _ live row]
        refine ⟨atEnd r hx cert ex,?_⟩
        change [] ++ (system T 0).wordFrom b m = z.out at event
        rw [List.nil_append] at event
        exact event.trans ex.2.2.1

theorem start (w : Well g) : Aligned g (Config.blank 0) (Config.blank 0) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [Config.blank,w.1]
  · intro i j lo hi
    exact (w.2.1 j lo hi).symm

theorem simulation (w : Well g) (law : Checks L T g)
    (paid : ∀ n, Paid (ofEntries L) ((system (ofEntries L) 0).run n)) (n : Nat) :
    ∃ t, g.width*n ≤ t ∧ t ≤ g.limit*n ∧
      Aligned g ((system (ofEntries L) 0).run n) ((system T 0).run t) ∧
      (system T 0).emittedPrefix t = (system (ofEntries L) 0).emittedPrefix n := by
  induction n with
  | zero => exact ⟨0,by simp,by simp,start w,rfl⟩
  | succ n ih =>
    obtain ⟨t,a,b,h,e⟩ := ih
    obtain ⟨m,l,u,r,s⟩ := one w law h (paid n)
    refine ⟨t+m,by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega,?_⟩
    rw [WordEventSystem.run_add (system T 0) t m,WordEventSystem.emittedPrefix_add (system T 0) t m,
        WordEventSystem.emittedPrefix_succ,e,s]
    exact ⟨r,rfl⟩

theorem recurrence (w : Well g) (law : Checks L T g)
    (source : PRE0Recurs (system (ofEntries L) 0) ∧
      ∀ n, Paid (ofEntries L) ((system (ofEntries L) 0).run n)) :
    PRE0Recurs (system T 0) ∧ ∀ n, Paid T ((system T 0).run n) := by
  constructor
  · intro k
    obtain ⟨pre,h,n,rest,e⟩ := source.1 k
    obtain ⟨t,_,_,_,z⟩ := simulation w law source.2 n
    exact ⟨pre,h,t,rest,z.trans e⟩
  · apply paidOnBlank_of_liveOnBlank
    intro n
    obtain ⟨t,l,_,h,_⟩ := simulation w law source.2 n
    exact run_live_of_later T 0 (Nat.le_trans (Nat.le_mul_of_pos_left n g.positive) l) h.1

end Run
end Z2BinaryBlock
#print axioms Z2BinaryBlock.one
#print axioms Z2BinaryBlock.recurrence
