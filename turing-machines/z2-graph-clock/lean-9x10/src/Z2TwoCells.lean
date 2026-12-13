import TMLib.Sparse

/-!
A two-cell interpreter certificate. No retired arm assumptions:
every supplied moving source row is replayed from its entire pair of
digits, with both infinite exterior tapes left arbitrary and unchanged.
-/
namespace Z2TwoCells
open TMLib.Sparse TMLib.Stream

abbrev Bits := Nat × Nat
abbrev Tape := Int → Nat

structure Layout where
  count : Nat
  code : Nat → Bits
  left : Nat → Bool

def Layout.pos (g : Layout) (q : Nat) : Int := if g.left q then 0 else 1

def Well (g : Layout) : Prop := g.code 0 = (0,0) ∧ g.pos 0 = 0 ∧
  ∀ x, (g.code x).1 < g.count ∧ (g.code x).2 < g.count

def Aligned (g : Layout) (a b : Config) : Prop :=
  b.status = .running ∧ b.state = a.state ∧
  b.head = 2*a.head + g.pos a.state ∧
  ∀ i, (b.tape (2*i), b.tape (2*i+1)) = g.code (a.tape i)

structure Frame where
  q : Nat
  x : Int
  digits : Bits
  out : List Nat

def cover (u : Tape) (h : Int) (xy : Bits) : Tape :=
  fun i => if i = h then xy.1 else if i = h+1 then xy.2 else u i

def showAt (u : Tape) (h : Int) (f : Frame) : Config :=
  ⟨f.q,h+f.x,cover u h f.digits,.running⟩

def localRead (f : Frame) : Nat :=
  if f.x=0 then f.digits.1 else f.digits.2

def localWrite (f : Frame) (a : Arm) (q : Nat) : Frame :=
  ⟨q, a.dir.move f.x, if f.x=0 then (a.write,f.digits.2) else (f.digits.1,a.write),
    f.out ++ a.pre.toList⟩

def probe (T : Table) (f : Frame) : Option Frame :=
  if f.x=0 ∨ f.x=1 then
    match T f.q (localRead f) with
    | none => none
    | some a => match a.next with
      | .halt => none
      | .work q => some (localWrite f a q)
  else none

def path (T : Table) (f : Frame) : Nat → Option Frame
  | 0 => some f
  | n+1 => (path T f n).bind (probe T)

def Exit (T : Table) (k : Nat) (f g : Frame) : Prop :=
  f.digits = g.digits ∧ f.out = g.out ∧
  ((f.q = g.q ∧ f.x = g.x) ∨
    (f.x ≠ 0 ∧ f.x ≠ 1 ∧
      ∃ d ∈ [Direction.left,Direction.right], d.move f.x = g.x ∧
        ∀ a ∈ List.range k, T f.q a = some ⟨a,d,.work g.q,none⟩))

instance (T : Table) (k : Nat) (f g : Frame) : Decidable (Exit T k f g) := by
  unfold Exit
  infer_instance

def checkExit (T : Table) (k : Nat) (g : Frame) : Option Frame → Bool
  | none => false
  | some f => decide (Exit T k f g)

def beginAt (g : Layout) (e : Entry) : Frame :=
  ⟨e.state,g.pos e.state,g.code e.read,[]⟩

def endAt (g : Layout) (a : Arm) (q : Nat) : Frame :=
  ⟨q,2 * a.dir.move 0 + g.pos q,g.code a.write,a.pre.toList⟩

def checkOne (T : Table) (g : Layout) (e : Entry) (n : Nat) : Bool :=
  match e.arm.next with
  | .halt => false
  | .work q => checkExit T g.count (endAt g e.arm q) (path T (beginAt g e) n)

def Checks (L : List Entry) (T : Table) (g : Layout) : Prop :=
  ∀ e ∈ L, ∃ n ∈ [2,3,4], checkOne T g e n = true

instance (L : List Entry) (T : Table) (g : Layout) : Decidable (Checks L T g) := by
  unfold Checks
  infer_instance

section Proof
variable {T : Table} {f f' : Frame} {k : Nat} {u : Tape} {h : Int}

theorem move_add (d : Direction) (p x : Int) :
    d.move (p + x) = p + d.move x := by
  cases d <;> simp [Direction.move] <;> omega

theorem physicalProbe (u : Tape) (h : Int) (hp : probe T f = some f') :
    (step T (showAt u h f)).1 = showAt u h f' ∧
    f.out ++ (step T (showAt u h f)).2 = f'.out := by
  unfold probe at hp
  split at hp
  next hx =>
    cases he : T f.q (localRead f) with
    | none => simp [he] at hp
    | some a =>
      cases hn : a.next with
      | halt => simp [he,hn] at hp
      | work q =>
        have E : localWrite f a q = f' := by simpa [he,hn] using hp
        subst f'
        have rd : (showAt u h f).tape (showAt u h f).head = localRead f := by
          rcases hx with hz|hz <;> simp [showAt,localRead,cover,hz] <;> omega
        have hh : T (showAt u h f).state ((showAt u h f).tape (showAt u h f).head) =
            some a := by rw [rd]; exact he
        rw [step_paid T rfl hh]
        have wr :
            (fun i => if i = h+f.x then a.write else cover u h f.digits i) =
              cover u h (localWrite f a q).digits := by
          funext i
          rcases hx with hz|hz <;> by_cases a0 : i=h <;> by_cases a1 : i=h+1 <;>
            first | omega | simp [localWrite,cover,hz,a0,a1,show h+1 ≠ h by omega,show h ≠ h+1 by omega]
        simp only [applyArm,hn,showAt,move_add]
        exact ⟨congrArg (fun t => Config.mk q (h+a.dir.move f.x) t .running) wr,rfl⟩
  next => contradiction

theorem physicalPath (u : Tape) (h : Int) {n : Nat} (hp : path T f n = some f') :
    (system T 0).advance (showAt u h f) n = showAt u h f' ∧
    f.out ++ (system T 0).wordFrom (showAt u h f) n = f'.out := by
  induction n generalizing f' with
  | zero =>
    change some f = some f' at hp
    cases hp
    exact ⟨rfl,List.append_nil _⟩
  | succ n ih =>
    obtain ⟨mid,p,r⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨a,b⟩ := ih p
    obtain ⟨x,y⟩ := physicalProbe u h r
    rw [WordEventSystem.advance,WordEventSystem.wordFrom,a,← List.append_assoc,b]
    exact ⟨x,y⟩

theorem physicalExit (hb : ∀ i, u i < k) (hx : Exit T k f f') :
    ∃ n ≤ 1, (system T 0).advance (showAt u h f) n = showAt u h f' ∧
      f.out ++ (system T 0).wordFrom (showAt u h f) n = f'.out := by
  obtain ⟨same,events,right⟩ := hx
  rcases right with ⟨q,x⟩|⟨n0,n1,d,_,move,all⟩
  · refine ⟨0,by decide,?_,?_⟩
    · change showAt u h f = showAt u h f'
      simp only [showAt,q,x,same]
    · exact (List.append_nil f.out).trans events
  · let c := showAt u h f
    have b : c.tape c.head < k := by
      simp only [c,showAt,cover]
      rw [if_neg (by omega),if_neg (by omega)]
      exact hb _
    have row : T c.state (c.tape c.head) = some ⟨c.tape c.head,d,.work f'.q,none⟩ :=
      all _ (List.mem_range.mpr b)
    have paid := step_paid T (c:=c) rfl row
    have sameTape : (fun i => if i = c.head then c.tape c.head else c.tape i) = c.tape := by
      funext i
      split
      next eq => rw [eq]
      next => rfl
    refine ⟨1,by decide,?_,?_⟩
    · change (step T c).1 = showAt u h f'
      rw [paid]
      simp only [applyArm]
      rw [sameTape]
      simp only [c,showAt,move_add,same,move]
    · change f.out ++ (step T c).2 = f'.out
      rw [paid]
      exact (List.append_nil _).trans events

end Proof

section Run
variable {T : Table} {L : List Entry} {g : Layout} {a b : Config}

theorem bounded (w : Well g) (r : Aligned g a b) : ∀ i, b.tape i < g.count := by
  intro i
  let j := i / 2
  have z := w.2.2 (a.tape j)
  rw [←r.2.2.2 j] at z
  have E : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
  rcases E with h|h
  · exact h.symm ▸ z.1
  · exact h.symm ▸ z.2

theorem atStart (r : Aligned g a b) :
    showAt b.tape (2*a.head) (beginAt g ⟨a.state,a.tape a.head,x⟩) = b := by
  obtain ⟨st,q,p,t⟩ := r
  have h : cover b.tape (2*a.head) (g.code (a.tape a.head)) = b.tape := by
    rw [←t a.head]
    funext i
    unfold cover
    split
    next e => rw [e]
    next =>
      split
      next e => rw [e]
      next => rfl
  change (⟨a.state, 2*a.head+g.pos a.state,cover b.tape (2*a.head) (g.code (a.tape a.head)),
    .running⟩ : Config) = b
  rw [h,←p,←q,←st]

theorem atEnd (r : Aligned g a b) {x : Arm} {j : Nat} (nxt : x.next = .work j) :
    Aligned g (applyArm a x).1 (showAt b.tape (2*a.head) (endAt g x j)) := by
  simp only [Aligned,applyArm,showAt,endAt,nxt]
  refine ⟨True.intro,True.intro,?_,?_⟩
  · cases x.dir <;> simp [Direction.move] <;> omega
  · intro i
    by_cases hi : i = a.head
    · subst i
      simp [cover,show 2*a.head+1 ≠ 2*a.head by omega]
    · simp only [cover,if_neg hi,if_neg (show 2*i ≠ 2*a.head by omega),
        if_neg (show 2*i+1 ≠ 2*a.head by omega),if_neg (show 2*i ≠ 2*a.head+1 by omega),
        if_neg (show 2*i+1 ≠ 2*a.head+1 by omega)]
      exact r.2.2.2 i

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

/-- Every single paid read on a correctly colored tape has a matching
    positive-duration physical block, even on an arbitrary exterior. -/
theorem one (w : Well g) (law : Checks L T g) (r : Aligned g a b)
    (p : Paid (ofEntries L) a) :
    ∃ t, 2 ≤ t ∧ t ≤ 5 ∧
      Aligned g (step (ofEntries L) a).1 ((system T 0).advance b t) ∧
      (system T 0).wordFrom b t = (step (ofEntries L) a).2 := by
  obtain ⟨live,paid⟩ := p
  cases row : ofEntries L a.state (a.tape a.head) with
  | none => simp [row] at paid
  | some x =>
    obtain ⟨m,hm,good⟩ := law _ (rowMem L row)
    have bounds : 2 ≤ m ∧ m ≤ 4 := by simp at hm; omega
    let e : Entry := ⟨a.state,a.tape a.head,x⟩
    unfold checkOne at good
    match hx : x.next with
    | .halt => simp [hx] at good
    | .work j =>
      have h : checkExit T g.count (endAt g x j) (path T (beginAt g e) m) = true := by
        simpa only [hx,e] using good
      cases heval : path T (beginAt g e) m with
      | none => simp [heval,checkExit] at h
      | some f =>
        have ex : Exit T g.count f (endAt g x j) := by
          simpa [heval,checkExit] using h
        obtain ⟨l,k⟩ := physicalPath b.tape (2*a.head) heval
        have init : showAt b.tape (2*a.head) (beginAt g e) = b := atStart r
        rw [init] at l k
        obtain ⟨s,hs,ls,ks⟩ := physicalExit (h:=2*a.head) (bounded w r) ex
        refine ⟨m+s,by omega,by omega,?_⟩
        rw [step_paid _ live row,WordEventSystem.advance_add,WordEventSystem.wordFrom_add,l,ls]
        refine ⟨atEnd r hx,?_⟩
        change [] ++ (system T 0).wordFrom b m = f.out at k
        rw [List.nil_append] at k
        rw [k]
        exact ks

theorem start (w : Well g) : Aligned g (Config.blank 0) (Config.blank 0) := by
  simp [Aligned,Config.blank,w.1,w.2.1]

theorem simulation (w : Well g) (law : Checks L T g)
    (paid : ∀ n, Paid (ofEntries L) ((system (ofEntries L) 0).run n)) (n : Nat) :
    ∃ t, 2*n ≤ t ∧ t ≤ 5*n ∧
      Aligned g ((system (ofEntries L) 0).run n) ((system T 0).run t) ∧
      (system T 0).emittedPrefix t = (system (ofEntries L) 0).emittedPrefix n := by
  induction n with
  | zero => exact ⟨0,by decide,by decide,start w,rfl⟩
  | succ n ih =>
    obtain ⟨t,a,b,h,e⟩ := ih
    obtain ⟨m,l,u,r,s⟩ := one w law h (paid n)
    refine ⟨t+m,by omega,by omega,?_⟩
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
    exact run_live_of_later T 0 (by omega : n ≤ t) h.1

end Run
end Z2TwoCells
#print axioms Z2TwoCells.one
#print axioms Z2TwoCells.recurrence
