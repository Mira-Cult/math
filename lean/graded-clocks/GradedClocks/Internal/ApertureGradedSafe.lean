import GradedClocks.Internal.ApertureGraded

/-! Unrestricted safety. Each slot has components of every finite grade.
The launch fixes the greatest grade that the clock can select; the
predicates below are proof data, not part of the runtime. -/
namespace Aperture.Graded

abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev Pred := V → Prop
def Carrier : Nat → Type
  | 0 => Pred
  | j + 1 => Carrier j → Pred

abbrev Slot := (j : Nat) → Carrier j

-- Total environments allow arbitrary dummy tails. No computation can
-- inspect an assignment. Only equality on paired roles is required.
abbrev Env := Nat → Slot
def push (G : Env) (X : Slot) : Env
  | 0 => X
  | i+1 => G i

def Role (G : Env) : Nat → Nat → Pred
  | 0, i => G i 0
  | j+1, i => G i (j+1) (G 0 j)

def AtomOK (G : Env) (f : V) :=
  ∀ c i u, atom f = some (c,i,u) → Role G c i u

def Good (gMax d : Nat) (op : I) (x : V) (Q : Pred) :=
  ∀ k, (∀ y, Q y → Stops (clock gMax d) (.run y k)) → Stops (clock gMax d) (.run x (op::k))

def Safe (gMax d : Nat) (G : Env) : Nat → Pred
  | 0 => AtomOK G
  | h+1 => fun f => AtomOK G f ∧
    (∀ x, Safe gMax d G h x → Good gMax d (.call f) x (Safe gMax d G h)) ∧
    (∀ X, Good gMax d .opening f (Safe gMax d (push G X) h))

variable {gMax : Nat} {G D : Env} {m : Link} {r : Bool} {d h s t : Nat} {f : V}

theorem readSafe (hf : Safe gMax d G h f) : AtomOK G f := by
  cases h with
  | zero => exact hf
  | succ => exact hf.1

def MatchRoles (G D : Env) (m : Link) (r : Bool) :=
  ∀ c i j, m.get r c i = some j →
    G i c = D j c

structure Compat (G D : Env) (m : Link) (r : Bool) : Prop where
  fw : MatchRoles G D m r
  bw : MatchRoles D G m (!r)

theorem Compat.flip (a : Compat G D m r) : Compat D G m (!r) :=
  ⟨a.bw, by simp only [Bool.not_not]; exact a.fw⟩

theorem MatchRoles.lift {X Y : Slot} {p : Option Nat} (a : MatchRoles G D m r)
    (e : ∀ c, (p = none ∨ p = some c) → X c = Y c) :
    MatchRoles (push G X) (push D Y) (.lift p m) r := by
  intro c i j ij
  cases i with
  | zero =>
    cases p with
    | none =>
      simp [Link.get] at ij
      subst j
      exact e c (.inl rfl)
    | some b =>
      by_cases h : b = c
      · subst b
        simp [Link.get] at ij
        subst j
        exact e c (.inr rfl)
      · simp [Link.get,h] at ij
  | succ i =>
    simp [Link.get] at ij
    obtain ⟨w, hw, rfl⟩ := ij
    exact a c i w hw

theorem Compat.lift (a : Compat G D m r) (X : Slot) :
    Compat (push G X) (push D X) (.lift none m) r :=
  ⟨a.fw.lift (fun _ _ => rfl), a.bw.lift (fun _ _ => rfl)⟩

theorem shiftCompat (n : Nat) (e : ∀ i, G i = D (i+n)) : Compat G D (.shift n) false := by
  constructor
  · intro c i j h'
    simp [Link.get] at h'
    subst j
    rw [e]
  · intro c i j h'
    simp [Link.get] at h'
    obtain ⟨hi,rfl⟩ := h'
    rw [e, Nat.sub_add_cancel (by omega)]

theorem atomGuard (a : Compat G D m r) (hf : AtomOK G f) :
    AtomOK D (.guard h m r f) := by
  intro c j u eq
  simp only [atom] at eq
  cases e : atom f with
  | none => simp [e] at eq
  | some v =>
    obtain ⟨b,i,w⟩ := v
    cases g : m.get r b i with
    | none => simp [e, g] at eq
    | some l =>
      have H := hf b i w e
      have M := a.fw b i l g
      cases b
      · simp [e,g] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        simp [Role] at H ⊢
        exact M ▸ H
      case succ t =>
        by_cases t0 : m.get r t 0 = some 0
        · simp [e,g,t0] at eq
          obtain ⟨rfl,rfl,rfl⟩ := eq
          have N := a.fw t 0 0 t0
          simp [Role] at H ⊢
          rwa [← M, ← N]
        · simp [e,g,t0] at eq

theorem guardSafe (a : Compat G D m r) (hs : h ≤ s) (ht : h ≤ t)
    (hf : Safe gMax d G s f) : Safe gMax d D t (.guard h m r f) := by
  induction h generalizing G D m r s t f with
  | zero =>
    cases t with
    | zero => exact atomGuard a (readSafe hf)
    | succ =>
      refine ⟨atomGuard a (readSafe hf), ?_, ?_⟩
      · intro x _ k _
        exact .next fun _ => .blocked
      · intro X k _
        exact .next fun _ => .blocked
  | succ h ih =>
    cases s with
    | zero => omega
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        have l := Nat.le_of_succ_le_succ hs
        have u := Nat.le_of_succ_le_succ ht
        refine ⟨atomGuard a (readSafe hf), ?_, ?_⟩
        · intro x hx k post
          apply Stops.next
          intro _
          exact hf.2.1 _ (ih a.flip u l hx) (.transport h m r :: k)
            fun y hy => .next fun _ => post _ (ih a l u hy)
        · intro X k post
          apply Stops.next
          intro _
          exact hf.2.2 X (.transport h (.lift none m) r :: k)
            fun y hy => .next fun _ => post _ (ih (a.lift X) l u hy)

theorem install (hf : Safe gMax d G (d+1) f) : Safe gMax d G d (wrap d f) :=
  guardSafe (shiftCompat 0 fun _ => rfl) (Nat.le_succ _) (Nat.le_refl _) hf

theorem inspect (hf : Safe gMax d G d f) : Safe gMax d G (d+1) (wrap d f) :=
  guardSafe (shiftCompat 0 fun _ => rfl) (Nat.le_refl _) (Nat.le_succ _) hf

def empty : (j : Nat) → Carrier j
  | 0 => fun _ => False
  | _+1 => fun _ _ => False

def only (j : Nat) (Y : Carrier j) : Slot :=
  fun c => if h : j = c then h ▸ Y else empty c

@[simp] theorem onlyHere (j : Nat) (Y : Carrier j) : only j Y j = Y := by
  simp [only]

def pivot (gMax d : Nat) (T : Env) : Slot
  | 0 => Safe gMax d T d
  | j+1 => fun Y => Safe gMax d (push T (only j Y)) d

inductive Scope (gMax d : Nat) (T : Env) : Nat → Env → Env → Prop where
  | base : Scope gMax d T 0 (push T (pivot gMax d T)) T
  | ext {z G D} (p : Scope gMax d T z G D) (X : Slot) :
      Scope gMax d T (z+1) (push G X) (push D X)

variable {T : Env} {z : Nat}

theorem Scope.atPivot (p : Scope gMax d T z G D) : G z = pivot gMax d T := by
  induction p with
  | base => rfl
  | ext _ _ ih => exact ih

theorem Scope.insert (p : Scope gMax d T z G D) : Compat T D (.shift z) false := by
  apply shiftCompat
  intro i
  induction p with
  | base => rfl
  | ext _ _ ih => exact ih

theorem Scope.blank (p : Scope gMax d T z G D) : Compat D G (gap z) false := by
  induction p with
  | base => exact shiftCompat 1 fun _ => rfl
  | ext _ X ih => exact ih.lift X

def hitLink (c : Nat) (z : Nat) :=
  if c != 0 then Link.lift (some (c-1)) (.shift (z-1)) else Link.shift z

theorem Scope.support (p : Scope gMax d T z G D) (c : Nat) (ok : (c != 0 && z == 0) = false) :
    ∃ A, Role G c z = Safe gMax d A d ∧ Compat A D (hitLink c z) false := by
  cases c with
  | zero =>
    refine ⟨T, ?_, p.insert⟩
    simp [Role, p.atPivot, pivot]
  | succ j =>
    refine ⟨push T (only j (G 0 j)), ?_, ?_⟩
    · simp [Role]
      exact congrArg (fun X : Slot => X (j+1) (G 0 j)) p.atPivot
    · cases p with
      | base => contradiction
      | ext q X =>
        have E : ∀ c, (some j = none ∨ some j = some c) → only j (X j) c = X c := by
          intro c h
          have h' : j = c := by simpa using h
          subst c; exact onlyHere j (X j)
        exact ⟨q.insert.fw.lift E, q.insert.bw.lift (fun c h => (E c h).symm)⟩

theorem tagSafe {c i u} (hu : Role G c i u) : Safe gMax d G d (wrap d (.tag c i u)) := by
  apply install
  refine ⟨?_, ?_, ?_⟩
  · intro b j w eq
    simp [atom] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact hu
  · intro x _ k _
    exact .next fun _ => .blocked
  · intro X k _
    exact .next fun _ => .blocked

def side (r : Bool) (G D : Env) := if r then D else G

theorem hitSafe (p : Scope gMax d T z G D) (c : Nat) (hf : Safe gMax d (side r G D) d f)
    (k : List I) (post : ∀ y, Safe gMax d (side r D G) d y → Stops (clock gMax d) (.run y k)) :
    Stops (clock gMax d) (hit d z r c f k) := by
  cases e : c != 0 && z == 0 with
  | true => simp [hit,e]; exact .blocked
  | false =>
    obtain ⟨A,role,mch⟩ := p.support c e
    simp only [hit,e,Bool.false_eq_true,ite_false]
    cases r
    · cases a : atom (wrap d f) with
      | none => exact .blocked
      | some v =>
        obtain ⟨b,i,u⟩ := v
        by_cases test : (b == c && i == z) = true
        · simp at test
          obtain ⟨rfl,rfl⟩ := test
          have hu : Role G b i u := (inspect hf).1 b i u a
          rw [role] at hu
          simp only [beq_self_eq_true,Bool.and_self,ite_true]
          cases saved u with
          | true => exact post _ (guardSafe mch (Nat.le_refl _) (Nat.le_refl _) hu)
          | false => exact .blocked
        · simp only [test]
          exact .blocked
    · apply post
      apply tagSafe
      change Role G c z _
      rw [role]
      exact guardSafe mch.flip (Nat.le_refl _) (Nat.le_refl _) hf

theorem menu (gMax d h a : Nat) :
    (clock gMax d).decide h a = .blank ∨
    (∃ c, (clock gMax d).decide h a = .hit c) ∨
    (∃ n, h = n+1 ∧ ((clock gMax d).decide h a = .arrow n n ∨
                      (clock gMax d).decide h a = .paired n)) := by
  cases a with
  | zero => exact .inl (by cases h <;> rfl)
  | succ u =>
    cases h with
    | zero => exact .inr (.inl ⟨_,rfl⟩)
    | succ n =>
      match u with
      | 0 => exact .inr (.inr ⟨n,rfl,.inl rfl⟩)
      | 1 => exact .inr (.inr ⟨n,rfl,.inr rfl⟩)
      | _+2 => exact .inr (.inl ⟨_,rfl⟩)

theorem wireSafe (h : Nat) (p : Scope gMax d T z G D) (r : Bool)
    (hf : Safe gMax d (side r G D) d f) : Good gMax d (.wire h z r) f (Safe gMax d (side r D G) d) := by
  induction h using Nat.strongRecOn generalizing z G D r f with
  | ind h ih =>
    intro k post
    apply Stops.next
    intro a
    simp only [step]
    rcases menu gMax d h a with e|⟨c,e⟩|⟨n,rfl,e⟩
    · rw [e]
      cases r
      · exact post _ (guardSafe p.blank.flip (Nat.le_refl _) (Nat.le_refl _) hf)
      · exact post _ (guardSafe p.blank (Nat.le_refl _) (Nat.le_refl _) hf)
    · rw [e]
      exact hitSafe p c hf k post
    · have sub := @ih n (Nat.lt_succ_self n)
      rcases e with e|e <;> rw [e] <;> apply post <;> apply install
      · refine ⟨by intro _ _ _ eq; contradiction, ?_, ?_⟩
        · intro x hx l next
          apply Stops.next
          intro _
          have inv : Safe gMax d (side (!r) G D) d x := by cases r <;> exact hx
          apply sub p (!r) inv (.call (wrap d f) :: .wire n z r :: l)
          intro y hy
          have back : Safe gMax d (side r G D) d y := by cases r <;> exact hy
          exact (inspect hf).2.1 y back (.wire n z r :: l)
            fun _ hu => sub p r hu l next
        · intro X l _
          exact .next fun _ => .blocked
      · refine ⟨by intro _ _ _ eq; contradiction, ?_, ?_⟩
        · intro x _ l _
          exact .next fun _ => .blocked
        · intro X l next
          apply Stops.next
          intro _
          apply (inspect hf).2.2 X (.wire n (z+1) r :: l)
          intro y hy
          cases r
          · exact sub (p.ext X) false hy l next
          · exact sub (p.ext X) true hy l next

def Pool (gMax d : Nat) (G : Env) (l : List V) := ∀ x ∈ l, Safe gMax d G d x

theorem pickSafe {l : List V} (hl : Pool gMax d G l) (i : Nat) (k : List I)
    (post : ∀ y, Safe gMax d G d y → Stops (clock gMax d) (.run y k)) :
    Stops (clock gMax d) (pick l i k) := by
  unfold pick
  cases e : l[i]? with
  | none => exact .blocked
  | some y => exact post y (hl y (List.mem_of_getElem? e))

theorem replayCompat (G : Env) : Compat G (push G (G 0)) (gap 1) false := by
  let tail : Env := fun i => G (i+1)
  have eq : push tail (G 0) = G := by funext i; cases i <;> rfl
  have a : Compat tail G (.shift 1) false := shiftCompat 1 fun _ => rfl
  have b := a.lift (G 0)
  rwa [eq] at b

theorem buildSafe (n : Nat) {l : List V} (hl : Pool gMax d G l) (x : V) :
    Good gMax d (.build n l) x (Safe gMax d G d) := by
  induction n generalizing G l x with
  | zero =>
    intro k post
    exact .next fun a => pickSafe hl (a % l.length) k post
  | succ n ih =>
    intro k post
    apply Stops.next
    intro a
    simp only [step,clock]
    rcases show a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 by omega with e|e|e|e|e <;>
      rw [e]
    · exact pickSafe hl (a/5 % l.length) k post
    · apply post
      apply install
      refine ⟨by intro _ _ _ eq; contradiction, ?_, ?_⟩
      · intro y hy j cont
        have ext : Pool gMax d G (y::l) := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl|h'
          · exact hy
          · exact hl _ h'
        exact .next fun _ => ih ext y j cont
      · intro Y j cont
        have ext : Pool gMax d (push G Y) (l.map (.guard d (.shift 1) false)) := by
          intro w hw
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
          exact guardSafe (shiftCompat 1 fun _ => rfl) (Nat.le_refl _) (Nat.le_refl _) (hl v hv)
        exact .next fun _ => ih ext (.clos n l) j cont
    · exact ih hl x (.second n l :: k) fun y hy => .next fun _ =>
        ih hl y (.call (wrap d y) :: k) fun w hw => (inspect hy).2.1 w hw k post
    · exact ih hl x (.unseal :: .wire d 0 false :: k) fun y hy => .next fun _ =>
        (inspect hy).2.2 (pivot gMax d G) (.wire d 0 false :: k)
          fun _ hw => wireSafe d (.base (T := G)) false hw k post
    · exact ih hl x (.unseal :: .transport d (gap 1) true :: k) fun y hy => .next fun _ =>
        (inspect hy).2.2 (G 0) (.transport d (gap 1) true :: k) fun _ hw =>
          .next fun _ => post _ (guardSafe (replayCompat G).flip (Nat.le_refl _) (Nat.le_refl _) hw)

theorem loopSafe (n : Nat) {x : V} (hf : Safe gMax d G d f) (hx : Safe gMax d G d x) :
    Good gMax d (.loop n f) x (Safe gMax d G d) := by
  induction n generalizing x with
  | zero =>
    intro k post
    exact .next fun _ => post x hx
  | succ n ih =>
    intro k post
    exact .next fun _ => (inspect hf).2.1 x hx (.loop n f :: k) fun _ hy => ih hy k post

theorem numSafeAux (n : Nat) (b : Bool)
    (copy : b = true → ∀ D, Safe gMax d D d (wrap d (.num n false))) : Safe gMax d G d (wrap d (.num n b)) := by

    apply install
    refine ⟨by intro _ _ _ eq; contradiction, ?_, ?_⟩
    · intro g hg k post
      apply Stops.next
      intro _
      apply post
      apply install
      refine ⟨by intro _ _ _ eq; contradiction, ?_, ?_⟩
      · intro x hx j cont
        exact .next fun _ => loopSafe n hg hx j cont
      · intro X j _
        exact .next fun _ => .blocked
    · intro X k post
      cases b
      · exact .next fun _ => .blocked
      · exact .next fun _ => post _ (copy rfl _)

theorem numSafe (n : Nat) (b : Bool) : Safe gMax d G d (wrap d (.num n b)) :=
  numSafeAux n b fun _ _ => numSafeAux n false (by simp)

def Ground (gMax d : Nat) : Pred
  | .endMark => True
  | .gate f => ∀ x k, Stops (clock gMax d) (.run x (.ask f :: k))
  | _ => False

def outside (gMax d : Nat) : Env := fun _ => only 0 (Ground gMax d)

theorem observeSafe (hf : Safe gMax d (outside gMax d) d f) (k : List I) :
    Stops (clock gMax d) (.run f (.observe :: k)) := by
  apply Stops.next
  intro _
  simp only [step,clock]
  cases a : atom (wrap d f) with
  | none => exact .blocked
  | some v =>
    obtain ⟨c,i,u⟩ := v
    cases c with
    | succ => exact .blocked
    | zero =>
      cases i with
      | succ => exact .blocked
      | zero =>
        have h0 : Ground gMax d u := (inspect hf).1 0 0 u a
        cases u with
        | endMark => exact .done _
        | gate g => exact h0 f k
        | _ => exact .blocked

theorem dotSafe : Safe gMax d (outside gMax d) d (wrap d .dot) := by
  apply install
  refine ⟨?_, ?_, ?_⟩
  · intro c i u eq
    simp [atom] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact True.intro
  · intro g hg k post
    apply Stops.next
    intro _
    apply post
    apply tagSafe
    change Ground gMax d (.gate g)
    intro x j
    exact .next fun n => (inspect hg).2.1 _ (numSafe n true) (.observe :: j)
      fun _ hy => observeSafe hy j
  · intro X k _
    exact .next fun _ => .blocked

theorem clockStops (gMax d : Nat) : Stops (clock gMax d) start := by
  have pool : Pool gMax d (outside gMax d) [wrap d .dot] := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact dotSafe
  exact .next fun n => buildSafe n pool .dot [.observe] fun _ hy => observeSafe hy []

end Aperture.Graded

namespace Aperture.Graded

/- Under a new proper Y, the previously pinned V is now at age one.
   This is the body of λV.V (F X), where X and F are older captures. -/
def pin2 (z : Nat) : Link := .lift none (.lift (some 1) (.shift z))
def pin1 (z : Nat) : Link := .lift none (.lift (some 0) (.shift z))
def boxV : V := .tag 1 1 .dot
def guarded (d : Nat) (m : Link) (r : Bool) (x : V) := atom (.guard d m r x)

theorem secondPin (z d : Nat) (r : Bool) :
    guarded d (pin2 z) r boxV = some (1,1,.dot) ∧
    guarded d (pin1 z) r boxV = none ∧
    guarded d (.lift (some 1) (.lift (some 1) (.shift z))) r boxV = none := by
  constructor
  · rfl
  constructor <;> rfl

theorem olderPivot (z d i : Nat) (c : Nat) :
    guarded d (pin2 z) false (.tag c (i+2) .dot) = some (c,i+2+z,.dot) ∧
    guarded d (pin2 z) true (.tag c (i+2+z) .dot) = some (c,i+2,.dot) := by
  have e : i + 2 + z = i + z + 2 := by omega
  rw [e]
  simp [guarded, atom,pin2, Link.get, show ¬ i + z < z by omega]

theorem activeReturn (d z : Nat) (x : V) (k : List I) :
    hit d (z+1) false 2 (.tag 2 (z+1) (.guard d (.shift 0) false x)) k =
      .run (.guard d (.lift (some 1) (.shift z)) false (.guard d (.shift 0) false x)) k := by
  simp [hit,atom,wrap,Link.get,saved]

theorem activeSend (d z : Nat) (x : V) (k : List I) :
    hit d (z+1) true 2 x k =
      .run (wrap d (.tag 2 (z+1) (.guard d (.lift (some 1) (.shift z)) true x))) k := by
  rfl

theorem noPositiveZero (d j : Nat) (r : Bool) (x : V) (k : List I) :
    hit d 0 r (j+1) x k = .blocked := by rfl

end Aperture.Graded
