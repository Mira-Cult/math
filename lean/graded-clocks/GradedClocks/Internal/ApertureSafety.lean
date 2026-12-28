import GradedClocks.Internal.Aperture
namespace Aperture

abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev Pred := V → Prop
structure Slot where
  real : Pred
  family : Pred → Pred

-- Total environments allow arbitrary dummy tails. No computation can
-- inspect an assignment. Only equality on paired roles is required.
abbrev Env := Nat → Slot
def push (G : Env) (X : Slot) : Env
  | 0 => X
  | i+1 => G i

def Role (G : Env) (c : Bool) (i : Nat) : Pred :=
  if c then (G i).family (G 0).real else (G i).real

def AtomOK (G : Env) (f : V) :=
  ∀ c i u, atom f = some (c,i,u) → Role G c i u

def Good (d : Nat) (op : I) (x : V) (Q : Pred) :=
  ∀ k, (∀ y, Q y → Stops (clock d) (.run y k)) → Stops (clock d) (.run x (op::k))

def Safe (d : Nat) (G : Env) : Nat → Pred
  | 0 => AtomOK G
  | h+1 => fun f => AtomOK G f ∧
    (∀ x, Safe d G h x → Good d (.call f) x (Safe d G h)) ∧
    (∀ X, Good d .opening f (Safe d (push G X) h))

variable {G D : Env} {m : Link} {r : Bool} {d h s t : Nat} {f : V}

theorem readSafe (hf : Safe d G h f) : AtomOK G f := by
  cases h with
  | zero => exact hf
  | succ => exact hf.1

def MatchRoles (G D : Env) (m : Link) (r : Bool) :=
  ∀ c i j, m.get r c i = some j →
    if c then (G i).family = (D j).family else (G i).real = (D j).real

structure Compat (G D : Env) (m : Link) (r : Bool) : Prop where
  fw : MatchRoles G D m r
  bw : MatchRoles D G m (!r)

theorem Compat.flip (a : Compat G D m r) : Compat D G m (!r) :=
  ⟨a.bw, by simp only [Bool.not_not]; exact a.fw⟩

theorem MatchRoles.lift {X Y : Slot} {p : Bool} (a : MatchRoles G D m r)
    (e : X.real = Y.real) (b : p = false → X.family = Y.family) :
    MatchRoles (push G X) (push D Y) (.lift p m) r := by
  intro c i j ij
  cases i with
  | zero =>
    cases c <;> cases p <;> simp [Link.get] at ij <;> subst j
    · exact e
    · exact e
    · exact b rfl
  | succ i =>
    simp [Link.get] at ij
    obtain ⟨w, hw, rfl⟩ := ij
    exact a c i w hw

theorem Compat.lift (a : Compat G D m r) (X : Slot) :
    Compat (push G X) (push D X) (.lift false m) r :=
  ⟨a.fw.lift rfl (fun _ => rfl), a.bw.lift rfl (fun _ => rfl)⟩

theorem shiftCompat (n : Nat) (e : ∀ i, G i = D (i+n)) : Compat G D (.shift n) false := by
  constructor
  · intro c i j h'
    simp [Link.get] at h'
    subst j
    rw [e]
    split <;> rfl
  · intro c i j h'
    simp [Link.get] at h'
    obtain ⟨hi,rfl⟩ := h'
    rw [e, Nat.sub_add_cancel (by omega)]
    split <;> rfl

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
        simp [Role] at M H ⊢
        exact M ▸ H
      · by_cases t0 : m.get r false 0 = some 0
        · simp [e,g,t0] at eq
          obtain ⟨rfl,rfl,rfl⟩ := eq
          have N := a.fw false 0 0 t0
          simp [Role] at M N H ⊢
          rwa [← M, ← N]
        · simp [e,g,t0] at eq

theorem guardSafe (a : Compat G D m r) (hs : h ≤ s) (ht : h ≤ t)
    (hf : Safe d G s f) : Safe d D t (.guard h m r f) := by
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
          exact hf.2.2 X (.transport h (.lift false m) r :: k)
            fun y hy => .next fun _ => post _ (ih (a.lift X) l u hy)

theorem install (hf : Safe d G (d+1) f) : Safe d G d (wrap d f) :=
  guardSafe (shiftCompat 0 fun _ => rfl) (Nat.le_succ _) (Nat.le_refl _) hf

theorem inspect (hf : Safe d G d f) : Safe d G (d+1) (wrap d f) :=
  guardSafe (shiftCompat 0 fun _ => rfl) (Nat.le_refl _) (Nat.le_succ _) hf

def realOnly (Y : Pred) : Slot := ⟨Y, fun _ _ => False⟩
def pivot (d : Nat) (T : Env) : Slot :=
  ⟨Safe d T d, fun Y => Safe d (push T (realOnly Y)) d⟩

inductive Scope (d : Nat) (T : Env) : Nat → Env → Env → Prop where
  | base : Scope d T 0 (push T (pivot d T)) T
  | ext {z G D} (p : Scope d T z G D) (X : Slot) :
      Scope d T (z+1) (push G X) (push D X)

variable {T : Env} {z : Nat}

theorem Scope.atPivot (p : Scope d T z G D) : G z = pivot d T := by
  induction p with
  | base => rfl
  | ext _ _ ih => exact ih

theorem Scope.insert (p : Scope d T z G D) : Compat T D (.shift z) false := by
  apply shiftCompat
  intro i
  induction p with
  | base => rfl
  | ext _ _ ih => exact ih

theorem Scope.blank (p : Scope d T z G D) : Compat D G (gap z) false := by
  induction p with
  | base => exact shiftCompat 1 fun _ => rfl
  | ext _ X ih => exact ih.lift X

def hitLink (c : Bool) (z : Nat) :=
  if c then Link.lift true (.shift (z-1)) else Link.shift z

theorem Scope.support (p : Scope d T z G D) (c : Bool) (ok : (c && z == 0) = false) :
    ∃ A, Role G c z = Safe d A d ∧ Compat A D (hitLink c z) false := by
  cases c with
  | false =>
    refine ⟨T, ?_, p.insert⟩
    simp [Role, p.atPivot, pivot]
  | true =>
    refine ⟨push T (realOnly (G 0).real), ?_, ?_⟩
    · simp only [Role, ite_true]
      exact congrArg (fun X : Slot => X.family (G 0).real) p.atPivot
    · cases p with
      | base => contradiction
      | ext q X =>
        exact ⟨q.insert.fw.lift rfl (by simp), q.insert.bw.lift rfl (by simp)⟩

theorem tagSafe {c i u} (hu : Role G c i u) : Safe d G d (wrap d (.tag c i u)) := by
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

theorem hitSafe (p : Scope d T z G D) (c : Bool) (hf : Safe d (side r G D) d f)
    (k : List I) (post : ∀ y, Safe d (side r D G) d y → Stops (clock d) (.run y k)) :
    Stops (clock d) (hit d z r c f k) := by
  cases e : c && z == 0 with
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

theorem menu (d h a : Nat) :
    (clock d).decide h a = .blank ∨
    (∃ c, (clock d).decide h a = .hit c) ∨
    (∃ n, h = n+1 ∧ ((clock d).decide h a = .arrow n n ∨
                      (clock d).decide h a = .paired n)) := by
  cases h with
  | zero =>
    simp only [clock, ite_true]
    rcases show a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 by omega with e|e|e <;> simp [e]
  | succ n =>
    simp only [clock, Nat.succ_ne_zero, ite_false]
    rcases show a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 by omega with e|e|e|e|e <;>
      simp [e]

theorem wireSafe (h : Nat) (p : Scope d T z G D) (r : Bool)
    (hf : Safe d (side r G D) d f) : Good d (.wire h z r) f (Safe d (side r D G) d) := by
  induction h using Nat.strongRecOn generalizing z G D r f with
  | ind h ih =>
    intro k post
    apply Stops.next
    intro a
    simp only [step]
    rcases menu d h a with e|⟨c,e⟩|⟨n,rfl,e⟩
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
          have inv : Safe d (side (!r) G D) d x := by cases r <;> exact hx
          apply sub p (!r) inv (.call (wrap d f) :: .wire n z r :: l)
          intro y hy
          have back : Safe d (side r G D) d y := by cases r <;> exact hy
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

def Pool (d : Nat) (G : Env) (l : List V) := ∀ x ∈ l, Safe d G d x

theorem pickSafe {l : List V} (hl : Pool d G l) (i : Nat) (k : List I)
    (post : ∀ y, Safe d G d y → Stops (clock d) (.run y k)) :
    Stops (clock d) (pick l i k) := by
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

theorem buildSafe (n : Nat) {l : List V} (hl : Pool d G l) (x : V) :
    Good d (.build n l) x (Safe d G d) := by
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
        have ext : Pool d G (y::l) := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl|h'
          · exact hy
          · exact hl _ h'
        exact .next fun _ => ih ext y j cont
      · intro Y j cont
        have ext : Pool d (push G Y) (l.map (.guard d (.shift 1) false)) := by
          intro w hw
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
          exact guardSafe (shiftCompat 1 fun _ => rfl) (Nat.le_refl _) (Nat.le_refl _) (hl v hv)
        exact .next fun _ => ih ext (.clos n l) j cont
    · exact ih hl x (.second n l :: k) fun y hy => .next fun _ =>
        ih hl y (.call (wrap d y) :: k) fun w hw => (inspect hy).2.1 w hw k post
    · exact ih hl x (.unseal :: .wire d 0 false :: k) fun y hy => .next fun _ =>
        (inspect hy).2.2 (pivot d G) (.wire d 0 false :: k)
          fun _ hw => wireSafe d (.base (T := G)) false hw k post
    · exact ih hl x (.unseal :: .transport d (gap 1) true :: k) fun y hy => .next fun _ =>
        (inspect hy).2.2 (G 0) (.transport d (gap 1) true :: k) fun _ hw =>
          .next fun _ => post _ (guardSafe (replayCompat G).flip (Nat.le_refl _) (Nat.le_refl _) hw)

theorem loopSafe (n : Nat) {x : V} (hf : Safe d G d f) (hx : Safe d G d x) :
    Good d (.loop n f) x (Safe d G d) := by
  induction n generalizing x with
  | zero =>
    intro k post
    exact .next fun _ => post x hx
  | succ n ih =>
    intro k post
    exact .next fun _ => (inspect hf).2.1 x hx (.loop n f :: k) fun _ hy => ih hy k post

theorem numSafeAux (n : Nat) (b : Bool)
    (copy : b = true → ∀ D, Safe d D d (wrap d (.num n false))) : Safe d G d (wrap d (.num n b)) := by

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

theorem numSafe (n : Nat) (b : Bool) : Safe d G d (wrap d (.num n b)) :=
  numSafeAux n b fun _ _ => numSafeAux n false (by simp)

def Ground (d : Nat) : Pred
  | .endMark => True
  | .gate f => ∀ x k, Stops (clock d) (.run x (.ask f :: k))
  | _ => False

def outside (d : Nat) : Env := fun _ => realOnly (Ground d)

theorem observeSafe (hf : Safe d (outside d) d f) (k : List I) :
    Stops (clock d) (.run f (.observe :: k)) := by
  apply Stops.next
  intro _
  simp only [step,clock]
  cases a : atom (wrap d f) with
  | none => exact .blocked
  | some v =>
    obtain ⟨c,i,u⟩ := v
    cases c with
    | true => exact .blocked
    | false =>
      cases i with
      | succ => exact .blocked
      | zero =>
        have h0 : Ground d u := (inspect hf).1 false 0 u a
        cases u with
        | endMark => exact .done _
        | gate g => exact h0 f k
        | _ => exact .blocked

theorem dotSafe : Safe d (outside d) d (wrap d .dot) := by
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
    change Ground d (.gate g)
    intro x j
    exact .next fun n => (inspect hg).2.1 _ (numSafe n true) (.observe :: j)
      fun _ hy => observeSafe hy j
  · intro X k _
    exact .next fun _ => .blocked

theorem clockStops (d : Nat) : Stops (clock d) start := by
  have pool : Pool d (outside d) [wrap d .dot] := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact dotSafe
  exact .next fun n => buildSafe n pool .dot [.observe] fun _ hy => observeSafe hy []

#print axioms clockStops
end Aperture
