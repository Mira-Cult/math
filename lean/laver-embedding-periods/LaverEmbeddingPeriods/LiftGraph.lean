import LaverEmbeddingPeriods.TraceCritical

/-! Eliminate supplied lifted elementary graph by actual formula
relativization under a finite block of graph-linked variables. -/
set_option autoImplicit false

namespace LaverCopy.SetImage
universe u
variable {V : Type u} {m : V → V → Prop} {d : V → V → V} {S T : V}
  {A B g : V} {F G K : V → V}

def allGraph : Form :=
  .all (.imp (.mem 0 1) (.ex (.and (.mem 0 3)
     (.and (hit 4 1 0) (.all (.imp (hit 5 2 0) (.eq 0 1)))))))

/-- Existence and uniqueness as a single pure formula; the witness
is not a new external parameter. -/
def Total (m : V → V → Prop) (d : V → V → V) (A B g : V) :=
  ∀ x, m x A → ∃ y, m y B ∧ (∀ z, m (pair d x z) g ↔ z=y)

theorem total_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (ha : m (σ 0) S) (hb : m (σ 1) S) (hg : m (σ 2) S) :
    Sat m S σ allGraph ↔ Total m d (σ 0) (σ 1) (σ 2) := by
  change (∀ x, m x S → m x (σ 0) → ∃ y, m y S ∧ m y (σ 1) ∧
    Hit m S (σ 2) x y ∧ ∀ z, m z S → Hit m S (σ 2) x z → z=y) ↔ _
  constructor
  · intro h x xa
    have xs := tr _ ha _ xa
    obtain ⟨y,ys,yb,hy,uniq⟩ := h _ xs xa
    refine ⟨y,yb,fun z => ⟨?_,?_⟩⟩
    · intro hz
      have zs := pair_right dbl tr hg hz
      exact uniq z zs ((abs_hit ext dbl tr hg xs zs).mpr hz)
    · intro eq
      rw [eq]; exact (abs_hit ext dbl tr hg xs ys).mp hy
  · intro h x xs xa
    obtain ⟨y,yb,u⟩ := h x xa
    have ys := tr _ hb _ yb
    exact ⟨y,ys,yb,(abs_hit ext dbl tr hg xs ys).mpr ((u y).mpr rfl),
      fun z zs hz => (u z).mp ((abs_hit ext dbl tr hg xs zs).mp hz)⟩

theorem Elementary.lift_graph (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) (bS : m B S) (gS : m g S) (f : Graph m d A g G)
    (maps : ∀ x, m x A → m (G x) B) :
    ∃ K, Graph m d (F A) (F g) K ∧ ∀ x, m x (F A) → m (K x) (F B) := by
  have t : Total m d A B g := fun x xa => ⟨G x,maps x xa,f x xa⟩
  have h := (total_code ext dbl src (triple A B g) aS bS gS).mpr t
  have y := (E.2 allGraph _ (triple_in aS bS gS)).mp h
  have out : Total m d (F A) (F B) (F g) :=
    (total_code ext dbl tgt (fun i => F (triple A B g i))
      (E.1 _ aS) (E.1 _ bS) (E.1 _ gS)).mp y
  classical
  let K : V → V := fun x => if u : m x (F A) then Classical.choose (out x u) else F B
  refine ⟨K,?_,?_⟩
  · intro x xa
    unfold K
    rw [dite_eq_left xa]
    exact (Classical.choose_spec (out x xa)).2
  · intro x xa
    unfold K
    rw [dite_eq_left xa]
    exact (Classical.choose_spec (out x xa)).1

/-- Re-index free variables while reserving the newly bound index. -/
def raise (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i+1

def domain (S : V) (σ : Nat → V) : Option Nat → V
  | none => S
  | some i => σ i

def localTo (m : V → V → Prop) (S : V) (σ : Nat → V) : Option Nat → Prop
  | none => True
  | some i => m (σ i) S

def check : Option Nat → Form
  | none => .eq 0 0
  | some i => .mem 0 (i+1)

def scope : Form → Option Nat → (Nat → Nat) → Form
  | .mem i k, _, ρ => .mem (ρ i) (ρ k)
  | .eq i k, _, ρ => .eq (ρ i) (ρ k)
  | .and a b,t,ρ => .and (scope a t ρ) (scope b t ρ)
  | .or a b,t,ρ => .or (scope a t ρ) (scope b t ρ)
  | .imp a b,t,ρ => .imp (scope a t ρ) (scope b t ρ)
  | .bi a b,t,ρ => .bi (scope a t ρ) (scope b t ρ)
  | .all a,t,ρ => .all (.imp (check t) (scope a (t.map Nat.succ) (raise ρ)))
  | .ex a,t,ρ => .ex (.and (check t) (scope a (t.map Nat.succ) (raise ρ)))

theorem scope_code (tr : Transitive m S) (p : Form) (σ : Nat → V)
    (t : Option Nat) (ρ : Nat → Nat) (valid : localTo m S σ t) :
    Sat m S σ (scope p t ρ) ↔ Sat m (domain S σ t) (fun i => σ (ρ i)) p := by
  induction p generalizing σ t ρ with
  | mem => rfl
  | eq => rfl
  | and a b h k => exact and_congr (h _ _ _ valid) (k _ _ _ valid)
  | or a b h k => exact or_congr (h _ _ _ valid) (k _ _ _ valid)
  | imp a b h k => exact imp_congr (h _ _ _ valid) (k _ _ _ valid)
  | bi a b h k => exact iff_congr (h _ _ _ valid) (k _ _ _ valid)
  | all a h | ex a h =>
    have sub : Sub m (domain S σ t) S := by
      cases t with
      | none => exact incl _
      | some i => exact tr _ valid
    have checked (x : V) (xs : m x S) :
        Sat m S (push x σ) (check t) ↔ m x (domain S σ t) := by
      cases t with
      | none => exact ⟨fun _ => xs,fun _ => rfl⟩
      | some i => rfl
    have down (x : V) :
        Sat m S (push x σ) (scope a (t.map Nat.succ) (raise ρ)) ↔
        Sat m (domain S σ t) (push x (fun i => σ (ρ i))) a := by
      have keep : localTo m S (push x σ) (t.map Nat.succ) := by cases t <;> exact valid
      have dm : domain S (push x σ) (t.map Nat.succ)=domain S σ t := by cases t <;> rfl
      have shift : (fun i => push x σ (raise ρ i)) = push x (fun i => σ (ρ i)) := by
        funext i; cases i <;> rfl
      rw [h _ _ _ keep,dm,shift]
    simp only [scope,Sat]
    first
    | exact ⟨fun h x hx => (down x).mp (h x (sub _ hx) ((checked _ (sub _ hx)).mpr hx)),
             fun h x xs yes => (down x).mpr (h x ((checked x xs).mp yes))⟩
    | constructor
      · rintro ⟨x,xs,q,pf⟩
        exact ⟨x,(checked x xs).mp q,(down x).mp pf⟩
      · rintro ⟨x,xs,pf⟩
        exact ⟨x,sub _ xs,(checked x (sub _ xs)).mpr xs,(down x).mpr pf⟩

/-- A safe positive-bound precursor. At a binder it can overestimate by one. -/
def arity : Form → Nat
  | .mem i j | .eq i j => max (i+1) (j+1)
  | .and a b | .or a b | .imp a b | .bi a b => max (arity a) (arity b)
  | .all a | .ex a => arity a

theorem sat_congr (p : Form) {σ τ : Nat → V}
    (eq : ∀ i, i < arity p → σ i=τ i) : Sat m S σ p ↔ Sat m S τ p := by
  induction p generalizing σ τ with
  | mem i j | eq i j =>
      simp only [arity] at eq
      simp only [Sat,eq i (by omega),eq j (by omega)]
  | and a b l r | or a b l r | imp a b l r | bi a b l r =>
      simp only [arity] at eq
      have a' := l (σ:=σ) (τ:=τ) (fun i hi => eq i (by omega))
      have b' := r (σ:=σ) (τ:=τ) (fun i hi => eq i (by omega))
      simp only [Sat,a',b']
  | all a l | ex a l =>
      simp only [arity] at eq
      have h (x : V) : Sat m S (push x σ) a ↔ Sat m S (push x τ) a := by
        apply l; intro i hi
        cases i with
        | zero => rfl
        | succ k => exact eq k (by omega)
      simp only [Sat,h]

def dest (whole : Bool) (S B : V) := if whole then S else B

def channel (wire : Bool) (m : V → V → Prop) (d : V → V → V)
    (A g : V) (G : V → V) :=
  ∀ x, m x A → ∀ y, (if wire then m (pair d x y) g else y=x) ↔ y=G x

/-- At each step, x in A and y in the destination are linked
by the graph (or literally equal). Push x first, then y. -/
def block (wire whole : Bool) : Nat → Nat → Form → Form
  | 0, _, p => p
  | k+1, r, p =>
    .all (.all (.imp (.mem 1 (2*(r+1)))
      (.imp (if whole then .eq 0 0 else .mem 0 (2*(r+1)+1))
        (.imp (if wire then hit (2*(r+1)+2) 1 0 else .eq 0 1)
          (block wire whole k (r+1) p)))))

def layout (σ : Nat → V) (r : Nat) (A B g : V) :=
  σ (2*r)=A ∧ σ (2*r+1)=B ∧ σ (2*r+2)=g

theorem layout_step {σ : Nat → V} {r : Nat}
    (h : layout σ r A B g) (x y : V) :
    layout (push y (push x σ)) (r+1) A B g := by
  unfold layout
  rw [Nat.mul_succ]
  exact h

variable {wire whole : Bool} {r k : Nat} {σ : Nat → V}

theorem dest_sub (tr : Transitive m S) (bS : m B S) : Sub m (dest whole S B) S := by
  cases whole
  · exact tr _ bS
  · exact incl _

theorem block_step (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (aS : m A S) (bS : m B S) (gS : m g S)
    (link : channel wire m d A g G) (maps : ∀ x, m x A → m (G x) (dest whole S B))
    (slot : layout σ r A B g) (p : Form) :
    Sat m S σ (block wire whole (k+1) r p) ↔
    ∀ x, m x A → Sat m S (push (G x) (push x σ)) (block wire whole k (r+1) p) := by
  let e := 2*(r+1)
  have guard (x y : V) (ys : m y S) :
      Sat m S (push y (push x σ)) (if whole then .eq 0 0 else .mem 0 (e+1)) ↔
      m y (dest whole S B) := by
    cases whole
    · change m y ((push y (push x σ)) (e+1)) ↔ m y B
      rw [(layout_step slot x y).2.1]
    · exact ⟨fun _ => ys,fun _ => rfl⟩
  have linked (x y : V) (xa : m x A) (ys : m y S) :
      Sat m S (push y (push x σ)) (if wire then hit (e+2) 1 0 else .eq 0 1) ↔
      y=G x := by
    rw [← link x xa y]
    cases wire
    · rfl
    · change Hit m S ((push y (push x σ)) (e+2)) x y ↔ m (pair d x y) g
      rw [(layout_step slot x y).2.2]
      exact abs_hit ext dbl tr gS (tr _ aS _ xa) ys
  change (∀ x, m x S → ∀ y, m y S → m x ((push y (push x σ)) e) →
      Sat m S (push y (push x σ)) (if whole then .eq 0 0 else .mem 0 (e+1)) →
      Sat m S (push y (push x σ)) (if wire then hit (e+2) 1 0 else .eq 0 1) →
      Sat m S (push y (push x σ)) (block wire whole k (r+1) p)) ↔ _
  constructor
  · intro h x xa
    have ys := dest_sub tr bS _ (maps x xa)
    exact h x (tr _ aS _ xa) (G x) ys (by rw [(layout_step slot x (G x)).1]; exact xa)
      ((guard x _ ys).mpr (maps x xa)) ((linked x _ xa ys).mpr rfl)
  · intro h x _ y ys xa _ hy
    rw [(layout_step slot x y).1] at xa
    rw [(linked x y xa ys).mp hy]
    exact h x xa

def body (whole : Bool) (n : Nat) (p : Form) : Form :=
  .bi (scope p (some (2*n)) (fun i => 2*(i%n)+1))
      (scope p (if whole then none else some (2*n+1)) (fun i => 2*(i%n)))

theorem body_code (tr : Transitive m S) (aS : m A S) (bS : m B S)
    (slot : layout σ r A B g) (whole : Bool) (p : Form) :
    Sat m S σ (body whole r p) ↔
    (Sat m A (fun i => σ (2*(i%r)+1)) p ↔
     Sat m (dest whole S B) (fun i => σ (2*(i%r))) p) := by
  have a : localTo m S σ (some (2*r)) := by
    change m (σ (2*r)) S; rw [slot.1]; exact aS
  have b : localTo m S σ (if whole then none else some (2*r+1)) := by
    cases whole
    · change m (σ (2*r+1)) S; rw [slot.2.1]; exact bS
    · trivial
  have x : domain S σ (some (2*r)) = A := slot.1
  have y : domain S σ (if whole then none else some (2*r+1)) = dest whole S B := by
    cases whole
    · exact slot.2.1
    · rfl
  simp only [body,Sat,scope_code tr _ _ _ _ a,scope_code tr _ _ _ _ b,x,y]

theorem send_block (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (aS : m A S) (bS : m B S) (gS : m g S)
    (link : channel wire m d A g G)
    (good : Elementary m A (dest whole S B) G) (p : Form) {n : Nat}
    (pos : 0 < n) (slot : layout σ r A B g) (size : k+r=n)
    (pairs : ∀ i, i<r → m (σ (2*i+1)) A ∧ σ (2*i)=G (σ (2*i+1))) :
    Sat m S σ (block wire whole k r (body whole n p)) := by
  induction k generalizing σ r with
  | zero =>
    change Sat m S σ (body whole n p)
    have eq : n=r := by omega
    rw [eq,body_code tr aS bS slot]
    have ok : 0 < r := by omega
    have both (i : Nat) := pairs (i%r) (Nat.mod_lt i ok)
    have fields : (fun i => σ (2*(i%r))) = (fun i => G (σ (2*(i%r)+1))) :=
      funext fun i => (both i).2
    rw [fields]
    exact good.2 p _ (fun i => (both i).1)
  | succ k ih =>
    rw [block_step ext dbl tr aS bS gS link good.1 slot]
    intro x xa
    apply ih (layout_step slot x (G x)) (by omega)
    intro i hi
    cases i with
    | zero => exact ⟨xa,rfl⟩
    | succ i =>
      rw [Nat.mul_succ]
      exact pairs i (by omega)

theorem receive_block (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (aS : m A S) (bS : m B S) (gS : m g S)
    (link : channel wire m d A g G) (maps : ∀ x, m x A → m (G x) (dest whole S B))
    (p : Form) {n : Nat} (bound : arity p ≤ n) (τ : Nat → V) (each : ∀ i, m (τ i) A)
    (slot : layout σ r A B g) (size : k+r=n)
    (pairs : ∀ i, i<r → σ (2*i+1)=τ (i+k) ∧ σ (2*i)=G (τ (i+k)))
    (coded : Sat m S σ (block wire whole k r (body whole n p))) :
    Sat m A τ p ↔ Sat m (dest whole S B) (fun i => G (τ i)) p := by
  induction k generalizing σ r with
  | zero =>
    have eq : n=r := by omega
    change Sat m S σ (body whole n p) at coded
    rw [eq,body_code tr aS bS slot] at coded
    have left : Sat m A (fun i => σ (2*(i%r)+1)) p ↔ Sat m A τ p :=
      sat_congr p (fun i hi => by
        rw [Nat.mod_eq_of_lt (show i<r by omega)]
        exact (pairs i (by omega)).1)
    have right : Sat m (dest whole S B) (fun i => σ (2*(i%r))) p ↔
        Sat m (dest whole S B) (fun i => G (τ i)) p :=
      sat_congr p (fun i hi => by
        rw [Nat.mod_eq_of_lt (show i<r by omega)]
        exact (pairs i (by omega)).2)
    exact left.symm.trans (coded.trans right)
  | succ k ih =>
    rw [block_step ext dbl tr aS bS gS link maps slot] at coded
    refine ih (layout_step slot (τ k) (G (τ k))) (by omega) ?_ (coded (τ k) (each k))
    intro i hi
    cases i with
    | zero => simp only [Nat.zero_add]; exact ⟨rfl,rfl⟩
    | succ i =>
      rw [Nat.mul_succ,show i+1+k=i+(k+1) by omega]
      exact pairs i (by omega)

theorem Elementary.transfer_block (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) (bS : m B S) (gS : m g S)
    (link : channel wire m d A g G) (good : Elementary m A (dest whole S B) G)
    (link' : channel wire m d (F A) (F g) K)
    (maps : ∀ x, m x (F A) → m (K x) (dest whole T (F B))) :
    Elementary m (F A) (dest whole T (F B)) K := by
  refine ⟨maps,fun p τ each => ?_⟩
  let n := arity p+1
  have encoded : Sat m S (triple A B g) (block wire whole n 0 (body whole n p)) :=
    send_block ext dbl src aS bS gS link good p (by omega)
      ⟨rfl,rfl,rfl⟩ rfl (by intro i hi; omega)
  have moved := (E.2 _ _ (triple_in aS bS gS)).mp encoded
  exact receive_block ext dbl tgt (E.1 _ aS) (E.1 _ bS) (E.1 _ gS)
    link' maps p (Nat.le_succ _) τ each ⟨rfl,rfl,rfl⟩ rfl (by intro i hi; omega) moved

/-- Lift a resident set embedding, including action on elements of F(A)
not in the pointwise image of A. -/
theorem Elementary.lift_small (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) (bS : m B S) (gS : m g S)
    (gr : Graph m d A g G) (good : Elementary m A B G) :
    ∃ K, Graph m d (F A) (F g) K ∧ Elementary m (F A) (F B) K := by
  obtain ⟨K,gr',maps⟩ := E.lift_graph ext dbl src tgt aS bS gS gr good.1
  exact ⟨K,gr',E.transfer_block (wire:=true) (whole:=false) (G:=G)
    ext dbl src tgt aS bS gS gr good gr' maps⟩

theorem Elementary.lift_inside (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) (bS : m B S) (good : Elementary m A B _root_.id) :
    Elementary m (F A) (F B) _root_.id := by
  exact E.transfer_block (wire:=false) (whole:=false) (G:=_root_.id)
    ext dbl src tgt aS bS aS (fun _ _ _ => Iff.rfl) good (fun _ _ _ => Iff.rfl)
    ((E.order src tgt aS bS).mpr good.1)

theorem Elementary.lift_whole (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) (good : Elementary m A S _root_.id) :
    Elementary m (F A) T _root_.id := by
  exact E.transfer_block (wire:=false) (whole:=true) (G:=_root_.id)
    ext dbl src tgt aS aS aS (fun _ _ _ => Iff.rfl) good (fun _ _ _ => Iff.rfl)
    (tgt _ (E.1 _ aS))

theorem Elementary.middle (below : Sub m A B)
    (first : Elementary m A S _root_.id) (second : Elementary m B S _root_.id) :
    Elementary m A B _root_.id := by
  refine ⟨below,fun p σ ein => ?_⟩
  exact (first.2 p σ ein).trans (second.2 p σ (fun i => below _ (ein i))).symm

theorem Elementary.restrict (first : Elementary m A S _root_.id) (second : Elementary m S T G) :
    Elementary m A T G := by
  refine ⟨fun x xa => second.1 _ (first.1 x xa),fun p σ ein => ?_⟩
  exact (first.2 p σ ein).trans (second.2 p σ (fun i => first.1 _ (ein i)))

theorem Elementary.transitive (E : Elementary m S T F)
    (src : Transitive m S) (tgt : Transitive m T)
    (aS : m A S) (tr : Transitive m A) : Transitive m (F A) := by
  have h := (trans_code src (fun _ => A) 0 aS).mpr tr
  have y := (E.2 _ _ (fun _ => aS)).mp h
  exact (trans_code tgt (fun _ => F A) 0 (E.1 _ aS)).mp y

#print axioms scope_code
#print axioms Elementary.lift_small
#print axioms Elementary.lift_inside
#print axioms Elementary.lift_whole
#print axioms Elementary.transitive

end LaverCopy.SetImage
