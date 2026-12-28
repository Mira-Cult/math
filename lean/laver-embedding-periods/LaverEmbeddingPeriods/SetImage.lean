import Init

/-! Pure membership transfer of pointwise cuts, with no assumption of
image-surjectivity, Power Set closure, or target containment of external
subrelations. Formula satisfaction is on set-sized domains. -/
set_option autoImplicit false

namespace LaverCopy.SetImage

universe u
variable {V : Type u}

def Sub (m : V → V → Prop) (a b : V) := ∀ x, m x a → m x b
def Transitive (m : V → V → Prop) (a : V) := ∀ b, m b a → Sub m b a

/-- Pure formulas on de Bruijn indices. -/
inductive Form
  | mem : Nat → Nat → Form
  | eq : Nat → Nat → Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form
  | bi : Form → Form → Form
  | all : Form → Form
  | ex : Form → Form

def push (x : V) (σ : Nat → V) : Nat → V
  | 0 => x
  | i+1 => σ i

def Sat (m : V → V → Prop) (S : V) (σ : Nat → V) : Form → Prop
  | .mem i k => m (σ i) (σ k)
  | .eq i k => σ i = σ k
  | .and a b => Sat m S σ a ∧ Sat m S σ b
  | .or a b => Sat m S σ a ∨ Sat m S σ b
  | .imp a b => Sat m S σ a → Sat m S σ b
  | .bi a b => Sat m S σ a ↔ Sat m S σ b
  | .all a => ∀ x, m x S → Sat m S (push x σ) a
  | .ex a => ∃ x, m x S ∧ Sat m S (push x σ) a

/-- Elementarity between set domains; F outside S is irrelevant. -/
def Elementary (m : V → V → Prop) (S T : V) (F : V → V) : Prop :=
  (∀ a, m a S → m (F a) T) ∧
  ∀ p σ, (∀ k, m (σ k) S) → (Sat m S σ p ↔ Sat m T (fun i => F (σ i)) p)

def Twin (m : V → V → Prop) (S p x y : V) :=
  ∀ z, m z S → (m z p ↔ z=x ∨ z=y)

def Ordered (m : V → V → Prop) (S p x y : V) :=
  ∃ a, m a S ∧ ∃ b, m b S ∧
    Twin m S a x x ∧ Twin m S b x y ∧ Twin m S p a b

def Hit (m : V → V → Prop) (S B x y : V) :=
  ∃ p, m p S ∧ m p B ∧ Ordered m S p x y

def twin (p x y : Nat) : Form :=
  .all (.bi (.mem 0 (p+1)) (.or (.eq 0 (x+1)) (.eq 0 (y+1))))

def ordered (p x y : Nat) : Form :=
  .ex (.ex (.and (twin 1 (x+2) (x+2))
    (.and (twin 0 (x+2) (y+2)) (twin (p+2) 1 0))))

def hit (B x y : Nat) : Form :=
  .ex (.and (.mem 0 (B+1)) (ordered 0 (x+1) (y+1)))

theorem hit_code (m : V → V → Prop) (S : V) (σ : Nat → V) (b x y : Nat) :
    Sat m S σ (hit b x y) ↔ Hit m S (σ b) (σ x) (σ y) := by
  rfl

def pair (d : V → V → V) (x y : V) := d (d x x) (d x y)

variable {m : V → V → Prop} {d : V → V → V} {S T : V} {F : V → V}

def Ext (m : V → V → Prop) :=
  ∀ a b, (∀ x, m x a ↔ m x b) → a=b

def Double (m : V → V → Prop) (d : V → V → V) :=
  ∀ x y z, m z (d x y) ↔ z=x ∨ z=y

theorem abs_twin (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    {p x y : V} (hp : m p S) (hx : m x S) (hy : m y S) :
    Twin m S p x y ↔ p = d x y := by
  constructor
  · intro h
    apply ext
    intro z
    rw [dbl]
    constructor
    · intro hzp
      exact (h z (tr _ hp z hzp)).mp hzp
    · intro hz
      have hzs : m z S := by rcases hz with rfl|rfl <;> assumption
      exact (h z hzs).mpr hz
  · intro e z _
    rw [e,dbl]

theorem abs_pair (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    {p x y : V} (hp : m p S) (hx : m x S) (hy : m y S) :
    Ordered m S p x y ↔ p = pair d x y := by
  constructor
  · rintro ⟨a,ha,b,hb,aa,bb,pp⟩
    have eq := (abs_twin ext dbl tr hp ha hb).mp pp
    rw [(abs_twin ext dbl tr ha hx hx).mp aa, (abs_twin ext dbl tr hb hx hy).mp bb] at eq
    exact eq
  · intro e
    have ha : m (d x x) S := tr p hp _ (by rw [e,pair,dbl]; exact Or.inl rfl)
    have hb : m (d x y) S := tr p hp _ (by rw [e,pair,dbl]; exact Or.inr rfl)
    exact ⟨_,ha,_,hb,(abs_twin ext dbl tr ha hx hx).mpr rfl,
      (abs_twin ext dbl tr hb hx hy).mpr rfl, (abs_twin ext dbl tr hp ha hb).mpr e⟩

theorem abs_hit (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    {B x y : V} (hB : m B S) (hx : m x S) (hy : m y S) :
    Hit m S B x y ↔ m (pair d x y) B := by
  constructor
  · rintro ⟨p,hp,hm,hh⟩
    rw [←(abs_pair ext dbl tr hp hx hy).mp hh]
    exact hm
  · intro hm
    have hp := tr _ hB _ hm
    exact ⟨_,hp,hm,(abs_pair ext dbl tr hp hx hy).mpr rfl⟩

/-- Agreement of relations coded by B and C, only on A². -/
def Agree (m : V → V → Prop) (d : V → V → V) (A B C : V) :=
  ∀ x y, m x A → m y A → (m (pair d x y) B ↔ m (pair d x y) C)

def agree : Form :=
  .all (.all (.imp (.mem 1 2) (.imp (.mem 0 2) (.bi (hit 3 1 0) (hit 4 1 0)))))

theorem agree_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (ha : m (σ 0) S) (hb : m (σ 1) S) (hc : m (σ 2) S) :
    Sat m S σ agree ↔ Agree m d (σ 0) (σ 1) (σ 2) := by
  change (∀ x, m x S → ∀ y, m y S → m x (σ 0) → m y (σ 0) →
    (Hit m S (σ 1) x y ↔ Hit m S (σ 2) x y)) ↔ _
  constructor
  · intro h x y hx hy
    have xs := tr _ ha _ hx
    have ys := tr _ ha _ hy
    rw [←abs_hit ext dbl tr hb xs ys, ←abs_hit ext dbl tr hc xs ys]
    exact h x xs y ys hx hy
  · intro h x xs y ys hx hy
    rw [abs_hit ext dbl tr hb xs ys, abs_hit ext dbl tr hc xs ys]
    exact h x y hx hy

def triple (a b c : V) := push a (push b (fun _ => c))
theorem triple_in {a b c : V} (aS : m a S) (bS : m b S) (cS : m c S) :
    ∀ i, m (triple a b c i) S := by
  rintro (_|_|_) <;> first | exact aS | exact bS | exact cS

theorem Elementary.member (E : Elementary m S T F) {a b : V} (aS : m a S) (bS : m b S) :
    m a b ↔ m (F a) (F b) :=
  E.2 (.mem 0 1) _ (triple_in aS bS bS)

theorem Elementary.pair_member (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    {a b c : V} (aS : m a S) (bS : m b S) (cS : m c S) :
    m (pair d b c) a ↔ m (pair d (F b) (F c)) (F a) := by
  rw [←abs_hit ext dbl src aS bS cS,←abs_hit ext dbl tgt (E.1 _ aS) (E.1 _ bS) (E.1 _ cS)]
  exact E.2 (hit 0 1 2) _ (triple_in aS bS cS)

/-- Discard before applying E. No preimage for x or y is required:
the transferred test holds on every member of the whole F(A). -/
theorem Elementary.discard (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    {A B C : V} (aS : m A S) (bS : m B S) (cS : m C S)
    (same : Agree m d A B C) : Agree m d (F A) (F B) (F C) := by
  have h := (agree_code ext dbl src (triple A B C) aS bS cS).mpr same
  have e := (E.2 agree _ (triple_in aS bS cS)).mp h
  exact (agree_code ext dbl tgt (fun i => F (triple A B C i))
    (E.1 _ aS) (E.1 _ bS) (E.1 _ cS)).mp e

theorem pair_right (dbl : Double m d) (tr : Transitive m S) {g x y : V}
    (gs : m g S) (eq : m (pair d x y) g) : m y S := by
  have hs := tr _ gs _ eq
  have bs := tr _ hs (d x y) ((dbl _ _ _).mpr (Or.inr rfl))
  exact tr _ bs _ ((dbl _ _ _).mpr (Or.inr rfl))

theorem pair_fst (dbl : Double m d) {x y u v : V}
    (eq : pair d x y = pair d u v) : x = u := by
  have h : m (d u u) (pair d x y) := eq.symm ▸ (dbl (d u u) (d u v) _).mpr (Or.inl rfl)
  have hx : m x (d u u) := by
    rcases (dbl _ _ _).mp h with a|a <;> rw [a,dbl] <;> exact Or.inl rfl
  rcases (dbl _ _ _).mp hx with a|a <;> exact a

theorem pair_second (dbl : Double m d) {x y u v : V}
    (eq : pair d x y = pair d u v) : y=u ∨ y=v := by
  have h : m (d x y) (pair d u v) := eq ▸ (dbl (d x x) (d x y) _).mpr (Or.inr rfl)
  have hy : m y (d x y) := (dbl _ _ _).mpr (Or.inr rfl)
  rcases (dbl _ _ _).mp h with a|a
  · rw [a,dbl] at hy
    exact Or.inl (hy.elim id id)
  · rw [a,dbl] at hy
    exact hy

theorem pair_inj (dbl : Double m d) {x y u v : V}
    (eq : pair d x y = pair d u v) : x = u ∧ y = v := by
  have first := pair_fst dbl eq
  refine ⟨first,?_⟩
  rcases pair_second dbl eq with hy|hy
  · rcases pair_second dbl eq.symm with hv|hv
    · exact hy.trans (first.symm.trans hv.symm)
    · exact hv.symm
  · exact hy

/-- A graph is queried only at actual members of its source. -/
def Graph (m : V → V → Prop) (d : V → V → V) (A g : V) (G : V → V) :=
  ∀ x, m x A → ∀ y, m (pair d x y) g ↔ y=G x

theorem Graph.value {A g : V} {G : V → V} (f : Graph m d A g G)
    (dbl : Double m d) (tr : Transitive m S) (gs : m g S)
    {b : V} (ba : m b A) : m (G b) S :=
  pair_right dbl tr gs ((f b ba _).mpr rfl)

theorem Elementary.graph_eq (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    {A g : V} {G K : V → V} (aS : m A S) (gS : m g S)
    (f : Graph m d A g G) (k : Graph m d (F A) (F g) K)
    {B : V} (ba : m B A) : F (G B) = K (F B) := by
  have bS := src _ aS _ ba
  have img := (E.pair_member ext dbl src tgt gS bS (f.value dbl src gS ba)).mp
    ((f B ba _).mpr rfl)
  exact (k _ ((E.member bS aS).mp ba) _).mp img

/-- The bounded trace of G on A is coded by B. -/
def Records (m : V → V → Prop) (d : V → V → V) (A B : V) (G : V → V) :=
  ∀ x y, m x A → m y A → (m (pair d x y) B ↔ m y (G x))

def records : Form :=
  .all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
    (.bi (hit 3 1 0) (.ex (.and (hit 5 2 0) (.mem 1 0)))))))

theorem records_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (ha : m (σ 0) S) (hb : m (σ 1) S) (hg : m (σ 2) S)
    {G : V → V} (graph : Graph m d (σ 0) (σ 2) G) :
    Sat m S σ records ↔ Records m d (σ 0) (σ 1) G := by
  change (∀ x, m x S → ∀ y, m y S → m x (σ 0) → m y (σ 0) →
    (Hit m S (σ 1) x y ↔ ∃ z, m z S ∧ Hit m S (σ 2) x z ∧ m y z)) ↔ _
  have atX (x y : V) (xs : m x S) (xa : m x (σ 0)) :
      (∃ z, m z S ∧ Hit m S (σ 2) x z ∧ m y z) ↔ m y (G x) := by
    constructor
    · rintro ⟨z,zs,hz,hy⟩
      rw [abs_hit ext dbl tr hg xs zs,graph _ xa] at hz
      exact hz ▸ hy
    · intro hy
      have zs := graph.value dbl tr hg xa
      exact ⟨G x,zs,(abs_hit ext dbl tr hg xs zs).mpr ((graph _ xa _).mpr rfl),hy⟩
  constructor
  · intro h x y xa ya
    have xs := tr _ ha _ xa
    have ys := tr _ ha _ ya
    rw [←abs_hit ext dbl tr hb xs ys, h x xs y ys xa ya, atX _ _ xs xa]
  · intro h x xs y ys xa ya
    rw [abs_hit ext dbl tr hb xs ys, h _ _ xa ya, atX _ _ xs xa]

theorem Elementary.trace (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    {A B g : V} {G K : V → V} (aS : m A S) (bS : m B S) (gS : m g S)
    (f : Graph m d A g G) (k : Graph m d (F A) (F g) K) (obs : Records m d A B G) :
    Records m d (F A) (F B) K := by
  have h := (records_code ext dbl src (triple A B g) aS bS gS f).mpr obs
  have e := (E.2 records _ (triple_in aS bS gS)).mp h
  exact (records_code ext dbl tgt (fun i => F (triple A B g i))
    (E.1 _ aS) (E.1 _ bS) (E.1 _ gS) k).mp e

/-- Inclusion is ordinal ≤ on ordinals, and globally transitive. -/
def inc (i k : Nat) : Form := .all (.imp (.mem 0 (i+1)) (.mem 0 (k+1)))

theorem inc_code (tr : Transitive m S) (σ : Nat → V) (i k : Nat)
    (aS : m (σ i) S) : Sat m S σ (inc i k) ↔ Sub m (σ i) (σ k) := by
  change (∀ x, m x S → m x (σ i) → m x (σ k)) ↔ _
  exact ⟨fun h x hx => h _ (tr _ aS _ hx) hx, fun h x _ => h x⟩

theorem Elementary.order (E : Elementary m S T F)
    (src : Transitive m S) (tgt : Transitive m T)
    {a b : V} (aS : m a S) (bS : m b S) :
    Sub m (F a) (F b) ↔ Sub m a b := by
  have h := E.2 (inc 0 1) _ (triple_in aS bS bS)
  rw [inc_code src _ _ _ aS, inc_code tgt _ _ _ (E.1 _ aS)] at h
  exact h.symm

def Diagonal (m : V → V → Prop) (d : V → V → V) (a B c : V) :=
  ∀ x, m x a → (m (pair d x x) B ↔ Sub m c x)

def diagonal : Form := .all (.imp (.mem 0 1) (.bi (hit 2 0 0) (inc 3 0)))

theorem diagonal_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (aS : m (σ 0) S) (bS : m (σ 1) S) (cS : m (σ 2) S) :
    Sat m S σ diagonal ↔ Diagonal m d (σ 0) (σ 1) (σ 2) := by
  change (∀ x, m x S → m x (σ 0) → (Hit m S (σ 1) x x ↔
    Sat m S (push x σ) (inc 3 0))) ↔ _
  constructor
  · intro h x xa
    have xs := tr _ aS _ xa
    rw [←abs_hit ext dbl tr bS xs xs, h _ xs xa, inc_code tr (push x σ) 3 0 cS]
    rfl
  · intro h x xs xa
    rw [abs_hit ext dbl tr bS xs xs, h _ xa, inc_code tr (push x σ) 3 0 cS]
    rfl

theorem Elementary.diag (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    {a B c : V} (aS : m a S) (bS : m B S) (cS : m c S)
    (obs : Diagonal m d a B c) : Diagonal m d (F a) (F B) (F c) := by
  have h := (diagonal_code ext dbl src (triple a B c) aS bS cS).mpr obs
  have e := (E.2 diagonal _ (triple_in aS bS cS)).mp h
  exact (diagonal_code ext dbl tgt (fun i => F (triple a B c i))
    (E.1 _ aS) (E.1 _ bS) (E.1 _ cS)).mp e

def plain : Form := .all (.all (.imp (.mem 1 2)
    (.imp (.mem 0 2) (.bi (hit 3 1 0) (.mem 0 1)))))

theorem plain_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (σ : Nat → V) (ha : m (σ 0) S) (hb : m (σ 1) S) :
    Sat m S σ plain ↔ Records m d (σ 0) (σ 1) id := by
  change (∀ x, m x S → ∀ y, m y S → m x (σ 0) → m y (σ 0) →
    (Hit m S (σ 1) x y ↔ m y x)) ↔ _
  constructor
  · intro h x y xa ya
    have xs := tr _ ha _ xa
    have ys := tr _ ha _ ya
    rw [←abs_hit ext dbl tr hb xs ys, h x xs y ys xa ya]
    rfl
  · intro h x xs y ys xa ya
    rw [abs_hit ext dbl tr hb xs ys,h _ _ xa ya]
    rfl

theorem Elementary.plain_trace (E : Elementary m S T F)
    (ext : Ext m) (dbl : Double m d) (src : Transitive m S) (tgt : Transitive m T)
    {A B : V} (aS : m A S) (bS : m B S)
    (obs : Records m d A B id) : Records m d (F A) (F B) id := by
  have h := (plain_code ext dbl src (triple A B B) aS bS).mpr obs
  have e := (E.2 plain _ (triple_in aS bS bS)).mp h
  exact (plain_code ext dbl tgt (fun i => F (triple A B B i))
    (E.1 _ aS) (E.1 _ bS)).mp e

theorem Elementary.id (m : V → V → Prop) (S : V) :
    Elementary m S S (fun x => x) :=
  ⟨fun _ h => h,fun _ _ _ => Iff.rfl⟩

#check Elementary.discard
#check Elementary.graph_eq
#check Elementary.trace
#check Elementary.diag
#print axioms Elementary.discard
#print axioms Elementary.graph_eq
#print axioms Elementary.trace
#print axioms Elementary.diag
#print axioms Elementary.plain_trace

end LaverCopy.SetImage
