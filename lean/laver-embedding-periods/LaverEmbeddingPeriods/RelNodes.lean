import LaverEmbeddingPeriods.RelCert

/-! Pure first-order source code for a node name and the finite
relation constructors. Variables are literal de Bruijn offsets. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {S A B C T P Q t u x y : V}

structure Ambient (m : Rel V) (d : V → V → V) (S : V) : Prop where
  ext : Ext m
  dbl : Double m d
  tr : Transitive m S

def named (u t p q : Nat) : Form :=
  .ex (.and (ordered 0 (p+1) (q+1)) (ordered (u+1) (t+1) 0))

def childF (T t p q : Nat) : Form :=
  .ex (.ex (.and (.mem 1 (T+2)) (.and (.mem 1 (t+2)) (named 1 0 (p+2) (q+2)))))

def checkF (A P : Nat) (r : Form) : Form :=
  .all (.all (.imp (.mem 1 (A+2)) (.imp (.mem 0 (A+2))
    (.bi (hit (P+2) 1 0) r))))

def baseF (a : Leaf) (A P : Nat) : Form :=
  checkF A P (scope (leafF a 1 0) (some (A+2)) id)

def rawOp (A X Y : Nat) : Op → Form
  | .and => .and (hit (X+2) 1 0) (hit (Y+2) 1 0)
  | .imp => .imp (hit (X+2) 1 0) (hit (Y+2) 1 0)
  | .swap => hit (X+2) 0 1
  | .comp => .ex (.and (.mem 0 (A+3))
      (.and (hit (X+3) 2 0) (hit (Y+3) 0 1)))

def opF (o : Op) (A P X Y : Nat) : Form := checkF A P (rawOp A X Y o)

namespace Ambient

variable (s : Ambient m d S)
include s

theorem parts (xy : m (pair d x y) S) : m x S ∧ m y S := by
  have ds := s.tr _ xy _ ((s.dbl _ _ _).mpr (Or.inr rfl))
  exact ⟨s.tr _ ds _ ((s.dbl _ _ _).mpr (Or.inl rfl)),
    s.tr _ ds _ ((s.dbl _ _ _).mpr (Or.inr rfl))⟩

theorem unpack (uS : m (tag d t P Q) S) : m t S ∧ m P S ∧ m Q S :=
  ⟨(s.parts uS).1,s.parts (s.parts uS).2⟩

theorem labels (ts : m T S) (c : Child m d T t P Q) : m P S ∧ m Q S := by
  obtain ⟨_,a,_⟩ := c
  exact (s.unpack (s.tr _ ts _ a)).2

theorem name_code (σ : Nat → V) (a b p q : Nat)
    (hs : m (σ a) S) (bs : m (σ b) S) (ps : m (σ p) S) (qs : m (σ q) S) :
    Sat m S σ (named a b p q) ↔ σ a=tag d (σ b) (σ p) (σ q) := by
  change (∃ z, m z S ∧ Ordered m S z (σ p) (σ q) ∧
    Ordered m S (σ a) (σ b) z) ↔ _
  constructor
  · rintro ⟨z,zs,zpq,h⟩
    have eq := (abs_pair s.ext s.dbl s.tr hs bs zs).mp h
    rw [(abs_pair s.ext s.dbl s.tr zs ps qs).mp zpq] at eq
    exact eq
  · intro eq
    have zs := (s.parts (eq ▸ hs : m (tag d (σ b) (σ p) (σ q)) S)).2
    exact ⟨_,zs,(abs_pair s.ext s.dbl s.tr zs ps qs).mpr rfl,
      (abs_pair s.ext s.dbl s.tr hs bs zs).mpr eq⟩

theorem child_code (σ : Nat → V) (a b p q : Nat)
    (ts : m (σ a) S) (ps : m (σ p) S) (qs : m (σ q) S) :
    Sat m S σ (childF a b p q) ↔ Child m d (σ a) (σ b) (σ p) (σ q) := by
  have step (u r : V) (us : m u S) (rs : m r S) :
      Sat m S (push r (push u σ)) (named 1 0 (p+2) (q+2)) ↔
      u=tag d r (σ p) (σ q) :=
    s.name_code _ 1 0 (p+2) (q+2) us rs ps qs
  constructor
  · rintro ⟨u,us,r,rs,ut,ub,name⟩
    have eq := (step u r us rs).mp name
    subst u
    exact ⟨r,ut,ub⟩
  · rintro ⟨r,rt,rb⟩
    have us := s.tr _ ts _ rt
    have rs := (s.unpack us).1
    exact ⟨_,us,r,rs,rt,rb,(step _ _ us rs).mpr rfl⟩

theorem check_code (σ : Nat → V) (a p : Nat)
    (as' : m (σ a) S) (ps : m (σ p) S) {r : Form} {R : Rel V}
    (go : ∀ x y, m x (σ a) → m y (σ a) →
        (Sat m S (push y (push x σ)) r ↔ R x y)) :
    Sat m S σ (checkF a p r) ↔ Presents m d (σ a) (σ p) R := by
  constructor
  · intro h x y xa ya
    have xs := s.tr _ as' _ xa
    have ys := s.tr _ as' _ ya
    exact (abs_hit s.ext s.dbl s.tr ps xs ys).symm.trans
      ((h _ xs _ ys xa ya).trans (go _ _ xa ya))
  · intro h x xs y ys xa ya
    exact (abs_hit s.ext s.dbl s.tr ps xs ys).trans
      ((h _ _ xa ya).trans (go _ _ xa ya).symm)

theorem base_code (σ : Nat → V) (a p : Nat)
    (as' : m (σ a) S) (ps : m (σ p) S) (tr : Transitive m (σ a)) (l : Leaf) :
    Sat m S σ (baseF l a p) ↔ LeafAt m d (σ a) (σ p) l := by
  apply s.check_code σ a p as' ps
  intro x y xa ya
  let τ := push y (push x σ)
  have v : localTo m S τ (some (a+2)) := as'
  exact (scope_code s.tr (leafF l 1 0) τ _ id v).trans
    (leaf_code s.ext s.dbl tr τ 1 0 xa ya l)

theorem op_code (σ : Nat → V) (a p i j : Nat)
    (as' : m (σ a) S) (ps : m (σ p) S) (is' : m (σ i) S) (js : m (σ j) S)
    (o : Op) :
    Sat m S σ (opF o a p i j) ↔ OpAt m d (σ a) (σ p) (σ i) (σ j) o := by
  apply s.check_code σ a p as' ps
  intro x y xa ya
  have sub := s.tr _ as'
  have hx := abs_hit s.ext s.dbl s.tr is' (sub x xa) (sub y ya)
  have hy := abs_hit s.ext s.dbl s.tr js (sub x xa) (sub y ya)
  cases o with
  | and => exact and_congr hx hy
  | imp => exact imp_congr hx hy
  | swap => exact abs_hit s.ext s.dbl s.tr is' (sub y ya) (sub x xa)
  | comp =>
    constructor
    · rintro ⟨z,zs,za,xz,zy⟩
      exact ⟨z,za,(abs_hit s.ext s.dbl s.tr is' (sub x xa) zs).mp xz,
        (abs_hit s.ext s.dbl s.tr js zs (sub y ya)).mp zy⟩
    · rintro ⟨z,za,xz,zy⟩
      have zs := sub _ za
      exact ⟨z,zs,za,(abs_hit s.ext s.dbl s.tr is' (sub x xa) zs).mpr xz,
        (abs_hit s.ext s.dbl s.tr js zs (sub y ya)).mpr zy⟩

end Ambient
#print axioms Ambient.child_code
#print axioms Ambient.base_code
#print axioms Ambient.op_code

end LaverCopy.Traces.Binary
