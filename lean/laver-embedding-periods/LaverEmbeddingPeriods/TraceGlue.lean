import LaverEmbeddingPeriods.SetImage

/-! Low binary predicates are coded only when needed. The uncut
predicate itself is neither assumed resident nor passed to a map. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v}

abbrev Rel (V : Type u) := V → V → Prop

variable {m : Rel V} {d : V → V → V} {D : V} {L : Index → V}

/-- Ambient rank geometry, with only the low subset closure of the
source D, not closure of any image model under external subsets. -/
structure Layers (m : Rel V) (d : V → V → V) (D : V) (L : Index → V) : Prop where
  ext : Ext m
  dbl : Double m d
  trans : Transitive m D
  layer : ∀ i, m (L i) D
  transL : ∀ i, Transitive m (L i)
  comparable : ∀ i k, Sub m (L i) (L k) ∨ Sub m (L k) (L i)
  joint : ∀ x y, m x D → m y D → ∃ i, m x (L i) ∧ m y (L i)
  bound : ∀ i, ∃ P, m P D ∧ ∀ x y, m x (L i) → m y (L i) → m (pair d x y) P
  subsets : ∀ P, m P D → ∀ p : V → Prop, ∃ B, m B D ∧ ∀ z, m z B ↔ m z P ∧ p z

/-- A code is required to agree with R only on A². -/
def Codes (m : Rel V) (d : V → V → V) (D A : V) (R : Rel V) (B : V) :=
  m B D ∧ ∀ x y, m x A → m y A → (m (pair d x y) B ↔ R x y)

def read (m : Rel V) (D : V) (F : V → V) (x y : V) :=
  m x D ∧ m y D ∧ m y (F x)

def star (m : Rel V) (d : V → V → V) (D : V) (L : Index → V) (U R : Rel V) (x y : V) :=
  ∃ i B, m x (L i) ∧ m y (L i) ∧ Codes m d D (L i) R B ∧ U B (pair d x y)

def Restricted (m : Rel V) (D : V) (R : Rel V) :=
  ∀ x y, R x y → m x D ∧ m y D

/-- S may be larger than D. This matters when applying K to F(B). -/
def Acts (m : Rel V) (D : V) (L : Index → V) (S T : V) (F : V → V) :=
  Sub m D S ∧ Transitive m S ∧ Transitive m T ∧ Elementary m S T F ∧
    ∀ i, Sub m (L i) (F (L i))

variable {F : V → V} {S T : V} {i k : Index} {R U : Rel V} {x y B C : V}

theorem read_on (F : V → V) : Restricted m D (read m D F) :=
  fun _ _ h => ⟨h.1,h.2.1⟩

theorem sub_self (m : Rel V) (x : V) : Sub m x x := fun _ h => h

variable (W : Layers m d D L)
include W

theorem Layers.inside (hx : m x (L i)) : m x D :=
  W.trans _ (W.layer i) _ hx

theorem Layers.low_pair (hx : m x D) (hy : m y D) : m (pair d x y) D := by
  obtain ⟨a,xa,ya⟩ := W.joint _ _ hx hy
  obtain ⟨P,pd,box⟩ := W.bound a
  exact W.trans _ pd _ (box _ _ xa ya)

theorem Layers.low_double (hx : m x D) (hy : m y D) : m (d x y) D :=
  W.trans _ (W.low_pair hx hy) _ ((W.dbl _ _ _).mpr (Or.inr rfl))

theorem Layers.code (i : Index) (R : Rel V) : ∃ B, Codes m d D (L i) R B := by
  obtain ⟨P,pd,box⟩ := W.bound i
  obtain ⟨B,bd,test⟩ := W.subsets _ pd
    (fun z => ∃ u v, z = pair d u v ∧ R u v)
  refine ⟨B,bd,?_⟩
  intro x y hx hy
  rw [test]
  constructor
  · rintro ⟨_,a,b,eq,h⟩
    obtain ⟨u,v⟩ := pair_inj W.dbl eq
    rw [u,v]; exact h
  · exact fun h => ⟨box x y hx hy,x,y,rfl,h⟩

theorem Layers.product_on (U R : Rel V) : Restricted m D (star m d D L U R) := by
  rintro x y ⟨_,_,hx,hy,_,_⟩
  exact ⟨W.inside hx,W.inside hy⟩

theorem Layers.compatible (A : Acts m D L S T F)
    (b : Codes m d D (L i) R B) (c : Codes m d D (L k) R C)
    (xx : m x (F (L i))) (yy : m y (F (L i)))
    (xx' : m x (F (L k))) (yy' : m y (F (L k))) :
    m (pair d x y) (F B) ↔ m (pair d x y) (F C) := by
  obtain ⟨ss,src,tgt,e,_⟩ := A
  rcases W.comparable i k with le|ge
  · have h : Agree m d (L i) B C :=
      fun a z ha hz => (b.2 a z ha hz).trans (c.2 a z (le _ ha) (le _ hz)).symm
    exact e.discard W.ext W.dbl src tgt (ss _ (W.layer i))
      (ss _ b.1) (ss _ c.1) h x y xx yy
  · have h : Agree m d (L k) B C :=
      fun a z ha hz => (b.2 a z (ge _ ha) (ge _ hz)).trans (c.2 a z ha hz).symm
    exact e.discard W.ext W.dbl src tgt (ss _ (W.layer k))
      (ss _ b.1) (ss _ c.1) h x y xx' yy'

/-- Evaluation at any window whose *image* covers the query, even
when the query has no preimage and is not in the original window. -/
theorem Layers.read_image (A : Acts m D L S T F)
    (b : Codes m d D (L i) R B)
    (hx : m x D) (hy : m y D) (xx : m x (F (L i))) (yy : m y (F (L i))) :
    star m d D L (read m D F) R x y ↔ m (pair d x y) (F B) := by
  have cover := A.2.2.2.2
  constructor
  · rintro ⟨k,C,xk,yk,c,_,_,h⟩
    exact (W.compatible A b c xx yy (cover k _ xk) (cover k _ yk)).mpr h
  · intro h
    obtain ⟨k,xk,yk⟩ := W.joint x y hx hy
    obtain ⟨C,c⟩ := W.code k R
    exact ⟨k,C,xk,yk,c,c.1,W.low_pair hx hy,
      (W.compatible A b c xx yy (cover k _ xk) (cover k _ yk)).mp h⟩

theorem Layers.read_here (A : Acts m D L S T F)
    (b : Codes m d D (L i) R B) (hx : m x (L i)) (hy : m y (L i)) :
    star m d D L (read m D F) R x y ↔ m (pair d x y) (F B) :=
  W.read_image A b (W.inside hx) (W.inside hy) (A.2.2.2.2 i _ hx) (A.2.2.2.2 i _ hy)

theorem Layers.fixed (h : Restricted m D R) :
    star m d D L (read m D (fun x => x)) R = R := by
  have A : Acts m D L D D (fun x => x) :=
    ⟨sub_self _ _, W.trans, W.trans, Elementary.id m D, fun _ => sub_self _ _⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨_,_,xi,yi,b,_,_,yes⟩
    exact (b.2 _ _ xi yi).mp yes
  · intro yes
    obtain ⟨hx,hy⟩ := h x y yes
    obtain ⟨i,xi,yi⟩ := W.joint x y hx hy
    obtain ⟨B,b⟩ := W.code i R
    exact (W.read_here A b xi yi).mpr ((b.2 _ _ xi yi).mpr yes)

variable {G Bounded K : V → V} {P g : V}

/-- Gsmall is the action read from g, not a claim G itself or its whole
restriction is a source element. K is the action read from F(g). -/
structure Excerpt (m : Rel V) (d : V → V → V) (D U : V)
    (F G : V → V) (g : V) (Gsmall K : V → V) : Prop where
  code : m g D
  small : Graph m d U g Gsmall
  large : Graph m d (F U) (F g) K
  same : ∀ x y, m x U → m y U → (m y (Gsmall x) ↔ m y (G x))
  escape : Sub m D (F U)

/-- The trace read from K is forced by its graph and any low excerpt.
This does not take agreement with the product trace as an assumption. -/
theorem Layers.product (A : Acts m D L D T F)
    (E : Excerpt m d D (L k) F G g Bounded K) :
    star m d D L (read m D F) (read m D G) = read m D K := by
  obtain ⟨C,c⟩ := W.code k (read m D G)
  have recs : Records m d (L k) C Bounded := by
    intro x y xk yk
    rw [c.2 _ _ xk yk, E.same _ _ xk yk]
    exact ⟨fun h => h.2.2, fun h => ⟨W.inside xk,W.inside yk,h⟩⟩
  have big := A.2.2.2.1.trace W.ext W.dbl W.trans A.2.2.1 (W.layer k)
    c.1 E.code E.small E.large recs
  funext x y
  apply propext
  have atPoint (hx : m x D) (hy : m y D) :
      star m d D L (read m D F) (read m D G) x y ↔ m y (K x) :=
    (W.read_image A c hx hy (E.escape _ hx) (E.escape _ hy)).trans
      (big x y (E.escape _ hx) (E.escape _ hy))
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := W.product_on _ _ x y h
    exact ⟨hx,hy,(atPoint hx hy).mp h⟩
  · rintro ⟨hx,hy,h⟩
    exact (atPoint hx hy).mpr h

/-- The two discard steps and the genuine graph evaluation between them.
B is a code for R at level i. F(B) only needs to belong to F(L k).
The smaller code C for the transported relation belongs to D. -/
theorem Layers.compose_at (A : Acts m D L D T F)
    (A' : Acts m D L (F (L k)) P K) (B' : Acts m D L D S G)
    (E : Excerpt m d D (L k) F G g Bounded K)
    (b : Codes m d D (L i) R B)
    (bk : m B (L k))
    (box : ∀ u v, m u (L i) → m v (L i) → m (pair d u v) (L k))
    (hx : m x (L i)) (hy : m y (L i)) :
    star m d D L (read m D F) (star m d D L (read m D G) R) x y ↔
    star m d D L (read m D K) (star m d D L (read m D F) R) x y := by
  obtain ⟨Z,z⟩ := W.code i (star m d D L (read m D G) R)
  obtain ⟨C,c⟩ := W.code i (star m d D L (read m D F) R)
  have small : Agree m d (L i) Z (Bounded B) := by
    intro u v hu hv
    rw [z.2 _ _ hu hv,W.read_here B' b hu hv]
    exact (E.same B _ bk (box u v hu hv)).symm
  have large : Agree m d (L i) (F B) C := by
    intro u v hu hv
    rw [c.2 _ _ hu hv,W.read_here A b hu hv]
  have ef := A.2.2.2.1
  have target := A.2.2.1
  have fcut := ef.discard W.ext W.dbl W.trans target (W.layer i) z.1
    (E.small.value W.dbl W.trans E.code bk) small
  have ev := ef.graph_eq W.ext W.dbl W.trans target (W.layer k) E.code E.small E.large bk
  have fb := (ef.member b.1 (W.layer k)).mp bk
  have kcut := A'.2.2.2.1.discard W.ext W.dbl A'.2.1 A'.2.2.1
    (E.escape _ (W.layer i)) fb (E.escape _ c.1) large
  rw [W.read_here A z hx hy, W.read_here A' c hx hy]
  rw [fcut _ _ (A.2.2.2.2 i _ hx) (A.2.2.2.2 i _ hy), ev]
  exact kcut _ _ (A'.2.2.2.2 i _ hx) (A'.2.2.2.2 i _ hy)

/-- For every occupied zone one can take a sufficiently large escaping
excerpt. It may change with the zone and the input; its trace is fixed
by Layers.product. This is a genuine geometric premise. -/
def Cofinal (m : Rel V) (d : V → V → V) (D : V) (L : Index → V) (F G : V → V) :=
  ∀ z, m z D → ∃ k g Bounded K P,
    m z (L k) ∧ Excerpt m d D (L k) F G g Bounded K ∧ Acts m D L (F (L k)) P K

theorem Layers.compose (A : Acts m D L D T F) (B' : Acts m D L D S G)
    (many : Cofinal m d D L F G) (R : Rel V) :
    star m d D L (read m D F) (star m d D L (read m D G) R) =
    star m d D L (star m d D L (read m D F) (read m D G))
      (star m d D L (read m D F) R) := by
  funext x y
  apply propext
  by_cases inside : m x D ∧ m y D
  · obtain ⟨i,xi,yi⟩ := W.joint x y inside.1 inside.2
    obtain ⟨B,b⟩ := W.code i R
    obtain ⟨P,pd,box⟩ := W.bound i
    obtain ⟨k,g,Bounded,K,Q,z,E,A'⟩ := many _ (W.low_double b.1 pd)
    have bk := W.transL k _ z B ((W.dbl _ _ _).mpr (Or.inl rfl))
    have pk := W.transL k _ z P ((W.dbl _ _ _).mpr (Or.inr rfl))
    rw [W.product A E]
    exact W.compose_at A A' B' E b bk
      (fun u v hu hv => W.transL k P pk _ (box u v hu hv)) xi yi
  · exact ⟨fun h => False.elim (inside (W.product_on _ _ x y h)),
      fun h => False.elim (inside (W.product_on _ _ x y h))⟩

theorem Layers.ld (A : Acts m D L D T F) (B' : Acts m D L D S G)
    (many : read m D F ≠ read m D id → Cofinal m d D L F G)
    (rD : Restricted m D R) :
    star m d D L (read m D F) (star m d D L (read m D G) R) =
    star m d D L (star m d D L (read m D F) (read m D G))
      (star m d D L (read m D F) R) := by
  by_cases eq : read m D F = read m D id
  · rw [eq]
    unfold id
    rw [W.fixed (W.product_on _ _),W.fixed (read_on _),W.fixed rD]
  · exact W.compose A B' (many eq) R


theorem Layers.right_identity (A : Acts m D L D T F) :
    star m d D L (read m D F) (read m D id) = read m D id := by
  funext x y
  apply propext
  have atPoint (hx : m x D) (hy : m y D) :
      star m d D L (read m D F) (read m D id) x y ↔ m y x := by
    obtain ⟨i,xi,yi⟩ := W.joint x y hx hy
    obtain ⟨B,b⟩ := W.code i (read m D id)
    have recs : Records m d (L i) B id := by
      intro u v ui vi
      rw [b.2 _ _ ui vi]
      exact ⟨fun h => h.2.2, fun h => ⟨W.inside ui,W.inside vi,h⟩⟩
    have big := A.2.2.2.1.plain_trace W.ext W.dbl W.trans A.2.2.1 (W.layer i) b.1 recs
    exact (W.read_here A b xi yi).trans
      (big _ _ (A.2.2.2.2 i _ xi) (A.2.2.2.2 i _ yi))
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := W.product_on _ _ x y h
    exact ⟨hx,hy,(atPoint hx hy).mp h⟩
  · rintro ⟨hx,hy,h⟩
    exact (atPoint hx hy).mpr h

#print Layers
#print Excerpt
#print Acts
#print Cofinal
#check Layers.compose_at
#check Layers.ld
#print axioms Layers.product
#print axioms Layers.ld
#print axioms Layers.right_identity

end LaverCopy.Traces
