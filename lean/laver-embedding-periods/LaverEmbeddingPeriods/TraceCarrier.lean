import LaverEmbeddingPeriods.TraceCritical

/-! A genuine trace carrier, its multiplication, and accessible
proper left successors. The target witnesses descend by membership.
No global choice of realizing models or minimum rank is used. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v}

abbrev Family (V : Type u) := V → (V → V) → Prop

/-- The ambient family has not yet been checked for the last
strict-movement clause. The diagonal segment does that separately. -/
def Denotes (m : Rel V) (D cap : V) (A : Family V) (R : Rel V) :=
  (∃ c, Segment m cap R c) ∧ ∃ M F, A M F ∧ R = read m D F

abbrev Carrier (m : Rel V) (D cap : V) (A : Family V) :=
  {R : Rel V // Denotes m D cap A R}

def Admissible (m : Rel V) (D : V) (L o : Index → V) (A : Family V) :=
  ∀ M F, A M F → LayerMap m D L o M F

/-- The geometric source port. Arbitrarily far out, reflecting the
right trace gives an excerpt, an elementary lifted action and a smaller
target accepted as a candidate. This *does not* presuppose the resulting
trace, its critical point, or a relation between products and targets. -/
def Supply (m : Rel V) (d : V → V → V) (D cap : V) (L : Index → V) (A : Family V) :=
  ∀ M N F G c t, A M F → A N G →
    Segment m cap (read m D F) c → Segment m cap (read m D G) t →
    read m D F ≠ read m D id → ∀ z, m z D → ∃ k g Bounded K P,
    m z (L k) ∧ Excerpt m d D (L k) F G g Bounded K ∧
    Acts m D L (F (L k)) P K ∧ A P K ∧ m P M

variable {m : Rel V} {d : V → V → V} {D cap : V} {L o : Index → V}
  {A : Family V} {F G : V → V} {c t M N : V}

noncomputable def crit (x : Carrier m D cap A) := Classical.choose x.property.1

theorem crit_spec (x : Carrier m D cap A) : Segment m cap x.val (crit x) :=
  Classical.choose_spec x.property.1

theorem bounded (x : Carrier m D cap A) : Restricted m D x.val := by
  obtain ⟨M,F,_,eq⟩ := x.property.2
  rw [eq]
  exact read_on _

theorem lower_supply (s : Supply m d D cap L A) (f : A M F) (g : A N G)
    (p : Segment m cap (read m D F) c) (q : Segment m cap (read m D G) t)
    (ne : read m D F ≠ read m D id) : Cofinal m d D L F G := by
  intro z zd
  obtain ⟨k,h,B,K,P,mz,e,a,_,_⟩ := s M N F G c t f g p q ne z zd
  exact ⟨k,h,B,K,P,mz,e,a⟩

variable (W : Tower m d D cap L o)
    (adm : Admissible m D L o A) (s : Supply m d D cap L A)
include W adm

theorem critical_id (x : Carrier m D cap A) :
    crit x = cap ↔ x.val = read m D id := by
  obtain ⟨M,F,f,eq⟩ := x.property.2
  have seg := crit_spec x
  rw [eq] at seg
  rw [eq]
  exact W.is_identity (adm _ _ f) seg

include s

theorem descend (f : A M F) (g : A N G)
    (p : Segment m cap (read m D F) c) (q : Segment m cap (read m D G) t)
    (ne : read m D F ≠ read m D id) :
    ∃ P K, m P M ∧ A P K ∧ star m d D L (read m D F) (read m D G) = read m D K := by
  have hc : m c cap := p.1.elim id (fun eq =>
    False.elim (ne ((W.is_identity (adm _ _ f) p).mp eq)))
  obtain ⟨k,code,small,K,P,_,e,_,a,low⟩ := s M N F G c t f g p q ne c (W.low _ hc)
  exact ⟨P,K,low,a,W.toLayers.product (adm _ _ f).1 e⟩

theorem closed (x y : Carrier m D cap A) :
    Denotes m D cap A (star m d D L x.val y.val) := by
  by_cases yes : x.val = read m D id
  · rw [yes]
    unfold id
    rw [W.toLayers.fixed (bounded y)]
    exact y.property
  obtain ⟨M,F,f,eq⟩ := x.property.2
  obtain ⟨N,G,g,et⟩ := y.property.2
  have p := crit_spec x
  have q := crit_spec y
  rw [eq] at p yes
  rw [et] at q
  rw [eq,et]
  obtain ⟨P,K,_,a,h⟩ := descend W adm s f g p q yes
  exact ⟨W.total_segment (adm _ _ f) (adm _ _ g) q,P,K,a,h⟩

def product (x y : Carrier m D cap A) : Carrier m D cap A :=
  ⟨_,closed W adm s x y⟩

omit adm s in
def unit (hid : A D id) : Carrier m D cap A :=
  ⟨read m D id, ⟨cap,W.id_segment⟩, D,id,hid,rfl⟩

theorem left_id (hid : A D id) (x : Carrier m D cap A) :
    product W adm s (unit W hid) x = x :=
  Subtype.ext (W.toLayers.fixed (bounded x))

theorem left_distrib (x y z : Carrier m D cap A) :
    product W adm s x (product W adm s y z) =
      product W adm s (product W adm s x y) (product W adm s x z) := by
  apply Subtype.ext
  change star m d D L x.val (star m d D L y.val z.val) =
      star m d D L (star m d D L x.val y.val) (star m d D L x.val z.val)
  obtain ⟨M,F,f,eq⟩ := x.property.2
  obtain ⟨N,G,g,et⟩ := y.property.2
  have p := crit_spec x
  have q := crit_spec y
  rw [eq] at p
  rw [et] at q
  rw [eq,et]
  exact W.toLayers.ld (adm _ _ f).1 (adm _ _ g).1 (lower_supply s f g p q) (bounded z)

/-- The sole predecessor relation needed by the finite endgame. -/
def falls (d : V → V → V) (L : Index → V) (j y x : Carrier m D cap A) :=
  x.val ≠ read m D id ∧ y.val = star m d D L x.val j.val

omit W adm s in
theorem fall_is_step (w : Tower m d D cap L o) (a : Admissible m D L o A)
    (h : Supply m d D cap L A) (hid : A D id)
    (j x : Carrier m D cap A) (ne : x ≠ unit w hid) :
    falls d L j (product w a h x j) x :=
  ⟨fun eq => ne (Subtype.ext eq),rfl⟩

/-- For *every* target realizing x, the next step has a realization
in a member of that target. Foundation suffices; no global minimum,
ordinal-height comparison, or dependent choice. -/
theorem foundation (j : Carrier m D cap A) : WellFounded (falls d L j) := by
  obtain ⟨N,G,g,ej⟩ := j.property.2
  have q := crit_spec j
  rw [ej] at q
  have accessible : ∀ M x F, A M F → x.val = read m D F → Acc (falls d L j) x := by
    intro M
    induction M using W.wf.induction with
    | h M ih =>
      intro x F f eq
      have p := crit_spec x
      rw [eq] at p
      apply Acc.intro
      intro y edge
      obtain ⟨ne,h⟩ := edge
      rw [eq,ej] at h
      rw [eq] at ne
      obtain ⟨P,K,pm,a,t⟩ := descend W adm s f g p q ne
      exact ih _ pm y K a (h.trans t)
  constructor
  intro x
  obtain ⟨M,F,f,eq⟩ := x.property.2
  exact accessible _ x F f eq

#print Supply
#check foundation
#print axioms closed
#print axioms left_distrib
#print axioms foundation

end LaverCopy.Traces
