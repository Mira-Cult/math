import LaverEmbeddingPeriods.LiftGraph
import LaverEmbeddingPeriods.TraceCarrier

/-! Fixed ranks from one monotone defining formula on the source.
The target model need not carry all ambient low-rank sets at new levels. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
  {D M cap : V} {L o : Index → V} {F : V → V}

def Label (m : Rel V) (D : V) (p : Form) (a x : V) :=
  Sat m D (push a (fun _ => x)) p

def MonotoneIn (m : Rel V) (D : V) (p : Form) :=
  ∀ a x b y, m a D → m x D → m b D → m y D →
    Label m D p a x → Label m D p b y → SetImage.Sub m a b → SetImage.Sub m x y

/-- This is a source-only assumption on a *single unparameterized*
pure definition p, e.g. x is the hierarchy level at ordinal a. -/
def Ranked (m : Rel V) (D : V) (L o : Index → V) :=
  ∃ p, MonotoneIn m D p ∧ ∀ i, Label m D p (o i) (L i)

def linkRank (p : Form) : Form :=
  .all (.all (.all (.all
    (.imp (scope p none (fun i => if i=0 then 3 else 2))
      (.imp (scope p none (fun i => if i=0 then 1 else 0))
        (.imp (inc 3 1) (inc 2 0)))))))

theorem rank_code (tr : Transitive m D) (σ : Nat → V) (p : Form) :
    Sat m D σ (linkRank p) ↔ MonotoneIn m D p := by
  let U := fun a x b y => push y (push b (push x (push a σ)))
  have desc (a x b y : V) (aD : m a D) (xD : m x D) :
      Sat m D (U a x b y)
        (.imp (scope p none (fun i => if i=0 then 3 else 2))
          (.imp (scope p none (fun i => if i=0 then 1 else 0))
            (.imp (inc 3 1) (inc 2 0)))) ↔
      (Label m D p a x → Label m D p b y → SetImage.Sub m a b → SetImage.Sub m x y) := by
    have left : (fun i => U a x b y (if i=0 then 3 else 2)) = push a (fun _ => x) := by
      funext i; cases i <;> rfl
    have right : (fun i => U a x b y (if i=0 then 1 else 0)) = push b (fun _ => y) := by
      funext i; cases i <;> rfl
    have q : localTo m D (U a x b y) none := True.intro
    simp only [Sat,scope_code tr _ _ _ _ q,left,right,
      inc_code tr (U a x b y) 3 1 aD,inc_code tr (U a x b y) 2 0 xD]
    rfl
  exact ⟨fun h a x b y ha hx hb hy => (desc a x b y ha hx).mp (h a ha x hx b hb y hy),
    fun h a ha x hx b hb y hy => (desc a x b y ha hx).mpr (h a x b y ha hx hb hy)⟩

theorem map_label {p : Form} {a x : V}
    (E : Elementary m D M F) (aD : m a D) (xD : m x D)
    (h : Label m D p a x) : Label m M p (F a) (F x) := by
  have here : ∀ i, m (push a (fun _ => x) i) D := by
    intro i; cases i
    · exact aD
    · exact xD
  have eq : (fun i => F (push a (fun _ => x) i)) = push (F a) (fun _ => F x) := by
    funext i; cases i <;> rfl
  unfold Label
  rw [←eq]
  exact (E.2 _ _ here).mp h

theorem Tower.act (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (tr : Transitive m M) (inclM : Elementary m D M id)
    (E : Elementary m D M F) : LayerMap m D L o M F := by
  obtain ⟨p,mono,labels⟩ := rank
  have step (i : Index) : SetImage.Sub m (L i) (F (L i)) ∧
      (F (o i) = o i → F (L i) = L i) := by
    have aD := W.low _ (W.level i)
    have xD := W.layer i
    have gt := (inclM.2 (linkRank p) (fun _ => o i) (fun _ => aD)).mp
      ((rank_code W.trans _ p).mpr mono)
    have up : MonotoneIn m M p := (rank_code tr _ _).mp gt
    have ax : Label m M p (o i) (L i) := map_label inclM aD xD (labels i)
    have by' := map_label E aD xD (labels i)
    have aM := inclM.1 _ aD
    have xM := inclM.1 _ xD
    have bM := E.1 _ aD
    have yM := E.1 _ xD
    have ab : SetImage.Sub m (o i) (F (o i)) := by
      have alpha := W.ord.child (W.level i)
      rcases E.rise W.trans tr W.wf W.ext aD alpha with eq|lt
      · rw [eq]; exact incl _
      · exact (E.ordinal W.trans tr aD alpha).1 _ lt
    have xy := up _ _ _ _ aM xM bM yM ax by' ab
    refine ⟨xy,fun eq => incl_eq W.ext ?_ xy⟩
    exact up _ _ _ _ bM yM aM xM by' ax (by rw [eq]; exact incl _)
  exact ⟨⟨incl _,W.trans,tr,E,fun i => (step i).1⟩,fun i => (step i).2⟩

#print axioms rank_code
#print axioms Tower.act

/-- All candidates have resident graphs on small pieces. For the outer
target N these come from amenability; for smaller targets it suffices to
keep a code in N agreeing on D, not a relation with domain exactly D. -/
structure Real (m : Rel V) (d : V → V → V) (D N : V) (L : Index → V)
    (M : V) (F : V → V) : Prop where
  tr : Transitive m M
  incl : Elementary m D M id
  ele : Elementary m D M F
  depth : M=N ∨ m M N
  pieces : ∀ i, ∃ g, m g N ∧ Graph m d (L i) g F

variable {N : V}

theorem Real.below (h : Real m d D N L M F) (tr : Transitive m N) :
    SetImage.Sub m M N := by
  rcases h.depth with eq|lt
  · rw [eq]; exact SetImage.incl _
  · exact tr _ lt

theorem real_adm (W : Tower m d D cap L o) (rank : Ranked m D L o) :
    Admissible m D L o (Real m d D N L) :=
  fun _ _ h => W.act rank h.tr h.incl h.ele

theorem Layers.idPiece (W : Layers m d D L) (i : Index) :
    ∃ B, m B D ∧ Graph m d (L i) B id := by
  obtain ⟨P,pD,allP⟩ := W.bound i
  obtain ⟨B,bD,bc⟩ := W.subsets P pD (fun q => ∃ x, m x (L i) ∧ q=pair d x x)
  refine ⟨B,bD,fun x xa y => ?_⟩
  rw [bc]
  constructor
  · rintro ⟨_,w,_,eq⟩
    obtain ⟨a,b⟩ := pair_inj W.dbl eq
    exact b.trans a.symm
  · intro eq
    change y = x at eq
    subst y
    exact ⟨allP x x xa xa,x,xa,rfl⟩
/-- Identity charts can be built by low separation, without supplying
an external graph for id on the entire source. -/
theorem real_id (W : Layers m d D L) (tr : Transitive m N) (dN : m D N) :
    Real m d D N L D id := by
  refine ⟨W.trans,Elementary.id m D,Elementary.id m D,Or.inr dN,fun i => ?_⟩
  obtain ⟨B,bD,g⟩ := W.idPiece i
  exact ⟨B,tr _ dN _ bD,g⟩

#print axioms real_adm
#print axioms real_id

end LaverCopy.Traces
