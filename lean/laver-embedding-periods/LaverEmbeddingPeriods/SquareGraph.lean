import LaverEmbeddingPeriods.RankCut

/-! No ambient graph of the whole embedding is collected. For any
level A and resident bound B on its images, separation on one
bounded square gives exactly the graph, including no off-domain junk.
This is valid for a full rank cut. For an inner target, membership
in that inner target has to be proved independently. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B x y g : V} {F : V → V}

universe v
variable {I : Type v} {L : I → V}

def RelationCode (m : Rel V) (d : V → V → V) (A B : V) (P : Rel V) (g : V) :=
  ∀ z, m z g ↔ ∃ x y, m x A ∧ m y B ∧ P x y ∧ z=pair d x y

theorem square_code (W : Layers m d S L)
    (aS : m A S) (bS : m B S) (P : Rel V) :
    ∃ g, m g S ∧ RelationCode m d A B P g := by
  obtain ⟨i,ai,bi⟩ := W.joint A B aS bS
  obtain ⟨s,ss,bd⟩ := W.bound i
  obtain ⟨g',gs,r⟩ := W.subsets s ss
    (fun z => ∃ x y, m x A ∧ m y B ∧ P x y ∧ z=pair d x y)
  refine ⟨g',gs,?_⟩
  intro z
  rw [r]
  refine ⟨fun p => p.2,?_⟩
  intro h
  refine ⟨?_,h⟩
  obtain ⟨x,y,xa,yb,_,rfl⟩ := h
  exact bd x y (W.transL i A ai x xa) (W.transL i B bi y yb)

theorem RelationCode.hit {P : Rel V} (h : RelationCode m d A B P g)
    (dbl : Double m d) (xa : m x A) (y : V) :
    m (pair d x y) g ↔ m y B ∧ P x y := by
  rw [h]
  constructor
  · rintro ⟨u,v,_,vb,uv,eq⟩
    obtain ⟨rfl,rfl⟩ := pair_inj dbl eq
    exact ⟨vb,uv⟩
  · rintro ⟨yb,xy⟩
    exact ⟨x,y,xa,yb,xy,rfl⟩

theorem graph_code (W : Layers m d S L)
    (aS : m A S) (bS : m B S) (maps : ∀ x, m x A → m (F x) B) :
    ∃ g, m g S ∧ Graph m d A g F ∧ ∀ z, m z g → ∃ x, m x A ∧ z=pair d x (F x) := by
  obtain ⟨g',gs,h⟩ := square_code W aS bS (fun x y => y=F x)
  refine ⟨g',gs,?_,?_⟩
  · intro x xa y
    exact (h.hit W.dbl xa y).trans ⟨fun p => p.2, fun eq => ⟨eq.symm ▸ maps x xa,eq⟩⟩
  · intro z zg
    obtain ⟨x,y,xa,_,rfl,eq⟩ := (h z).mp zg
    exact ⟨x,xa,eq⟩

theorem resident_piece (W : Layers m d T L) (hs : m S T)
    (tr : Transitive m S) (E : Elementary m S T F) (aS : m A S) :
    ∃ g, m g T ∧ Graph m d A g F := by
  obtain ⟨g',gt,h,_⟩ := graph_code W (W.trans S hs A aS) (E.1 A aS)
    (fun x xa => (E.member (tr A aS x xa) aS).mp xa)
  exact ⟨g',gt,h⟩

#print axioms graph_code
#print axioms resident_piece
#check resident_piece

end LaverCopy.Traces.Cumulative
