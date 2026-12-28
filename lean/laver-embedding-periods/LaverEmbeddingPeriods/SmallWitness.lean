import LaverEmbeddingPeriods.LayerRank

/-! The two cases of the reflection witness, and the exact interface
to a pure satisfaction formula for *set-sized* structures. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
  {D N M S A B C g h : V} {L o : Index → V} {F G : V → V}

/-- All arguments checked by the quoter are individually resident.
A graph is checked on A, not required to have domain exactly A. -/
def Quoter (m : Rel V) (d : V → V → V) (S : V) (q : Form) :=
  ∀ A C g, m A S → m C S → m g S → Transitive m A → Transitive m C →
    (Sat m S (triple A C g) q ↔
      ∃ G, Graph m d A g G ∧ Elementary m A C G)

def Small (m : Rel V) (d : V → V → V) (S A B : V) :=
  ∃ C g G, m C S ∧ m g S ∧ Transitive m C ∧ Elementary m A C id ∧
    Graph m d A g G ∧ Elementary m A C G ∧ Records m d A B G

theorem graph_transport (gr : Graph m d A g F) (gr' : Graph m d A g G)
    (e : Elementary m A C F) : Elementary m A C G := by
  have same (x : V) (xa : m x A) : F x=G x :=
    (gr' _ xa _).mp ((gr _ xa _).mpr rfl)
  refine ⟨fun x xa => (same x xa) ▸ e.1 _ xa,fun p σ hσ => ?_⟩
  have eq : (fun i => G (σ i)) = (fun i => F (σ i)) :=
    funext fun i => (same _ (hσ i)).symm
  rw [eq]
  exact e.2 p σ hσ

def args (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _+2 => c

theorem scoped3 (tr : Transitive m S) (σ : Nat → V) (q : Form)
    (a b c : Nat) :
    Sat m S σ (scope q none (args a b c)) ↔
    Sat m S (triple (σ a) (σ b) (σ c)) q := by
  have ok : localTo m S σ none := True.intro
  have eq : (fun i => σ (args a b c i)) = triple (σ a) (σ b) (σ c) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [scope_code tr _ _ _ _ ok,eq]
  rfl

/-- Environment before the two quantifiers: A, B, identity-graph h.
After them: g, C, A, B, h. The same quoter is called on h and g. -/
def smallBody (q : Form) : Form :=
  .and (transF 1) (.and (scope q none (args 2 1 4))
    (.and (scope q none (args 2 1 0)) (scope records none (args 2 3 0))))

def smallForm (q : Form) : Form := .ex (.ex (smallBody q))

theorem small_code {q : Form} (ext : Ext m) (dbl : Double m d) (tr : Transitive m S)
    (aS : m A S) (bS : m B S) (hS : m h S) (ta : Transitive m A)
    (hid : Graph m d A h id) (quote : Quoter m d S q) :
    Sat m S (triple A B h) (smallForm q) ↔ Small m d S A B := by
  let U := fun C g => push g (push C (triple A B h))
  have peel (C g : V) (cs : m C S) :
      Sat m S (U C g) (smallBody q) ↔
      Transitive m C ∧ Sat m S (triple A C h) q ∧ Sat m S (triple A C g) q ∧
      Sat m S (triple A B g) records := by
    simp only [smallBody,Sat,trans_code tr (U C g) 1 cs,
      scoped3 tr (U C g) q,scoped3 tr (U C g) records]
    rfl
  constructor
  · rintro ⟨C,cs,g,gs,test⟩
    obtain ⟨tc,i,j,r⟩ := (peel C g cs).mp test
    obtain ⟨_,gi,ei⟩ := (quote A C h aS cs hS ta tc).mp i
    obtain ⟨G,gr,e⟩ := (quote A C g aS cs gs ta tc).mp j
    exact ⟨C,g,G,cs,gs,tc,graph_transport gi hid ei,gr,e,
      (records_code ext dbl tr (triple A B g) aS bS gs gr).mp r⟩
  · rintro ⟨C,g,G,cs,gs,tc,e,gr,f,r⟩
    exact ⟨C,cs,g,gs,(peel C g cs).mpr ⟨tc,
      (quote _ _ _ aS cs hS ta tc).mpr ⟨id,hid,e⟩,
      (quote _ _ _ aS cs gs ta tc).mpr ⟨G,gr,f⟩,
      (records_code ext dbl tr (triple A B g) aS bS gs gr).mpr r⟩⟩

variable {i : Index}

theorem target_restrict (e : Elementary m A N G) (sub : Elementary m C N id)
    (maps : ∀ x, m x A → m (G x) C) : Elementary m A C G := by
  refine ⟨maps, fun p σ hσ => ?_⟩
  exact (e.2 p _ hσ).trans (sub.2 p _ (fun j => maps _ (hσ j))).symm

/-- Either use the given interior target or take G(A) for the outer
case. In particular, never pass N, nor the unrestricted G, as a
parameter to satisfaction inside N. -/
theorem Real.witness (W : Layers m d D L) (r : Real m d D N L M G)
    (cut : Elementary m (L i) D id) (bounds : SetImage.Sub m (L i) (G (L i)))
    (rec : Records m d (L i) B G) : Small m d N (L i) B := by
  obtain ⟨g,gN,gr⟩ := r.pieces i
  have aD := W.layer i
  have inc := cut.restrict r.incl
  have rest := cut.restrict r.ele
  rcases r.depth with eq|lt
  · subst M
    have sub := r.ele.lift_whole W.ext W.dbl W.trans r.tr aD cut
    have maps (x : V) (xa : m x (L i)) : m (G x) (G (L i)) :=
      (r.ele.member (W.inside xa) aD).mp xa
    exact ⟨G (L i),g,G,r.ele.1 _ aD,gN,
      r.ele.transitive W.trans r.tr aD (W.transL i),
      Elementary.middle bounds inc sub,gr,target_restrict rest sub maps,rec⟩
  · exact ⟨M,g,G,lt,gN,r.tr,inc,gr,rest,rec⟩

/-- D≺N reflects one finite assertion. The only formula premise is
correct semantics of q for triples of resident objects, checked
at D and N. No assumed reflection principle for Small is used. -/
theorem Layers.reflect (W : Layers m d D L) (tr : Transitive m N)
    (e : Elementary m D N id)
    (q : Form) (qD : Quoter m d D q) (qN : Quoter m d N q)
    (bD : m B D) (inN : Small m d N (L i) B) : Small m d D (L i) B := by
  obtain ⟨h,hD,hid⟩ := W.idPiece i
  have aD := W.layer i
  have move := e.2 (smallForm q) _ (triple_in aD bD hD)
  have n := (small_code W.ext W.dbl tr (e.1 _ aD) (e.1 _ bD) (e.1 _ hD)
    (W.transL i) hid qN).mpr inN
  exact (small_code W.ext W.dbl W.trans aD bD hD (W.transL i) hid qD).mp
    (move.mpr n)

#print axioms small_code
#print axioms Real.witness
#print axioms Layers.reflect

end LaverCopy.Traces
