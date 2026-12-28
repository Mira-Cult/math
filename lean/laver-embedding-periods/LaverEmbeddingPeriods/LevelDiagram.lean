import LaverEmbeddingPeriods.TarskiCut

/-! A pure monotone level definition by bounded rank-membership
diagrams. Neither a rank function nor a level-defining formula is an
additional assumption. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.LevelDiagram
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D a b x y H K cap : V} {L o : Index → V} {i j : Index}

def field (m : Rel V) (d : V → V → V) (H c z : V) :=
  m (pair d c z) H

def Pane (m : Rel V) (d : V → V → V) (D H a x : V) :=
  ∀ z, m z D → (field m d H a z ↔ m z x)

/-- At β, a set belongs exactly when it is a subset of an earlier
level. For β=0 the existential is empty. -/
def Recurs (m : Rel V) (d : V → V → V) (D H a : V) :=
  ∀ c, m c D → m c a ∨ c=a → ∀ z, m z D →
    (field m d H c z ↔ ∃ e, m e c ∧ ∀ w, m w z → field m d H e w)

def Names (m : Rel V) (d : V → V → V) (D a x : V) :=
  Transitive m a ∧ ∃ H, m H D ∧ Pane m d D H a x ∧ Recurs m d D H a

def paneF (a x h : Nat) : Form :=
  .all (.bi (hit (h+1) (a+1) 0) (.mem 0 (x+1)))

def recursF (a h : Nat) : Form :=
  .all (.imp (.or (.mem 0 (a+1)) (.eq 0 (a+1)))
    (.all (.bi (hit (h+2) 1 0)
      (.ex (.and (.mem 0 2)
        (.all (.imp (.mem 0 2) (hit (h+4) 1 0))))))))

def namesF : Form :=
  .and (transF 0) (.ex (.and (paneF 1 2 0) (recursF 1 0)))

theorem names_code (ext : Ext m) (dbl : Double m d) (tr : Transitive m D)
    (aD : m a D) :
    Label m D namesF a x ↔ Names m d D a x := by
  let σ := push a (fun _ => x)
  refine and_congr (trans_code tr σ 0 aD) (exists_congr fun H => ?_)
  have pane (hD : m H D) :
      Sat m D (push H σ) (paneF 1 2 0) ↔ Pane m d D H a x := by
    constructor
    · intro h z zD
      exact (abs_hit ext dbl tr hD aD zD).symm.trans (h z zD)
    · intro h z zD
      exact (abs_hit ext dbl tr hD aD zD).trans (h z zD)
  have recurs (hD : m H D) :
      Sat m D (push H σ) (recursF 1 0) ↔ Recurs m d D H a := by
    constructor
    · intro h c cd ca z zd
      refine (abs_hit ext dbl tr hD cd zd).symm.trans ((h c cd ca z zd).trans ?_)
      constructor
      · rintro ⟨e,ed,ec,k⟩
        exact ⟨e,ec,fun w wz =>
          (abs_hit ext dbl tr hD ed (tr _ zd _ wz)).mp (k _ (tr _ zd _ wz) wz)⟩
      · rintro ⟨e,ec,k⟩
        have ed := tr _ cd _ ec
        exact ⟨e,ed,ec,fun w wd wz => (abs_hit ext dbl tr hD ed wd).mpr (k w wz)⟩
    · intro h c cd ca z zd
      refine (abs_hit ext dbl tr hD cd zd).trans ((h c cd ca z zd).trans ?_)
      constructor
      · rintro ⟨e,ec,k⟩
        have ed := tr _ cd _ ec
        exact ⟨e,ed,ec,fun w wd wz => (abs_hit ext dbl tr hD ed wd).mpr (k w wz)⟩
      · rintro ⟨e,ed,ec,k⟩
        exact ⟨e,ec,fun w wz =>
          (abs_hit ext dbl tr hD ed (tr _ zd _ wz)).mp (k _ (tr _ zd _ wz) wz)⟩
  exact ⟨fun ⟨hd,p,r⟩ => ⟨hd,(pane hd).mp p,(recurs hd).mp r⟩,
    fun ⟨hd,p,r⟩ => ⟨hd,(pane hd).mpr p,(recurs hd).mpr r⟩⟩

/-- No uniqueness axiom for diagrams is used. Membership induction
forces agreement in every shared interior row. -/
theorem agree (wf : WellFounded m) (tr : Transitive m D)
    (ha : Transitive m a) (hb : Transitive m b)
    (r : Recurs m d D H a) (s : Recurs m d D K b) (c : V) :
    m c D → m c a → m c b → ∀ z, m z D → (field m d H c z ↔ field m d K c z) := by
  induction c using wf.induction with
  | h c ih =>
    intro cd ca cb z zd
    rw [r _ cd (Or.inl ca) z zd,s _ cd (Or.inl cb) z zd]
    constructor
    · rintro ⟨e,ec,k⟩
      exact ⟨e,ec,fun w wz =>
        (ih _ ec (tr _ cd _ ec) (ha _ ca _ ec) (hb _ cb _ ec) w (tr _ zd _ wz)).mp (k w wz)⟩
    · rintro ⟨e,ec,k⟩
      exact ⟨e,ec,fun w wz =>
        (ih _ ec (tr _ cd _ ec) (ha _ ca _ ec) (hb _ cb _ ec) w (tr _ zd _ wz)).mpr (k w wz)⟩

theorem mono (ext : Ext m) (dbl : Double m d) (tr : Transitive m D)
    (wf : WellFounded m) : MonotoneIn m D namesF := by
  intro a x b y ad xd bd _ ax by' ab z zx
  obtain ⟨ta,H,_,px,r⟩ := (names_code ext dbl tr ad).mp ax
  obtain ⟨tb,K,_,py,s⟩ := (names_code ext dbl tr bd).mp by'
  have zd := tr _ xd _ zx
  obtain ⟨e,ea,k⟩ := (r _ ad (Or.inr rfl) z zd).mp ((px z zd).mpr zx)
  have eb := ab _ ea
  refine (py z zd).mp ((s _ bd (Or.inr rfl) z zd).mpr ⟨e,eb,fun w wz => ?_⟩)
  exact (agree wf tr ta tb r s e (tr _ ad _ ea) ea eb w (tr _ zd _ wz)).mp (k w wz)

/-- This proof precedes the derivation of Ranked, so monotonicity
of the actual layers may not be imported from that predicate. -/
theorem layers_mono (W : Tower m d D cap L o) (step : StepUp m D L o)
    (sub : SetImage.Sub m (o i) (o j)) : SetImage.Sub m (L i) (L j) := by
  intro z zi
  obtain ⟨k,ki,below⟩ := W.lower i z zi
  exact step k j (sub _ ki) z (W.inside zi) below

/-- One bounded diagram, containing row i as well as every earlier row.
The separation predicate gives exact negative readings, including for
arguments above the chosen square. -/
theorem diagram (W : Tower m d D cap L o) (full : Full m cap o)
    (step : StepUp m D L o) (i : Index) :
    ∃ H, m H D ∧ ∀ j, SetImage.Sub m (o j) (o i) →
      ∀ z, field m d H (o j) z ↔ m z (L j) := by
  obtain ⟨k,ik⟩ := W.above _ (W.level i)
  obtain ⟨P,pD,ok⟩ := W.bound k
  let good := fun w => ∃ j z, SetImage.Sub m (o j) (o i) ∧ m z (L j) ∧ w=pair d (o j) z
  obtain ⟨H,hD,code⟩ := W.subsets P pD good
  refine ⟨H,hD,fun j ji z => ?_⟩
  unfold field
  rw [code]
  constructor
  · rintro ⟨_,r,t,_,tr,e⟩
    obtain ⟨eq,rfl⟩ := pair_inj W.dbl e
    exact (full.unique eq) ▸ tr
  · intro zj
    have jk : m (o j) (o k) := by
      rcases (W.ord.child (W.level j)).sub_cases (W.ord.child (W.level i))
          W.wf W.ext ji with eq|lt
      · rw [←eq]; exact ik
      · exact (W.ord.child (W.level k)).1 _ ik _ lt
    have zj' := layers_mono W step ((W.ord.child (W.level k)).1 _ jk) z zj
    exact ⟨ok _ _ (W.contains k _ jk) zj',j,z,ji,zj,rfl⟩

theorem names_level (W : Tower m d D cap L o) (full : Full m cap o)
    (step : StepUp m D L o) (i : Index) : Names m d D (o i) (L i) := by
  obtain ⟨H,hd,h⟩ := diagram W full step i
  refine ⟨(W.ord.child (W.level i)).1,H,hd,fun z _ => h i (incl _) z,?_⟩
  intro c _ ci z zd
  have cc : m c cap := by
    rcases ci with lt|eq
    · exact W.ord.1 _ (W.level i) _ lt
    · rw [eq]; exact W.level i
  obtain ⟨j,rfl⟩ := full.covers _ cc
  have ji : SetImage.Sub m (o j) (o i) := by
    rcases ci with lt|eq
    · exact (W.ord.child (W.level i)).1 _ lt
    · rw [eq]; exact incl _
  rw [h _ ji]
  constructor
  · intro zj
    obtain ⟨k,kj,sub⟩ := W.lower _ _ zj
    have ki := incl_trans ((W.ord.child (W.level j)).1 _ kj) ji
    exact ⟨o k,kj,fun w wz => (h _ ki _).mpr (sub _ wz)⟩
  · rintro ⟨e,ej,ex⟩
    obtain ⟨k,rfl⟩ := full.covers _ (W.ord.1 _ (W.level j) _ ej)
    have ki := incl_trans ((W.ord.child (W.level j)).1 _ ej) ji
    exact step k j ej z zd (fun w wz => (h _ ki _).mp (ex w wz))

theorem ranked (W : Tower m d D cap L o) (full : Full m cap o)
    (step : StepUp m D L o) : Ranked m D L o :=
  ⟨namesF,mono W.ext W.dbl W.trans W.wf,fun i =>
    (names_code W.ext W.dbl W.trans (W.low _ (W.level i))).mpr (names_level W full step i)⟩

#print axioms names_code
#print axioms agree
#print axioms mono
#print axioms diagram
#print axioms ranked

end LaverCopy.Traces.LevelDiagram
