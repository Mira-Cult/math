import LaverEmbeddingPeriods.UltraCritical

/-! Read the concentration clause directly on representatives. This
does not ask M to compute order types of any external sets. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {V : Type u} {m : Rel V} {H : V → V} {B M a b κ τ S T : V}
    {U : (Points m τ → Prop) → Prop} {c : Rep m B (Points m τ) → V}

def Enumerates (m : Rel V) (a b x : V) (r : V → V) :=
  (∀ y, m y a → m (r y) x ∧ m (r y) b) ∧
  (∀ u, m u b → m u x → ∃ y, m y a ∧ r y=u) ∧
  (∀ y z, m y a → m z a → (m y z ↔ m (r y) (r z)))

def Window (m : Rel V) (a b x : V) := ∃ r, Enumerates m a b x r

/-- Rigidity via a total back-and-forth relation. -/
theorem rigid (wf : WellFounded m) (ext : Ext m) (ta : Transitive m a)
    (tb : Transitive m b) (P : V → V → Prop)
    (forth : ∀ x, m x a → ∃ y, m y b ∧ P x y)
    (back : ∀ y, m y b → ∃ x, m x a ∧ P x y)
    (order : ∀ x y z w, P x y → P z w → (m x z ↔ m y w)) : a=b := by
  have fix (x : V) : ∀ y, m x a → m y b → P x y → x=y := by
    induction x using wf.induction with
    | h x ih =>
      intro y xa yb xy
      apply ext
      intro z
      constructor
      · intro zx
        have za := ta _ xa _ zx
        obtain ⟨w,wb,zw⟩ := forth z za
        rw [ih z zx w za wb zw]
        exact (order _ _ _ _ zw xy).mp zx
      · intro zy
        have zb := tb _ yb _ zy
        obtain ⟨w,wa,wz⟩ := back z zb
        have wx := (order _ _ _ _ wz xy).mpr zy
        rwa [ih w wx z wa zb wz] at wx
  apply ext
  intro x
  constructor
  · intro xa
    obtain ⟨y,yb,xy⟩ := forth x xa
    rwa [fix x y xa yb xy]
  · intro xb
    obtain ⟨z,za,zx⟩ := back x xb
    rwa [fix z x za xb zx] at za

def Seen (m : Rel V) (B a : V) {τ : V}
    (U : (Points m τ → Prop) → Prop) (c : Rep m B (Points m τ) → V)
    (r : Points m τ → V → V) (x y : V) :=
  ∃ f, x=c f ∧ U (fun i => m (f i).val a ∧ r i (f i).val=y)

theorem seen_order (q : QuotientLaw m B U M c) (u : Ultra U)
    (r : Points m τ → V → V)
    (good : U (fun i => Enumerates m a b i.val (r i)))
    (x y z w : V) (xy : Seen m B a U c r x y)
    (zw : Seen m B a U c r z w) : m x z ↔ m y w := by
  obtain ⟨f,rfl,fY⟩ := xy
  obtain ⟨g,rfl,gW⟩ := zw
  have same : U (fun i => m (f i).val (g i).val ↔ m y w) := by
    refine u.up (u.meet good (u.meet fY gW)) ?_
    rintro i ⟨p,⟨fa,ey⟩,⟨ga,ew⟩⟩
    rw [←ey,←ew]
    exact p.2.2 _ _ fa ga
  exact (q.below f g).trans ((u.bi_iff.mp same).trans u.constant)

theorem Measure.shift (h : Measure m κ τ U) (q : QuotientLaw m B U M c)
    (base : Idx m B) (wf : WellFounded m) (ext : Ext m) (src : Transitive m B)
    (oa : Ordinal m a) (ob : Ordinal m b) (aB : m a B) (bt : Sub m b τ)
    (concentrates : U (fun x => Window m a b x.val)) :
    embed c base a=b := by
  obtain ⟨r,good⟩ := h.select (fun x => x)
    (fun i f => Enumerates m a b i.val f) concentrates
  have E := q.elementary h.toUltra base
  refine rigid wf ext (E.ordinal src q.trans aB oa).1 ob.1
    (Seen m B a U c r) ?_ ?_ (seen_order q h.toUltra r good)
  · intro z za
    obtain ⟨f,rfl⟩ := (q.all z).mp (q.trans _ (E.1 _ aB) _ za)
    have fa := (q.lift_point h.toUltra base aB f).mp za
    let P := fun y i => m y b ∧ r i (f i).val=y
    have point : U (fun i => ∃ y, m y i.val ∧ P y i) := by
      refine h.up (h.meet good fa) ?_
      rintro i ⟨p,t⟩
      obtain ⟨hit,low⟩ := p.1 _ t
      exact ⟨_,hit,low,rfl⟩
    obtain ⟨y,_,hy⟩ := h.press P point
    obtain ⟨_,yb,_⟩ := h.some hy
    exact ⟨y,yb,f,rfl,h.up (h.meet fa hy) (fun _ t => ⟨t.1,t.2.2⟩)⟩
  · intro y yb
    have some : U (fun i => ∃ z : Idx m B, m z.val a ∧ r i z.val=y) := by
      refine h.up (h.meet good (h.fine y (bt y yb))) ?_
      rintro i ⟨p,inX⟩
      obtain ⟨z,za,e⟩ := p.2.1 _ yb inX
      exact ⟨⟨z,src _ aB _ za⟩,za,e⟩
    obtain ⟨f,hf⟩ := h.select base (fun i z => m z.val a ∧ r i z.val=y) some
    exact ⟨c f,(q.lift_point h.toUltra base aB f).mpr
      (h.up hf (fun _ t => t.1)),f,rfl,hf⟩

#print axioms rigid
#print axioms Measure.shift
#check Measure.shift

end LaverCopy.Traces.Cumulative.Power
