import LaverEmbeddingPeriods.LevelBounds
import LaverEmbeddingPeriods.RelSyntax

/-! The decisive inverse-graph argument. It does not need an
enumeration of all of a rank as a smaller ordinal, nor assume that
all low subsets belong to the target before proving fullness. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

open Binary

theorem inverse_total (dbl : Double m d) (inj : Injects m b p)
    (xs : Image m b p X) (gr : Image m b (fun i => pair d (p i) i) g) :
    Total m d X b g := by
  intro x hx
  obtain ⟨i,ib,rfl⟩ := (xs x).mp hx
  refine ⟨i,ib,?_⟩
  intro y
  rw [gr]
  constructor
  · rintro ⟨j,jb,eq⟩
    obtain ⟨same,rfl⟩ := pair_inj dbl eq
    exact (inj _ ib _ jb same).symm
  · intro eq
    rw [eq]
    exact ⟨i,ib,rfl⟩

theorem inverse_unbounded (wf : WellFounded m) (xs : Image m b p X)
    (gr : Image m b (fun i => pair d (p i) i) g) :
    ¬ Shrinks m d X b g := by
  rintro ⟨c,cb,small⟩
  have xc : m (p c) X := (xs _).mpr ⟨c,cb,rfl⟩
  obtain ⟨y,yc,u⟩ := small _ xc
  have eq := (u c).mp ((gr _).mpr ⟨c,cb,rfl⟩)
  exact no_self wf c (show m c c from eq.symm ▸ yc)

theorem stage_down (h : Stage m H b) (xb : m X (H b)) (sub : Sub m Y X) :
    m Y (H b) := by
  obtain ⟨a,ab,small⟩ := (h _).mp xb
  exact (h _).mpr ⟨a,ab,incl_trans sub small⟩

theorem carry_low (wf : WellFounded m) (dbl : Double m d)
    (tr : Transitive m M) (pairs : Paired m d M)
    (closed : Closed m M Γ) (small : Sub m b Γ) (ob : Ordinal m b)
    (stage : Stage m H b) (bm : m b M)
    (real : Relative m M (H b) Y) (bound : LevelBound m d M Y b)
    (xb : m X (H b)) (inside : Sub m X M)
    (into : ∀ x, m x X → m (f x) M) : Carries m M X f := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨p,px,inj⟩ := absent_range wf closed ob small into miss
  have low : ∀ i, m i b → m (p i) M := fun i ib => inside _ (px i ib)
  obtain ⟨Z,zm,zs⟩ := closed b ob small p low
  have sub : Sub m Z X := by
    intro z zz
    obtain ⟨i,ib,rfl⟩ := (zs z).mp zz
    exact px i ib
  have zy := (real Z).mpr ⟨stage_down stage xb sub,zm⟩
  obtain ⟨g',gm,gr⟩ := closed b ob small (fun i => pair d (p i) i)
    (fun i ib => pairs _ _ (low i ib) (tr _ bm _ ib))
  exact inverse_unbounded wf zs gr
    (bound Z zy g' gm (inverse_total dbl inj zs gr))

theorem fill_rank (wf : WellFounded m) (ext : Ext m) (dbl : Double m d)
    (tr : Transitive m M) (pairs : Paired m d M)
    (closed : Closed m M Γ) (small : Sub m b Γ) (ob : Ordinal m b)
    (h : Ranks m H b) (bm : m b M)
    (real : Relative m M (H b) Y) (bound : LevelBound m d M Y b) :
    Sub m (H b) M ∧ Y=H b ∧ Images m M (H b) := by
  have fill : Sub m (H b) M := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro xb
      have sub : Sub m x M :=
        fun y yx => ih _ yx (h.trans ob _ xb _ yx)
      obtain ⟨Z,zm,zs⟩ := carry_low (f:=id) wf dbl tr pairs closed small ob
        h.1 bm real bound xb sub sub
      have eq : Z=x := ext Z x (fun z => (zs z).trans
        ⟨fun ⟨_,h,rfl⟩ => h,fun q => ⟨z,q,rfl⟩⟩)
      exact eq ▸ zm
  exact ⟨fill,real.full ext fill,fun X xb _ into =>
    carry_low wf dbl tr pairs closed small ob h.1 bm real bound xb
      (tr _ (fill _ xb)) into⟩

theorem rehouse (dbl : Double m d) (tr : Transitive m M)
    (pairs : Paired m d M) (bm : m b M)
    (inside : Sub m X M) (all : Images m M X) (bound : LevelBound m d M X b) :
    LevelBound m d S X b := by
  intro A ax g _ t
  obtain ⟨f,into,gr⟩ := total_fn t
  obtain ⟨g',gm,im⟩ := all A ax (fun x => pair d x (f x))
    (fun x xa => pairs _ _ (tr _ (inside _ ax) _ xa) (tr _ bm _ (into _ xa)))
  have own := own_graph dbl im
  obtain ⟨c,cb,fit⟩ := bound A ax g' gm (fun x xa => ⟨f x,into _ xa,own x xa⟩)
  refine ⟨c,cb,?_⟩
  intro x xa
  obtain ⟨y,yc,uniq⟩ := fit x xa
  have eq := (uniq _).mp ((own x xa _).mpr rfl)
  exact ⟨f x,eq.symm ▸ yc,gr x xa⟩

#print axioms inverse_total
#print axioms inverse_unbounded
#print axioms carry_low
#print axioms fill_rank
#print axioms rehouse
#check fill_rank
#check rehouse

end LaverCopy.Traces.Cumulative
