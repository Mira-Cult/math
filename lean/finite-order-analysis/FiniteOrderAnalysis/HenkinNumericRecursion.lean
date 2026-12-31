import FiniteOrderAnalysis.HenkinOrderClosure
import FiniteOrderAnalysis.Internal.ApertureDiagramPredicate

set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinNumericRecursion
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section

variable {B : Base}

def VGraph (B : Base) (G : Nat) (i x : Q B) : Prop :=
  ∃ j y : NumTm, B.table.truth (record G j y) ∧ lit B j=i ∧ lit B y=x

theorem graphLit (G : Nat) (i x : NumTm) :
    VGraph B G (lit B i) (lit B x) ↔ B.table.truth (record G i x) := by
  constructor
  · rintro ⟨j,y,h,hi,hx⟩
    exact Member.change (s:=.nat) (x:=tag j y) (y:=tag i x) B.enough
      (Equal.tagged B.enough (lit_eq.mp hi) (lit_eq.mp hx)) h
  · intro h
    exact ⟨i,x,h,rfl,rfl⟩

theorem graphRaw (G : Nat) (i x : Q B) :
    VGraph B G i x ↔ B.table.truth (record G (raw i) (raw x)) := by
  simpa only [lit_raw] using graphLit (B:=B) G (raw i) (raw x)

theorem graphSeen {Y : Type} {a : Y→Assign.Map} {G : Y→Nat}
    {i x : Y→Q B} (g : Atom a .real G) (u : Term a i) (v : Term a x) :
    Form B.table a (fun y=>VGraph B (G y) (i y) (x y)) := by
  refine Form.some (s:=.nat) (F:=fun j y=>∃ k : NumTm,
    B.table.truth (record (G y) j k) ∧ lit B j=i y ∧ lit B k=x y) B.low ?_
  refine Form.some (a:=ext .nat a) (s:=.nat) (F:=fun k y=>
    B.table.truth (record (G y.2) y.1 k) ∧ lit B y.1=i y.2 ∧ lit B k=x y.2) B.low ?_
  exact Form.conj (Form.mem B.table (s:=.nat) B.enough
    (Atom.pair (.old (.fresh _ _)) (.fresh _ _)) g.old.old)
    (Form.conj (u.old.emit (Lift.next _ _) (.old (.fresh _ _))) (v.old.emit (Lift.next _ _) (.fresh _ _)))

def BinaryVisible (B : Base) (R : Q B→Q B→Prop) :=
  ∀ {Y : Type} {a : Y→Assign.Map} {i x : Y→Q B}, Rich a →
    Term a i → Term a x → Form B.table a (fun y=>R (i y) (x y))

theorem buildGraph {R : Q B→Q B→Prop} (h : BinaryVisible B R) :
    ∃ G, ∀ i x, VGraph B G i x ↔ R i x := by
  have u : Uniform B.table .nat (fun i x=>R (lit B i) (lit B x)) := by
    intro Y a i x h0 u v
    exact h h0 (Term.atom u) (Term.atom v)
  obtain ⟨G,hG,_⟩ := Uniform.graph (s:=.nat) (M:=B.table) (R:=fun i x=>R (lit B i) (lit B x)) u B.enough B.enough
  refine ⟨G,fun i x=>?_⟩
  have eq : R i x ↔ Fiber B.table .nat G (raw i) (raw x) := by
    simpa only [lit_raw] using (hG (raw i) (raw x)).symm
  rw [graphRaw,eq]
  constructor
  · intro h
    exact ⟨tag (raw i) (raw x),Equal.refl B.enough _,h⟩
  · rintro ⟨t,e,w⟩
    exact Member.change (s:=.nat) (x:=t) (y:=tag (raw i) (raw x)) B.enough e w

def SingleV (B : Base) (G : Nat) : Prop :=
  (∀ i, ∃ x, VGraph B G i x) ∧ (∀ i x y, VGraph B G i x → VGraph B G i y → x=y)

theorem singleV_iff (G : Nat) : SingleV B G ↔ Single B.table G := by
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨x,hx⟩ := h.1 (lit B i)
      exact ⟨raw x,(graphLit G i (raw x)).mp (by simpa using hx)⟩
    · rintro i x y ⟨hx,hy⟩
      exact lit_eq.mp (h.2 _ _ _ ((graphLit G i x).mpr hx) ((graphLit G i y).mpr hy))
  · intro h
    constructor
    · intro i
      obtain ⟨x,hx⟩ := h.1 (raw i)
      exact ⟨lit B x,by simpa only [lit_raw] using (graphLit G (raw i) x).mpr hx⟩
    · intro i x y hx hy
      have e := h.2 (raw i) (raw x) (raw y) ⟨(graphRaw G _ _).mp hx,(graphRaw G _ _).mp hy⟩
      simpa only [lit_raw] using lit_eq.mpr e

theorem singleSeen {Y : Type} {a : Y→Assign.Map} {G : Y→Nat}
    (g : Atom a .real G) : Form B.table a (fun y=>SingleV B (G y)) := by
  refine Form.conj ?_ ?_
  · apply allQ
    apply someQ
    exact graphSeen g.old.old (Term.here B a).old (Term.here B _)
  · apply allQ
    apply allQ
    apply allQ
    have i := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B a))
    have x := Term.old (s:=.nat) (Term.here B (ext .nat a))
    have y := Term.here B (ext .nat (ext .nat a))
    exact Form.arr (graphSeen g.old.old.old i x)
      (Form.arr (graphSeen g.old.old.old i y) (same x y))

/-- A finite (possibly nonstandard-length) trace in the same Henkin
diagram. Values after n need only form a total single graph. -/
def FiniteRun (B : Base) (R : Q B→Q B→Prop) (start : Q B) (G : Nat) (n : Q B) :=
  SingleV B G ∧ VGraph B G 0 start ∧
    ∀ i x y, i<n → VGraph B G i x → VGraph B G (S i) y → R x y

theorem pathSeen {R : Q B→Q B→Prop} (hR : BinaryVisible B R) (start : Q B)
    {Y : Type} {a : Y→Assign.Map} (h : Rich a)
    {G : Y→Nat} {n : Y→Q B} (g : Atom a .real G) (u : Term a n) :
    Form B.table a (fun y=>FiniteRun B R start (G y) (n y)) := by
  refine Form.conj (singleSeen g) (Form.conj
    (graphSeen g (Term.fixed h 0) (Term.fixed h start)) ?_)
  apply allQ
  apply allQ
  apply allQ
  have i := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B a))
  have x := Term.old (s:=.nat) (Term.here B (ext .nat a))
  have y := Term.here B (ext .nat (ext .nat a))
  exact Form.arr (seenLt i (Term.old (s:=.nat) (Term.old (s:=.nat) (Term.old (s:=.nat) u))))
    (Form.arr (graphSeen g.old.old.old i x)
      (Form.arr (graphSeen g.old.old.old (Term.next i) y)
        (hR (((h.next _).next _).next _) x y)))

theorem startPath (R : Q B→Q B→Prop) (start : Q B) :
    ∃ G, FiniteRun B R start G 0 := by
  have h : BinaryVisible B (fun _ x=>x=start) := fun h _ x=>same x (Term.fixed h start)
  obtain ⟨G,e⟩ := buildGraph (B:=B) (R:=fun _ x=>x=start) h
  refine ⟨G,⟨?_,?_⟩, (e _ _).mpr rfl,?_⟩
  · intro i
    exact ⟨start,(e _ _).mpr rfl⟩
  · intro i x y hx hy
    exact ((e _ _).mp hx).trans ((e _ _).mp hy).symm
  · intro i x y hi _ _
    exact (no_lt_zero i hi).elim

theorem extendPath {R : Q B→Q B→Prop} {start : Q B} {G : Nat} {n : Q B}
    (h : FiniteRun B R start G n) (total : ∀ x, ∃ y, R x y) :
    ∃ H, FiniteRun B R start H (S n) := by
  obtain ⟨x,hx⟩ := h.1.1 n
  obtain ⟨y,hy⟩ := total x
  let r (i v : Q B) := (i≤n ∧ VGraph B G i v) ∨ (¬i≤n ∧ v=y)
  have hr : BinaryVisible B r := by
    intro Y a i v rich it vt
    exact Form.disj
      (Form.conj (seenLe it (Term.fixed rich n)) (graphSeen (rich .real G) it vt))
      (Form.conj (seenLe it (Term.fixed rich n)).neg (same vt (Term.fixed rich y)))
  obtain ⟨H,e⟩ := buildGraph (B:=B) (R:=r) hr
  refine ⟨H,⟨?_,?_⟩,(e _ _).mpr (Or.inl ⟨zero_le _,h.2.1⟩),?_⟩
  · intro i
    by_cases l : i≤n
    · obtain ⟨v,hv⟩ := h.1.1 i
      exact ⟨v,(e _ _).mpr (Or.inl ⟨l,hv⟩)⟩
    · exact ⟨y,(e _ _).mpr (Or.inr ⟨l,rfl⟩)⟩
  · intro i v w hv hw
    rcases (e _ _).mp hv with ⟨l,vg⟩|⟨nl,eqv⟩ <;>
      rcases (e _ _).mp hw with ⟨l',wg⟩|⟨nl',eqw⟩
    · exact h.1.2 _ _ _ vg wg
    · exact (nl' l).elim
    · exact (nl l').elim
    · exact eqv.trans eqw.symm
  · intro i v w il hv hw
    have l : i≤n := le_of_lt_s il
    have vg : VGraph B G i v := by
      rcases (e _ _).mp hv with q|q
      · exact q.2
      · exact (q.1 l).elim
    rcases Numerics.trichotomy i n with lt|eq|gt
    · have wg : VGraph B G (S i) w := by
        rcases (e _ _).mp hw with q|q
        · exact q.2
        · exact (q.1 lt).elim
      exact h.2.2 _ _ _ lt vg wg
    · subst i
      have ex := h.1.2 _ _ _ vg hx
      have ew : w=y := by
        rcases (e _ _).mp hw with q|q
        · exact (Numerics.not_lt q.1 (show n<S n from Numerics.le_refl (S n))).elim
        · exact q.2
      exact ex ▸ ew ▸ hy
    · exact (Numerics.not_lt l gt).elim

theorem pathTotal {R : Q B→Q B→Prop} (hR : BinaryVisible B R)
    (start : Q B) (total : ∀ x, ∃ y, R x y) :
    ∀ n, ∃ G, FiniteRun B R start G n := by
  apply inductionQ
  · refine Form.some (s:=.real) (a:=ext .nat base)
      (F:=fun G y=>FiniteRun B R start G (lit B y.1)) B.enough ?_
    exact pathSeen hR start ((root.next _).next _) (.fresh _ _) (Term.here B base).old
  · exact startPath R start
  · rintro n ⟨G,h⟩
    exact extendPath h total

theorem pathUnique {R : Q B→Q B→Prop} (det : ∀ x y z, R x y → R x z → y=z)
    {start : Q B} {G H : Nat} {n m : Q B} (g : FiniteRun B R start G n)
    (h : FiniteRun B R start H m) :
    ∀ i, i≤n → i≤m → ∀ x y, VGraph B G i x → VGraph B H i y → x=y := by
  let P (i : Q B) := i≤n → i≤m → ∀ x y, VGraph B G i x → VGraph B H i y → x=y
  have visible : Predicate B P := by
    apply Form.arr (seenLe (Term.here B base) (Term.fixed (root.next _) n))
    apply Form.arr (seenLe (Term.here B base) (Term.fixed (root.next _) m))
    apply allQ
    apply allQ
    have i := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have x := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have y := Term.here B (ext .nat (ext .nat base))
    have rich := ((root.next .nat).next .nat).next .nat
    exact Form.arr (graphSeen (rich .real G) i x)
      (Form.arr (graphSeen (rich .real H) i y) (same x y))
  apply inductionQ visible
  · intro _ _ x y gx hy
    exact (g.1.2 _ _ _ gx g.2.1).trans (h.1.2 _ _ _ hy h.2.1).symm
  · intro i ih inn im x y gx hy
    obtain ⟨a,ga⟩ := g.1.1 i
    obtain ⟨b,hb⟩ := h.1.1 i
    have e := ih (lt_le inn) (lt_le im) a b ga hb
    subst b
    exact det a x y (g.2.2 _ _ _ inn ga gx) (h.2.2 _ _ _ im hb hy)

/-- Every total deterministic definable numerical update has its
actual model-indexed graph of iterates. This is not external
recursion on the potentially ill-founded nonstandard carrier. -/
theorem numericalRecursion {R : Q B→Q B→Prop} (hR : BinaryVisible B R)
    (start : Q B) (total : ∀ x, ∃ y, R x y)
    (det : ∀ x y z, R x y → R x z → y=z) :
    ∃ G, SingleV B G ∧ VGraph B G 0 start ∧
      ∀ i x y, VGraph B G i x → VGraph B G (S i) y → R x y := by
  let U (i x : Q B) := ∃ H, FiniteRun B R start H i ∧ VGraph B H i x
  have seen : BinaryVisible B U := by
    intro Y a i x rich it xt
    refine Form.some (s:=.real) (F:=fun G y=>FiniteRun B R start G (i y) ∧ VGraph B G (i y) (x y)) B.enough ?_
    exact Form.conj (pathSeen hR start (rich.next _) (.fresh _ _) (Term.old (s:=.real) it))
      (graphSeen (.fresh _ _) (Term.old (s:=.real) it) (Term.old (s:=.real) xt))
  obtain ⟨G,e⟩ := buildGraph (B:=B) (R:=U) seen
  refine ⟨G,⟨?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨H,h⟩ := pathTotal hR start total i
    obtain ⟨x,hx⟩ := h.1.1 i
    exact ⟨x,(e _ _).mpr ⟨H,h,hx⟩⟩
  · intro i x y hx hy
    obtain ⟨H,h,g⟩ := (e _ _).mp hx
    obtain ⟨K,k,l⟩ := (e _ _).mp hy
    exact pathUnique det h k i (le_refl _) (le_refl _) x y g l
  · obtain ⟨H,h⟩ := startPath R start
    exact (e _ _).mpr ⟨H,h,h.2.1⟩
  · intro i x y hx hy
    obtain ⟨H,h,g⟩ := (e _ _).mp hx
    obtain ⟨K,k,l⟩ := (e _ _).mp hy
    obtain ⟨z,hz⟩ := k.1.1 i
    have eq := pathUnique det h k i (le_refl _) (le_s _) x z g hz
    exact eq ▸ k.2.2 i z y (le_refl _) hz l

#print axioms numericalRecursion
#print axioms buildGraph
#print axioms singleV_iff
#print axioms singleSeen
end
end FiniteOrderAnalysis.HenkinNumericRecursion
