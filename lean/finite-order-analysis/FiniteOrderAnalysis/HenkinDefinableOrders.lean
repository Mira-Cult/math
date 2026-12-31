import FiniteOrderAnalysis.HenkinOrderProduct

/-! Well-foundedness of numerical relations interpreted inside one arbitrary
Henkin diagram. Sets and all quantifiers used in pruning are source-visible.
The relation is allowed to be a definable (not necessarily PR) family. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDefinableOrders
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

def Mem (B : Base) (A : Nat) (x : Q B) : Prop := Member B.table .nat (raw x) A

theorem memSeen {Y : Type} {a : Y → Assign.Map} {A : Y → Nat} {x : Y → Q B}
    (s : Atom a .real A) (t : Term a x) : Form B.table a (fun y => Mem B (A y) (x y)) := by
  let F (q : NumTm) (y : Y) := Member B.table .nat q (A y) ∧ lit B q = x y
  have h : Form B.table a (fun y => ∃ q, F q y) := by
    apply Form.some (s:=.nat) (F:=F) B.low
    exact Form.conj (Form.mem B.table B.enough (.fresh .nat _) s.old)
      (t.emit (Lift.next _ _) (.fresh .nat _))
  refine h.iffOf fun y => ⟨?_,?_⟩
  · rintro ⟨q,hq,e⟩
    exact Member.change B.enough (lit_eq.mp (e.trans (lit_raw _).symm)) hq
  · intro hq
    exact ⟨raw (x y),hq,lit_raw _⟩

theorem memVisible (A : Nat) : UnaryVisible B (Mem B A) :=
  fun h t => memSeen (h .real A) t

def Bad (B : Base) (lt : Q B → Q B → Prop) : Prop :=
  ∃ A : Nat, (∃ x, Mem B A x) ∧ ∀ x, Mem B A x → ∃ y, Mem B A y ∧ lt y x

def NoBad (B : Base) (lt : Q B → Q B → Prop) : Prop := ¬ Bad B lt

theorem minimal {lt : Q B → Q B → Prop} (wf : NoBad B lt)
    {P : Q B → Prop} (visible : UnaryVisible B P) (ne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → ¬ lt y x := by
  obtain ⟨A,hA⟩ := (unaryPredicate visible).comprehension B.enough
  have conv (x : Q B) : Mem B A x ↔ P x := by simpa only [Mem,lit_raw] using hA (raw x)
  apply Classical.byContradiction
  intro h
  apply wf
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,(conv x).mpr hx⟩
  · intro x hx
    have px := (conv x).mp hx
    apply Classical.byContradiction
    intro no
    apply h
    exact ⟨x,px,fun y py ly => no ⟨y,(conv y).mpr py,ly⟩⟩

theorem chainBad (p : PR 2) (h : ¬ Terminates B.table p) : Bad B (below p) := by
  obtain ⟨G,hG⟩ := chain.mp h
  let P (x : Q B) := ∃ i, VGraph B G i x
  have pv : UnaryVisible B P := by
    intro Y a x hr tx
    apply someQ
    exact graphSeen ((hr.next .nat) .real G) (Term.here B a) tx.old
  obtain ⟨A,hA⟩ := (unaryPredicate pv).comprehension B.enough
  have aconv (x : Q B) : Mem B A x ↔ P x := by simpa only [Mem,lit_raw] using hA (raw x)
  refine ⟨A,?_,?_⟩
  · obtain ⟨x,hx⟩ := ((singleV_iff (B:=B) G).mpr hG.1).1 0
    exact ⟨x,(aconv x).mpr ⟨0,hx⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (aconv x).mp hx
    obtain ⟨y,hy⟩ := ((singleV_iff (B:=B) G).mpr hG.1).1 (S i)
    refine ⟨y,(aconv y).mpr ⟨S i,hy⟩,?_⟩
    have e := hG.2 (raw i) (raw x) (raw y) ((graphRaw _ _ _).mp hi) ?_
    · have r := (relation_iff B p _ _).mp e
      simpa only [HenkinOrderProduct.below,lit_raw] using r
    · apply (graphLit G _ _).mp
      simpa only [lit_raw,lit_next] using hy

theorem noBadStock {k : Nat} (hk : 2 ≤ k) (p : PR 2)
    (h : ∀ M : Henkin k, NoBad ⟨k,hk,M⟩ (below p)) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[WO (formula p)]⟩ :=
  (iffStock _ hk).mpr fun M => Classical.byContradiction fun hM => h M (chainBad p hM)

def TernaryVisible (B : Base) (R : Q B → Q B → Q B → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {u v w : Y → Q B}, Rich a → Term a u → Term a v → Term a w →
    Form B.table a (fun y => R (u y) (v y) (w y))

theorem badVisible {R : Q B → Q B → Q B → Prop} (hR : TernaryVisible B R) :
    UnaryVisible B (fun c => Bad B (R c)) := by
  intro Y a c hr tc
  apply Form.some (s:=.real) (F:=fun A y => (∃ x, Mem B A x) ∧
    ∀ x, Mem B A x → ∃ z, Mem B A z ∧ R (c y) z x) B.enough
  have ha := Atom.fresh .real a
  apply Form.conj
  · apply someQ
    exact memSeen ha.old (Term.here B _)
  · apply allQ
    apply Form.arr (memSeen ha.old (Term.here B _))
    apply someQ
    apply Form.conj (memSeen ha.old.old (Term.here B _))
    exact hR (((hr.next .real).next .nat).next .nat) tc.old.old.old (Term.here B _)
      (Term.here B (ext .real a)).old


theorem NoBad.mono {r s : Q B → Q B → Prop} (h : NoBad B s)
    (sub : ∀ x y, r x y → s x y) : NoBad B r := by
  rintro ⟨A,ne,steps⟩
  exact h ⟨A,ne,fun x hx => let ⟨y,hy,hyx⟩ := steps x hx; ⟨y,hy,sub _ _ hyx⟩⟩

theorem natNoBad (B : Base) : NoBad B (fun x y => x < y) := by
  rintro ⟨A,ne,steps⟩
  obtain ⟨x,hx,hmin⟩ := leastQ (unaryPredicate (memVisible A)) ne
  obtain ⟨y,hy,hyx⟩ := steps x hx
  exact hmin _ hyx hy

/-- Projection of a source set through a numerical map, with a visible
fiber guard. This is comprehension in the same base, not image closure
of all external subsets of the quotient. -/
def image (B : Base) (A : Nat) (keep : Q B → Prop) (code : PR 1) (z : Q B) : Prop :=
  ∃ x, Mem B A x ∧ keep x ∧ one code x = z

theorem imageVisible (A : Nat) {keep : Q B → Prop} (hv : UnaryVisible B keep) (code : PR 1) :
    UnaryVisible B (image B A keep code) := by
  intro Y a z h tz
  apply someQ
  have h' := h.next .nat
  have x := Term.here B a
  exact Form.conj (memVisible A h' x) (Form.conj (hv h' x) (same (Term.one code x) tz.old))

def DepLex (u v : PR 1) (primary : Q B → Q B → Prop)
    (fiber : Q B → Q B → Q B → Prop) (y x : Q B) : Prop :=
  primary (one u y) (one u x) ∨ (one u y = one u x ∧ fiber (one u x) (one v y) (one v x))

/-- Internal well-foundedness of dependent ordered sums, allowing
arbitrary source-visible component relations. No global choice of
well-orders is used: just two minimal-element applications to
source-definable projected subsets. -/
theorem dependentLexNoBad (u v : PR 1) {primary : Q B → Q B → Prop}
    {fiber : Q B → Q B → Q B → Prop} (hp : NoBad B primary)
    (hf : ∀ a, NoBad B (fiber a)) : NoBad B (DepLex u v primary fiber) := by
  rintro ⟨A,⟨z,hz⟩,steps⟩
  let P := image B A (fun _ => True) u
  obtain ⟨a,⟨x,hx,_,exa⟩,hmin⟩ := minimal hp (imageVisible A (trueVisible B) u)
    (show ∃ a, P a from ⟨one u z,z,hz,trivial,rfl⟩)
  let C (x : Q B) := one u x = a
  have cv : UnaryVisible B C := fun h t => same (Term.one u t) (Term.fixed h a)
  let S' := image B A C v
  obtain ⟨b,⟨w,hw,ewa,ewb⟩,hmin'⟩ := minimal (hf a) (imageVisible A cv v)
    (show ∃ b, S' b from ⟨one v x,x,hx,exa,rfl⟩)
  obtain ⟨y,hy,hyw⟩ := steps w hw
  rcases hyw with h|⟨he,h⟩
  · apply hmin (one u y) ⟨y,hy,trivial,rfl⟩
    rwa [←ewa]
  · apply hmin' (one v y) ⟨y,hy,he.trans ewa,rfl⟩
    rwa [←ewa,←ewb]


/-- Numerically represented maps with a fixed finite formula for their
values in every extended assignment. In particular a PR map with
arbitrary fixed model parameters belongs to this class. -/
def VisibleMap (B : Base) (f : Q B → Q B) : Prop :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x : Y → Q B}, Rich a → Term a x → Term a (fun y => f (x y))

def mapImage (B : Base) (A : Nat) (keep : Q B → Prop) (f : Q B → Q B) (z : Q B) : Prop :=
  ∃ x, Mem B A x ∧ keep x ∧ f x = z

theorem mapImageVisible (A : Nat) {keep : Q B → Prop} (hv : UnaryVisible B keep)
    {f : Q B → Q B} (hf : VisibleMap B f) : UnaryVisible B (mapImage B A keep f) := by
  intro Y a z h tz
  apply someQ
  have h' := h.next .nat
  have x := Term.here B a
  exact Form.conj (memVisible A h' x) (Form.conj (hv h' x) (same (hf h' x) tz.old))

/-- A dependent-lexicographic comparison over arbitrary visible maps.
The proof remains valid for a subrelation, e.g. a formation guard. -/
theorem dependentLexMapNoBad {u v : Q B → Q B} (hu : VisibleMap B u) (hv : VisibleMap B v)
    {primary : Q B → Q B → Prop} {fiber : Q B → Q B → Q B → Prop} (hp : NoBad B primary)
    (hf : ∀ a, NoBad B (fiber a)) :
    NoBad B (fun y x => primary (u y) (u x) ∨ (u y = u x ∧ fiber (u x) (v y) (v x))) := by
  rintro ⟨A,⟨z,hz⟩,steps⟩
  let P := mapImage B A (fun _ => True) u
  obtain ⟨a,⟨x,hx,_,exa⟩,hmin⟩ := minimal hp (mapImageVisible A (trueVisible B) hu)
    (show ∃ a, P a from ⟨u z,z,hz,trivial,rfl⟩)
  let C (x : Q B) := u x = a
  have cv : UnaryVisible B C := fun h t => same (hu h t) (Term.fixed h a)
  let S' := mapImage B A C v
  obtain ⟨b,⟨w,hw,ewa,ewb⟩,hmin'⟩ := minimal (hf a) (mapImageVisible A cv hv)
    (show ∃ b, S' b from ⟨v x,x,hx,exa,rfl⟩)
  obtain ⟨y,hy,hyw⟩ := steps w hw
  rcases hyw with h|⟨he,h⟩
  · apply hmin (u y) ⟨y,hy,trivial,rfl⟩
    rwa [←ewa]
  · apply hmin' (v y) ⟨y,hy,he.trans ewa,rfl⟩
    rwa [←ewa,←ewb]

#print axioms dependentLexMapNoBad
#print axioms dependentLexNoBad
#print axioms natNoBad
#print axioms memSeen
#print axioms minimal
#print axioms chainBad
#print axioms noBadStock
#print axioms badVisible
end
end FiniteOrderAnalysis.HenkinDefinableOrders
