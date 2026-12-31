import OrdinalAnalysis.ExactCover
import OrdinalAnalysisExamples.Readers

/-! Constructive content of exact residual labels. A bounded stage evaluator
implements least-child search; its proof of eventual success is separate
from primitive-recursive boundedness of the successful stage. The resulting
comparison is recursive on finite histories relative to the supplied
total-on-admitted-input selection map. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.CoverSearch

def seek (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n+1 => match seek test n with
    | some a => some a
    | none => if test (n+1) then some (n+1) else none

theorem seekSound {f : Nat → Bool} {n a : Nat} (h : seek f n = some a) :
    f a = true := by
  induction n with
  | zero =>
    simp [seek] at h
    exact h.2 ▸ h.1
  | succ n ih =>
    simp only [seek] at h
    split at h
    · rename_i b hb
      have eq : b = a := Option.some.inj h
      subst b
      exact ih hb
    · split at h <;> simp_all

theorem seekComplete {f : Nat → Bool} {n a : Nat} (ha : a ≤ n)
    (yes : f a = true) : ∃ b, seek f n = some b := by
  induction n with
  | zero =>
    have eq : a = 0 := by omega
    subst a
    exact ⟨0,by simp [seek,yes]⟩
  | succ n ih =>
    by_cases h : a ≤ n
    · obtain ⟨b,hb⟩ := ih h
      exact ⟨b,by simp [seek,hb]⟩
    · have eq : a = n+1 := by omega
      subst a
      cases h : seek f n with
      | none => exact ⟨n+1,by simp [seek,h,yes]⟩
      | some b => exact ⟨b,by simp [seek,h]⟩

abbrev History := Reader.History
abbrev Tree := Reader.Tree

def Edge (T : Tree) (x y : {p : History // T.legal p}) : Prop :=
  ∃ n, x.val = n::y.val

structure Label (T : Tree) (D : Nat → Nat → Bool) where
  value : History → Nat
  drops : ∀ {n p}, T.legal (n::p) → D (value (n::p)) (value p) = true

variable {T S : Tree} {D : Nat → Nat → Bool}

def val (v : Label T D) (p : {p : History // T.legal p}) := v.value p.val

def test (check : History → Bool) (v : Label T D) (p : History) (d n : Nat) :=
  check (n::p) && ((d == v.value (n::p)) || D d (v.value (n::p)))

structure ChoiceMap (T : Tree) (v : Label T D) where
  choose : History → Nat → Nat
  sound : ∀ p d, T.legal p → D d (v.value p) = true →
    let n := choose p d
    T.legal (n::p) ∧ (d = v.value (n::p) ∨ D d (v.value (n::p)) = true)

/-- The search evaluator is guaranteed to halt (some finite stage succeeds)
at every request justified by local coverage. This is stronger than a mere
existence of some unrelated witness, but does not assert a PR bound. -/
theorem localSearch (check : History → Bool)
    (exactCheck : ∀ p, check p = true ↔ T.legal p) (v : Label T D)
    (cover : Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T))
    (p : History) (hp : T.legal p) (d : Nat) (small : D d (v.value p) = true) :
    ∃ fuel n, seek (test check v p d) fuel = some n ∧
      T.legal (n::p) ∧ (d = v.value (n::p) ∨ D d (v.value (n::p)) = true) := by
  obtain ⟨q, ⟨a,eq⟩, cofinal⟩ := cover ⟨p,hp⟩ d small
  have ok : T.legal (a::p) := eq ▸ q.property
  have eqV : val v q = v.value (a::p) := congrArg v.value eq
  change d = val v q ∨ D d (val v q) = true at cofinal
  rw [eqV] at cofinal
  have hit : test check v p d a = true := by
    simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    exact ⟨(exactCheck _).mpr ok,cofinal⟩
  obtain ⟨n,found⟩ := seekComplete (Nat.le_refl _) hit
  have good := seekSound found
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at good
  exact ⟨a,n,found,(exactCheck _).mp good.1,good.2⟩

/-- Actual map, with no rank calculation or proof search in its recursion.
The selection function may itself use the terminating numerical search
above, or a stronger direct algorithm. -/
def translate (v : Label T D) (b : Label S D)
    (choice : ChoiceMap T v) (root : History) : History → History
  | [] => root
  | a::p =>
    let q := translate v b choice root p
    choice.choose q (b.value (a::p)) :: q

theorem translateSound (v : Label T D) (b : Label S D) (choice : ChoiceMap T v)
    (chain : ∀ {x y z}, D x y = true → D y z = true → D x z = true)
    (root : History) (rootOk : T.legal root)
    (rootBound : b.value [] = v.value root ∨ D (b.value []) (v.value root) = true) :
    ∀ p, S.legal p →
      let q := translate v b choice root p
      T.legal q ∧ (b.value p = v.value q ∨ D (b.value p) (v.value q) = true) := by
  intro p
  induction p with
  | nil => intro _; exact ⟨rootOk,rootBound⟩
  | cons a p ih =>
    intro ok
    obtain ⟨legal,bound⟩ := ih (S.parent ok)
    have drop := b.drops ok
    have small : D (b.value (a::p)) (v.value (translate v b choice root p)) = true := by
      rcases bound with eq | lt
      · exact eq ▸ drop
      · exact chain drop lt
    exact choice.sound _ _ legal small

theorem translateStep (v : Label T D) (b : Label S D) (choice : ChoiceMap T v)
    (root : History) (a : Nat) (p : History) :
    ∃ n, translate v b choice root (a::p) = n :: translate v b choice root p :=
  ⟨_,rfl⟩


/-- The actual canonical descent tree of a numerical order below the
starting point. A history may contain any successive strictly smaller
codes. At a leaf there are no artificial children. -/
def endpoint (a : Nat) : History → Nat
  | [] => a
  | n::_ => n

def descentLegal (D : Nat → Nat → Bool) (a : Nat) : History → Prop
  | [] => True
  | n::p => descentLegal D a p ∧ D n (endpoint a p) = true

def descentTree (D : Nat → Nat → Bool) (a : Nat) : Tree :=
  ⟨descentLegal D a,trivial,fun h => h.1⟩

def descentLabel (D : Nat → Nat → Bool) (a : Nat) :
    Label (descentTree D a) D :=
  ⟨endpoint a,fun h => h.2⟩

theorem edgeDrops (v : Label T D) {x y : {p : History // T.legal p}}
    (e : Edge T x y) : D (val v x) (val v y) = true := by
  obtain ⟨n,eq⟩ := e
  have h : T.legal (n::y.val) := eq ▸ x.property
  unfold val
  rw [eq]
  exact v.drops h

theorem treeWF (v : Label T D) (wf : WellFounded (fun x y => D x y = true)) :
    WellFounded (Edge T) := by
  have aux (a : Nat) : ∀ x : {p : History // T.legal p}, val v x = a → Acc (Edge T) x := by
    induction a using wf.induction with
    | h a ih =>
      intro x eq
      constructor
      intro y e
      apply ih (val v y) ?_ y rfl
      exact eq ▸ edgeDrops v e
  exact ⟨fun x => aux _ x rfl⟩

theorem descentCover (D : Nat → Nat → Bool) (a : Nat) :
    Cover.Local (fun x y => D x y = true) (val (descentLabel D a))
      (r:=Edge (descentTree D a)) := by
  intro p b smaller
  refine ⟨⟨b::p.val,⟨p.property,smaller⟩⟩,⟨b,rfl⟩,Or.inl rfl⟩

/-- The canonical tree has exactly the rank of its starting position,
in the relational rank convention of ExactCover. -/
theorem descentExact (wf : WellFounded (fun x y => D x y = true))
    (chain : ∀ {x y z}, D x y = true → D y z = true → D x z = true)
    (a : Nat) :
    Cover.Exact (fun x y => D x y = true) wf (val (descentLabel D a))
      (wr:=treeWF (descentLabel D a) wf) :=
  Cover.localToExact _ wf chain _ (edgeDrops _) (descentCover D a)

structure ComparisonMap (S T : Tree)
    (root : {p : History // T.legal p}) where
  map : {p : History // S.legal p} → {p : History // T.legal p}
  starts : map ⟨[],S.start⟩ = root
  step : ∀ {x y}, Edge S x y → Edge T (map x) (map y)

/-- An ordinary (even noncomputable) comparison from the canonical
descent tree at each labelled point gives the reverse rank bound,
hence exactness by the already checked decreasing upper labels. -/
theorem comparisonsGiveExact (v : Label T D)
    (wf : WellFounded (fun x y => D x y = true))
    (chain : ∀ {x y z}, D x y = true → D y z = true → D x z = true)
    (comparisons : ∀ p : {p : History // T.legal p},
      Nonempty (ComparisonMap (descentTree D (val v p)) T p)) :
    Cover.Exact (fun x y => D x y = true) wf (val v)
      (wr:=treeWF v wf) := by
  intro p
  refine ⟨Cover.labelUpper (val v) (edgeDrops v) p,?_⟩
  obtain ⟨map⟩ := comparisons p
  let source := descentTree D (val v p)
  let root : {x : History // source.legal x} := ⟨[],source.start⟩
  have h := (descentExact wf chain (val v p) root).2
  have low := Cover.labelUpper (wr:=treeWF (descentLabel D (val v p)) wf)
    map.map map.step root
  have both := Cover.rankTrans h low
  rw [map.starts] at both
  exact both


def choiceComparison (v : Label T D) (choice : ChoiceMap T v)
    (chain : ∀ {x y z}, D x y = true → D y z = true → D x z = true)
    (root : {p : History // T.legal p}) :
    ComparisonMap (descentTree D (val v root)) T root where
  map p := ⟨translate v (descentLabel D (val v root)) choice root.val p.val,
    (translateSound v _ choice chain root.val root.property (Or.inl rfl) p.val p.property).1⟩
  starts := Subtype.ext rfl
  step := by
    intro x y e
    obtain ⟨a,eq⟩ := e
    obtain ⟨n,hn⟩ := translateStep v (descentLabel D (val v root)) choice root.val a y.val
    refine ⟨n,?_⟩
    change translate v (descentLabel D (val v root)) choice root.val x.val =
      n :: translate v (descentLabel D (val v root)) choice root.val y.val
    rw [eq]
    exact hn

noncomputable def ofLocal (v : Label T D)
    (cover : Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T)) :
    ChoiceMap T v := by
  classical
  have witness (p : History) (d : Nat) (h : T.legal p ∧ D d (v.value p) = true) :
      ∃ n, T.legal (n::p) ∧ (d = v.value (n::p) ∨ D d (v.value (n::p)) = true) := by
    obtain ⟨child,⟨n,e⟩,hval⟩ := cover ⟨p,h.1⟩ d h.2
    refine ⟨n,e ▸ child.property,?_⟩
    change d = v.value child.val ∨ D d (v.value child.val) = true at hval
    rw [e] at hval
    exact hval
  let choose (p : History) (d : Nat) : Nat :=
    if h : T.legal p ∧ D d (v.value p) = true then Classical.choose (witness p d h)
    else 0
  refine ⟨choose,?_⟩
  intro p d hp hd
  dsimp [choose]
  split
  · rename_i h
    exact Classical.choose_spec (witness p d h)
  · rename_i no
    exact False.elim (no ⟨hp,hd⟩)

/-- All three mathematical clauses. The computational implementation of
the local selection is localSearch, and choiceComparison/translate then
use this selection along the finite input history. -/
theorem exactLocalComparison (v : Label T D)
    (wf : WellFounded (fun x y => D x y = true))
    (chain : ∀ {x y z}, D x y = true → D y z = true → D x z = true)
    (total : ∀ a b, a = b ∨ D a b = true ∨ D b a = true) :
    (Cover.Exact (fun x y => D x y = true) wf (val v) (wr:=treeWF v wf) ↔
      Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T)) ∧
    (Cover.Local (fun x y => D x y = true) (val v) (r:=Edge T) ↔
      ∀ p : {p : History // T.legal p},
        Nonempty (ComparisonMap (descentTree D (val v p)) T p)) := by
  have eq := Cover.exactIffLocal _ wf chain total (val v) (edgeDrops v) (wr:=treeWF v wf)
  exact ⟨eq,
    ⟨fun c p => ⟨choiceComparison v (ofLocal v c) chain p⟩,
      fun cm => eq.mp (comparisonsGiveExact v wf chain cm)⟩⟩

#print axioms exactLocalComparison
#print axioms descentExact
#print axioms comparisonsGiveExact
#print axioms seekComplete
#print axioms localSearch
#print axioms translateSound
#print axioms translateStep
end OrdinalProperties.CoverSearch
