import GradedClocks.Internal.ApertureRaw
/-! Weight calculation on the binding-independent shapes of normal unary F₃.
A mark denotes the one free variable being substituted. Bound occurrences
are unmarked, even inside a binder with the same printed name. In a unary
argument the mark instead denotes its own formal proper parameter. -/
namespace Aperture.Width

inductive Ty where
  | var (marked : Bool)
  | app (marked : Bool) (u : Ty)
  | arr (u v : Ty)
  | all (operator : Bool) (u : Ty)

def height : Ty → Nat
  | .var _ => 0
  | .app _ u | .all _ u => height u + 1
  | .arr u v => max (height u) (height v) + 1

-- Height of a proper graft. Substitution at proper kind never creates a redex.
def graft (x : Nat) : Ty → Nat
  | .var b => if b then x else 0
  | .app _ u | .all _ u => graft x u + 1
  | .arr u v => max (graft x u) (graft x v) + 1

theorem graftBound (x : Nat) (a : Ty) : graft x a ≤ height a + x := by
  induction a <;> simp [graft,height] <;> (try split) <;> omega

theorem relevance (a : Ty) :
    (∀ x, x ≤ graft x a) ∨ (∀ x, graft x a = height a) := by
  induction a with
  | var b => cases b <;> simp [graft,height]
  | arr u v hu hv =>
    rcases hu with h|h
    · left; intro x; simp [graft]; specialize h x; omega
    rcases hv with k|k
    · left; intro x; simp [graft]; specialize k x; omega
    · right; simp [graft,height,h,k]
  | app _ u h | all _ u h =>
    rcases h with h|h
    · left; intro x; simp [graft]; specialize h x; omega
    · right; simp [graft,height,h]

def specialize (a : Ty) : Ty → Nat
  | .var _ => 0
  | .app true u => graft (specialize a u) a
  | .app false u | .all _ u => specialize a u + 1
  | .arr u v => max (specialize a u) (specialize a v) + 1

inductive Part : Ty → Ty → Prop where
  | here (u) : Part u u
  | app {u v b} : Part u v → Part u (.app b v)
  | all {u v b} : Part u v → Part u (.all b v)
  | left {u v w} : Part u v → Part u (.arr v w)
  | right {u v w} : Part u w → Part u (.arr v w)

variable {u v a : Ty} {H : Nat}

theorem Part.small (p : Part u v) : height u ≤ height v := by
  induction p <;> simp [height] <;> omega

theorem survive (p : Part u v) (h : ∀ x, x ≤ graft x a) :
    specialize a u ≤ specialize a v := by
  induction p with
  | @app w b _ ih =>
    cases b
    · simp [specialize]; omega
    · exact Nat.le_trans ih (h (specialize a w))
  | _ => simp [specialize] <;> omega

theorem discard (h : ∀ x, graft x a = height a) (w : Ty) :
    specialize a w ≤ height w + height a := by
  induction w with
  | app b => cases b <;> simp [specialize,height,h] <;> omega
  | _ => simp [specialize,height] <;> omega

theorem subresult (p : Part u v) (hv : height v ≤ H) (ha : height a ≤ H)
    (hr : specialize a v ≤ H) : specialize a u ≤ 2*H := by
  rcases relevance a with h|h
  · have := survive p h; omega
  · have := discard h u; have := p.small; omega

-- Actual live shape. Positive heads are atomic. In the shield template the
-- two fresh proper occurrences are bound by the new universal.
inductive Live where
  | atom (operator marked : Bool)
  | arr (u v : Live)
  | all (u : Live)

def weight : Live → Nat
  | .atom _ _ => 0
  | .arr u v => max (weight u) (weight v) + 1
  | .all u => weight u + 1

def shield (D X R : Live) : Live := .all (.arr (.arr D X) (.arr (.arr X D) R))

def star : Ty → Live
  | .var b => .atom false b
  | .app b u => shield (star u) (.atom false false) (.atom true b)
  | .arr u v => .arr (star u) (star v)
  | .all _ u => .all (star u)

def replace (op : Bool) (A : Live) : Live → Live
  | .atom b m => if m && b == op then A else .atom b m
  | .arr u v => .arr (replace op A u) (replace op A v)
  | .all u => .all (replace op A u)

theorem starBound (w : Ty) : weight (star w) ≤ 4 * height w := by
  induction w <;> simp [star,shield,weight,height] <;> omega

theorem replaceBound (op : Bool) (A B : Live) :
    weight (replace op A B) ≤ weight B + weight A := by
  induction B with
  | atom => simp only [replace]; split <;> simp [weight]
  | _ => simp [replace,weight]; omega

def plug (x : Ty) : Ty → Ty
  | .var b => if b then x else .var false
  | .app b u => .app b (plug x u)
  | .arr u v => .arr (plug x u) (plug x v)
  | .all b u => .all b (plug x u)

def subst (a : Ty) : Ty → Ty
  | .var b => .var b
  | .app true u => plug (subst a u) a
  | .app false u => .app false (subst a u)
  | .arr u v => .arr (subst a u) (subst a v)
  | .all b u => .all b (subst a u)

theorem plugHeight (x w : Ty) : height (plug x w) = graft (height x) w := by
  induction w <;> simp_all [plug,graft,height]
  split <;> rfl

theorem substHeight (w : Ty) : height (subst a w) = specialize a w := by
  induction w with
  | app b => cases b <;> simp_all [subst,specialize,plugHeight,height]
  | _ => simp_all [subst,specialize,height]

-- Ignore the marks of a different binding when comparing a separately
-- authored result to the normalized type shape.
def unmark : Ty → Ty
  | .var _ => .var false
  | .app _ w => .app false (unmark w)
  | .arr x y => .arr (unmark x) (unmark y)
  | .all b w => .all b (unmark w)

theorem unmarkHeight (w : Ty) : height (unmark w) = height w := by
  induction w <;> simp_all [height,unmark]

structure Specialization where
  operator : Bool
  body : Ty
  arg : Ty
  result : Ty
  normalized : unmark result = unmark (if operator then subst arg body else plug arg body)

def Specialization.size (s : Specialization) :=
  max (height s.body) (max (height s.arg) (height s.result))

def Specialization.image (s : Specialization) (w : Ty) :=
  if s.operator then subst s.arg w else plug s.arg w

def scan : List Ty → Nat
  | [] => 0
  | w::ws => max (height w) (scan ws)

-- One record per authored judgment. The scan is independent of term syntax.
structure Row where
  context : List Ty
  conclusion : Ty
  spec : Option Specialization

def Row.size (r : Row) :=
  max (scan (r.conclusion::r.context)) (r.spec.map Specialization.size |>.getD 0)

def ceiling : List Row → Nat
  | [] => 5
  | r::rs => max r.size (ceiling rs)

def aperture (rs : List Row) := 32 * (ceiling rs + 1)

theorem scanMem {w : Ty} {ws : List Ty} (m : w ∈ ws) : height w ≤ scan ws := by
  induction ws with
  | nil => contradiction
  | cons v vs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem rowMem {r : Row} {rs : List Row} (m : r ∈ rs) : r.size ≤ ceiling rs := by
  induction rs with
  | nil => contradiction
  | cons v vs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem imageBound {s : Specialization} (hs : s.size ≤ H) (p : Part u s.body) :
    height (s.image u) ≤ 2*H := by
  have h := congrArg height s.normalized
  simp only [unmarkHeight] at h
  unfold Specialization.size at hs
  unfold Specialization.image
  split <;> rename_i e
  · rw [ite_eq_left e, substHeight] at h
    rw [substHeight]
    exact subresult p (by omega) (by omega) (by omega)
  · rw [plugHeight]
    have := graftBound (height s.arg) u
    have := p.small
    omega

inductive Endpoint (rs : List Row) : Live → Prop where
  | authored {r w} : r ∈ rs → w ∈ r.conclusion::r.context → Endpoint rs (star w)
  | argument {r s w} : r ∈ rs → r.spec = some s → Part w s.arg → Endpoint rs (star w)
  | declaration {r s w} : r ∈ rs → r.spec = some s → Part w s.body → Endpoint rs (star w)
  | result {r s} : r ∈ rs → r.spec = some s → Endpoint rs (star s.result)
  | renamed {r s w} : r ∈ rs → r.spec = some s → Part w s.arg →
      Endpoint rs (replace false (.atom false false) (star w))
  | input {r s u} : r ∈ rs → r.spec = some s → Part u s.body →
      Endpoint rs (replace s.operator (star s.arg) (star u))
  | output {r s u} : r ∈ rs → r.spec = some s → Part u s.body →
      Endpoint rs (star (s.image u))
  | hereditary {r s u w} : r ∈ rs → r.spec = some s → Part u s.body → Part w s.arg →
      Endpoint rs (replace false (star (s.image u)) (star w))
  | fresh (op m) : Endpoint rs (.atom op m)
  | componentL {x y} : Endpoint rs (.arr x y) → Endpoint rs x
  | componentR {x y} : Endpoint rs (.arr x y) → Endpoint rs y
  | body {x} : Endpoint rs (.all x) → Endpoint rs x

variable {rs : List Row} {x y : Live}

theorem specMem {s : Specialization} {r : Row} (m : r ∈ rs) (e : r.spec = some s) :
    s.size ≤ ceiling rs := by
  have := rowMem m
  simp only [Row.size,e,Option.map,Option.getD] at this
  omega

theorem endpointBound (h : Endpoint rs x) : weight x ≤ 12 * ceiling rs := by
  induction h with
  | @authored r w m hw =>
    have := scanMem hw
    have hr := rowMem m
    unfold Row.size at hr
    have := starBound w
    omega
  | @result r s m e =>
    have hs := specMem m e
    unfold Specialization.size at hs
    have := starBound s.result
    omega
  | @argument r s w m e p | @declaration r s w m e p =>
    have hs := specMem m e
    unfold Specialization.size at hs
    have := p.small
    have := starBound w
    omega
  | @renamed r s w m e p =>
    have hs := specMem m e
    unfold Specialization.size at hs
    have := p.small
    have := starBound w
    have h := replaceBound false (.atom false false) (star w)
    simp only [weight] at h
    omega
  | @input r s w m e p =>
    have hs := specMem m e
    unfold Specialization.size at hs
    have := p.small
    have := starBound s.arg
    have := starBound w
    have := replaceBound s.operator (star s.arg) (star w)
    omega
  | @output r s w m e p =>
    have := imageBound (specMem m e) p
    have := starBound (s.image w)
    omega
  | @hereditary r s u w m e p q =>
    have hs := specMem m e
    have := imageBound hs p
    unfold Specialization.size at hs
    have := q.small
    have := starBound (s.image u)
    have := starBound w
    have := replaceBound false (star (s.image u)) (star w)
    omega
  | _ => simp only [weight] at *; omega

-- A wrapper adds two component-map domains and a universal. Its
-- suffixes and individual component maps are included by decomposition.
inductive Wrapper (rs : List Row) : Live → Prop where
  | plain {x : Live} : Endpoint rs x → Wrapper rs x
  | neutral {x y z : Live} : Endpoint rs x → Endpoint rs y → Endpoint rs z →
      Wrapper rs (shield x y z)
  | left {x y : Live} : Wrapper rs (.arr x y) → Wrapper rs x
  | right {x y : Live} : Wrapper rs (.arr x y) → Wrapper rs y
  | body {x : Live} : Wrapper rs (.all x) → Wrapper rs x

theorem wrapperBound (h : Wrapper rs x) : weight x ≤ 12 * ceiling rs + 4 := by
  induction h with
  | plain e => have := endpointBound e; omega
  | neutral a b c =>
    have := endpointBound a
    have := endpointBound b
    have := endpointBound c
    simp only [shield,weight]
    omega
  | _ => simp only [weight] at *; omega

inductive Annotation (rs : List Row) : Live → Prop where
  | localType {x : Live} : Wrapper rs x → Annotation rs x
  | adapter {x y : Live} : Wrapper rs x → Wrapper rs y → Annotation rs (.arr x y)

theorem width (h : Annotation rs x) : weight x ≤ aperture rs := by
  unfold aperture
  cases h with
  | localType a => have := wrapperBound a; omega
  | adapter a b =>
    have := wrapperBound a
    have := wrapperBound b
    simp only [weight]
    omega

theorem minimum (rs : List Row) : 5 ≤ ceiling rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

-- The eraser must account for every seal, including seals in closures.
inductive Covered (rs : List Row) : Raw.Prog → Prop where
  | var (i) : Covered rs (.var i)
  | bind {p} : Covered rs p → Covered rs (.bind p)
  | feed {p q} : Covered rs p → Covered rs q → Covered rs (.feed p q)
  | seal {p} {w : Raw.Wire} {x : Live} : Covered rs p → Annotation rs x → w.height ≤ weight x →
      Covered rs (.seal p w)
  | replay {p} : Covered rs p → Covered rs (.replay p)

theorem fits {p : Raw.Prog} (h : Covered rs p) : p.width ≤ aperture rs := by
  induction h with
  | «seal» _ a _ _ => have := width a; simp only [Raw.Prog.width]; omega
  | _ => simp only [Raw.Prog.width]; omega

#print axioms subresult
#print axioms width
#print axioms fits
end Aperture.Width
