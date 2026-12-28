import Init

/-! Optional verified summary algebra. A high-level one-layer native-tree
view generates local fold equations and a single bottom-up evaluator. The
reference collects two lists; the fused evaluator never materializes those
global lists. The algebra and decreasing child proof are explicit. -/
namespace ArithmeticCoding.SummaryFusion

universe u v w z

structure Algebra (S : Type u) where
  zero : S
  merge : S → S → S
  zeroLeft : ∀ x, merge zero x = x
  zeroRight : ∀ x, merge x zero = x
  assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  comm : ∀ a b, merge a b = merge b a

namespace Algebra
variable {S : Type u}
def foldMap (a : Algebra S) {A : Type v} (f : A → S) : List A → S
  | [] => a.zero
  | x::xs => a.merge (f x) (a.foldMap f xs)

theorem append (a : Algebra S) {A : Type v} (f : A → S) (xs ys : List A) :
    a.foldMap f (xs++ys) = a.merge (a.foldMap f xs) (a.foldMap f ys) := by
  induction xs with
  | nil => rw [List.nil_append,foldMap,a.zeroLeft]
  | cons x xs ih => rw [List.cons_append,foldMap,foldMap,ih,a.assoc]

theorem flatMap (a : Algebra S) {A : Type v} {B : Type w} (f : B → S) (g : A → List B) (xs : List A) :
    a.foldMap f (xs.flatMap g) = a.foldMap (fun x => a.foldMap f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,a.append,foldMap,ih]

theorem interchange (a : Algebra S) (x y z w : S) :
    a.merge (a.merge x y) (a.merge z w) = a.merge (a.merge x z) (a.merge y w) := by
  rw [a.assoc,a.assoc,← a.assoc y z w,a.comm y z,a.assoc]

theorem paired (a : Algebra S) {A : Type v} (f g : A → S) (xs : List A) :
    a.foldMap (fun x => a.merge (f x) (g x)) xs = a.merge (a.foldMap f xs) (a.foldMap g xs) := by
  induction xs with
  | nil => rw [foldMap,foldMap,foldMap,a.zeroLeft]
  | cons x xs ih => rw [foldMap,foldMap,foldMap,ih,a.interchange]

/-- Fuse two separate folds into one product statistic. -/
def prod {T : Type v} (a : Algebra S) (b : Algebra T) : Algebra (S×T) where
  zero := (a.zero,b.zero)
  merge x y := (a.merge x.1 y.1,b.merge x.2 y.2)
  zeroLeft x := Prod.ext (a.zeroLeft x.1) (b.zeroLeft x.2)
  zeroRight x := Prod.ext (a.zeroRight x.1) (b.zeroRight x.2)
  assoc x y z := Prod.ext (a.assoc x.1 y.1 z.1) (b.assoc x.2 y.2 z.2)
  comm x y := Prod.ext (a.comm x.1 y.1) (b.comm x.2 y.2)

theorem productFold {T : Type v} {A : Type w} (a : Algebra S) (b : Algebra T)
    (f : A → S) (g : A → T) (xs : List A) :
    (a.prod b).foldMap (fun x => (f x,g x)) xs = (a.foldMap f xs,b.foldMap g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [foldMap,foldMap,foldMap,ih]; rfl

/-- The two common concrete exact summary algebras. -/
def maxNat : Algebra Nat := ⟨0, max, Nat.zero_max, Nat.max_zero, Nat.max_assoc, Nat.max_comm⟩
def addNat : Algebra Nat := ⟨0, Nat.add, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm⟩

end Algebra

/-- One native constructor layer: its own emitted payload and local numeric
fields, plus actual recursive children. Only these small per-node lists need
be built; the global reference lists are never built by `fused`. -/
structure Row (A : Type u) (B : Type v) (T : Type w) where
  payload : List A
  extra : List B
  children : List T

structure Plan (A : Type u) (B : Type v) (T : Type w) where
  row : T → Row A B T
  rank : T → Nat
  below : ∀ t u, u ∈ (row t).children → rank u < rank t

structure Descriptor (A : Type u) (B : Type v) (S : Type z) where
  alg : Algebra S
  payload : A → S
  extra : B → S

namespace Plan
variable {A : Type u} {B : Type v} {T : Type w} {S : Type z}

def payloads (p : Plan A B T) (t : T) : List A :=
  (p.row t).payload ++ (p.row t).children.attach.flatMap (fun u => p.payloads u.val)
termination_by p.rank t
decreasing_by exact p.below t u.val u.property

def extras (p : Plan A B T) (t : T) : List B :=
  (p.row t).extra ++ (p.row t).children.attach.flatMap (fun u => p.extras u.val)
termination_by p.rank t
decreasing_by exact p.below t u.val u.property

/-- Single traversal of the native source. This does not first construct a
separate expanded tree nor its global flattened payload/extra lists. -/
def fused (p : Plan A B T) (d : Descriptor A B S) (t : T) : S :=
  let r := p.row t
  d.alg.merge (d.alg.merge (d.alg.foldMap d.payload r.payload)
    (d.alg.foldMap d.extra r.extra))
    (d.alg.foldMap (fun u : {x // x ∈ r.children} => p.fused d u.val) r.children.attach)
termination_by p.rank t
decreasing_by exact p.below t u.val u.property

/-- Exact reference collection semantics, not merely a bound. -/
theorem exactFold (p : Plan A B T) (d : Descriptor A B S) (t : T) :
    p.fused d t = d.alg.merge (d.alg.foldMap d.payload (p.payloads t)) (d.alg.foldMap d.extra (p.extras t)) := by
  induction t using (measure p.rank).wf.induction with
  | h t ih =>
    rw [fused,payloads,extras,d.alg.append,d.alg.append,d.alg.flatMap,d.alg.flatMap]
    have h : (fun u : {x // x ∈ (p.row t).children} => p.fused d u.val) =
        (fun u => d.alg.merge (d.alg.foldMap d.payload (p.payloads u.val))
          (d.alg.foldMap d.extra (p.extras u.val))) :=
      funext fun u => ih u.val (p.below t u.val u.property)
    rw [h,d.alg.paired,d.alg.interchange]

/-- One generated local obligation for each native constructor clause.
A specialized fast evaluator or a legacy reference evaluator can discharge
these equations without re-proving the global induction. -/
def Equation (p : Plan A B T) (d : Descriptor A B S) (f : T → S) : Prop :=
  ∀ t, f t = d.alg.merge (d.alg.merge (d.alg.foldMap d.payload (p.row t).payload)
    (d.alg.foldMap d.extra (p.row t).extra)) (d.alg.foldMap f (p.row t).children)

theorem attachFold (a : Algebra S) (f : T → S) (xs : List T) :
    a.foldMap (fun u : {x // x ∈ xs} => f u.val) xs.attach = a.foldMap f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons,Algebra.foldMap,Algebra.foldMap]
    congr 1
    rw [← ih]
    clear ih
    induction xs.attach with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,Algebra.foldMap,ih]

/-- A direct structural compiler satisfying the generated local equations
agrees exactly with the generic fused traversal. -/
theorem directExact (p : Plan A B T) (d : Descriptor A B S) (f : T → S)
    (h : p.Equation d f) (t : T) : f t = p.fused d t := by
  induction t using (measure p.rank).wf.induction with
  | h t ih =>
    rw [h t,fused,← attachFold d.alg f]
    congr 1
    apply congrArg (fun f => d.alg.foldMap f (p.row t).children.attach)
    funext u
    exact ih u.val (p.below t u.val u.property)

/-- Generated local equality obligations suffice for legacy and optimized
source functions, without materializing the reference lists in the result. -/
theorem unique (p : Plan A B T) (d : Descriptor A B S) (f g : T → S)
    (hf : p.Equation d f) (hg : p.Equation d g) (t : T) : f t = g t :=
  (p.directExact d f hf t).trans (p.directExact d g hg t).symm

end Plan
end ArithmeticCoding.SummaryFusion
