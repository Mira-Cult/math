import NativeLazyChartReceipt

/-! Exact enumeration and leaf-polynomial formula for finite safe-lift charts. -/

namespace NativeLazyReceipt.ChartCount
/-- A fixed marker is absent from every node of the old tree. -/
def MarkerFree (m : NTerm) : NTerm → Prop
  | .leaf => .leaf ≠ m
  | .pair a b => .pair a b ≠ m ∧ MarkerFree m a ∧ MarkerFree m b

theorem leavesPositive (t : NTerm) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | pair a b ha hb => simp [leaves]; omega

theorem freeOfSmall (m t : NTerm) (h : leaves t < leaves m) : MarkerFree m t := by
  induction t with
  | leaf => exact fun e => by rw [e] at h; omega
  | pair a b ha hb =>
    change leaves a + leaves b < leaves m at h
    exact ⟨fun e => by
      have eq := congrArg leaves e
      simp [leaves] at eq
      omega,ha (by omega),hb (by omega)⟩

theorem projectFree {m t : NTerm} (h : MarkerFree m t) : project m t = t := by
  induction t with
  | leaf =>
    rw [project.eq_def]
    split <;> rfl
  | pair a b ha hb =>
    rw [project.eq_def, ite_eq_right h.1]
    change NTerm.pair (project m a) (project m b) = NTerm.pair a b
    rw [ha h.2.1,hb h.2.2]

def replacements (m : NTerm) : NTerm → List NTerm
  | .leaf => [.leaf,m]
  | .pair a b => (replacements m a).flatMap fun x => (replacements m b).map (NTerm.pair x)

theorem projectReplacement {r t x : NTerm} (free : MarkerFree (.pair r .leaf) t)
    (h : x ∈ replacements (.pair r .leaf) t) :
    project (.pair r .leaf) x = t := by
  induction t generalizing x with
  | leaf =>
    simp [replacements] at h
    rcases h with rfl | rfl
    · rw [project.eq_def]; simp
    · rw [project.eq_def]; simp
  | pair a b ha hb =>
    simp only [replacements,List.mem_flatMap,List.mem_map] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    have ea := ha free.2.1 hu
    have eb := hb free.2.2 hv
    have ne : NTerm.pair u v ≠ .pair r .leaf := by
      intro eq
      obtain ⟨eu,ev⟩ := NTerm.pair.inj eq
      have er := projectFree (freeOfSmall (.pair r .leaf) r (by simp [leaves]))
      have el := projectFree (freeOfSmall (.pair r .leaf) .leaf (by
          simp [leaves]; have h := leavesPositive r; omega))
      rw [eu,er] at ea
      rw [ev,el] at eb
      exact free.1 (by rw [← ea,← eb])
    rw [project.eq_def,ite_eq_right ne]
    change NTerm.pair (project (.pair r .leaf) u) (project (.pair r .leaf) v) = NTerm.pair a b
    rw [ea,eb]

theorem allPreimages (r x : NTerm) :
    x ∈ replacements (.pair r .leaf) (project (.pair r .leaf) x) := by
  induction x with
  | leaf => rw [project.eq_def]; simp [replacements]
  | pair a b ha hb =>
    rw [project.eq_def]
    split
    · rename_i h; rw [h]; simp [replacements]
    · exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem preimageExact {r t x : NTerm} (h : MarkerFree (.pair r .leaf) t) :
    x ∈ replacements (.pair r .leaf) t ↔ project (.pair r .leaf) x = t :=
  ⟨projectReplacement h,fun e=>e ▸ allPreimages r x⟩

private theorem mappedPairNodup (x : NTerm) (xs : List NTerm) (h : xs.Nodup) :
    (xs.map (NTerm.pair x)).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro mem
    obtain ⟨b,hb,e⟩ := List.mem_map.mp mem
    cases e
    exact h.1 hb

private theorem productNodup (xs ys : List NTerm) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map (NTerm.pair x)).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨mappedPairNodup _ _ hy,ih hx.2,?_⟩
    intro x hmx y hmy eq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmx
    obtain ⟨c,hc,z,hz,rfl⟩ := by
      simpa only [List.mem_flatMap,List.mem_map] using hmy
    cases eq
    exact hx.1 hc

theorem replacementsNodup (m t : NTerm) (hm : m ≠ .leaf) :
    (replacements m t).Nodup := by
  induction t with
  | leaf => simp [replacements,Ne.symm hm]
  | pair a b ha hb => exact productNodup _ _ ha hb

private theorem productLength (xs ys : List NTerm) :
    (xs.flatMap fun x => ys.map (NTerm.pair x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem replacementsLength (m t : NTerm) :
    (replacements m t).length = 2 ^ leaves t := by
  induction t with
  | leaf => rfl
  | pair a b ha hb =>
    simp only [replacements,productLength,ha,hb,leaves,Nat.pow_add]

/-- Every marker-free tree has precisely 2^leaves distinct preimages
under the actual top-down safe-lift projection. -/
theorem exactPreimageCount (r t : NTerm) (h : MarkerFree (.pair r .leaf) t) :
    ∃ xs : List NTerm, xs.Nodup ∧ xs.length = 2^leaves t ∧
      ∀ x, x ∈ xs ↔ project (.pair r .leaf) x = t :=
  ⟨replacements (.pair r .leaf) t,
    replacementsNodup _ _ (by intro e;cases e),
    replacementsLength _ _, fun _ => preimageExact h⟩


/-- Downward closure plus absence of the marker excludes all its
occurrences, not only the outer root. -/
theorem markerFreeOfDown {M : NTerm → Prop} {m t : NTerm}
    (down : ∀ a b, M (.pair a b) → M a ∧ M b) (absent : ¬ M m) (ht : M t) :
    MarkerFree m t := by
  induction t with
  | leaf => exact fun e=>absent (e ▸ ht)
  | pair a b ha hb =>
    have d := down a b ht
    exact ⟨fun e=>absent (e ▸ ht),ha d.1,hb d.2⟩

/-- Evaluate the leaf-generating polynomial at a natural number. -/
def weight (z : Nat) (xs : List NTerm) : Nat :=
  (xs.map fun t=>z^leaves t).sum

private theorem weightAppend (z : Nat) (xs ys : List NTerm) :
    weight z (xs++ys) = weight z xs + weight z ys := by
  simp [weight,List.map_append,List.sum_append]

private theorem weightPair (z : Nat) (x : NTerm) (ys : List NTerm) :
    weight z (ys.map (NTerm.pair x)) = z^leaves x * weight z ys := by
  induction ys with
  | nil => simp [weight]
  | cons a as ih =>
    simp only [List.map_cons,weight,List.sum_cons,leaves,Nat.pow_add,Nat.mul_add]
    change z ^ leaves x * z ^ leaves a + weight z (List.map (NTerm.pair x) as) =
      z ^ leaves x * z ^ leaves a + z ^ leaves x * weight z as
    rw [ih]

private theorem weightProduct (z : Nat) (xs ys : List NTerm) :
    weight z (xs.flatMap fun x=>ys.map (NTerm.pair x)) = weight z xs * weight z ys := by
  induction xs with
  | nil => simp [weight]
  | cons a as ih =>
    rw [List.flatMap_cons,weightAppend,weightPair,ih]
    change z ^ leaves a * weight z ys + weight z as * weight z ys =
      (z ^ leaves a + weight z as) * weight z ys
    rw [Nat.add_mul]

theorem preimagesPolynomial (m t : NTerm) (z : Nat) :
    weight z (replacements m t) = (z+z^leaves m)^leaves t := by
  induction t with
  | leaf => simp [weight,replacements,leaves]
  | pair a b ha hb =>
    rw [replacements,weightProduct,ha,hb,leaves,Nat.pow_add]

def liftEnumeration (r : NTerm) (xs : List NTerm) : List NTerm :=
  xs.flatMap (replacements (.pair r .leaf))

theorem liftEnumerationNodup (r : NTerm) (xs : List NTerm) (hx : xs.Nodup)
    (free : ∀ t∈xs, MarkerFree (.pair r .leaf) t) :
    (liftEnumeration r xs).Nodup := by
  induction xs with
  | nil => simp [liftEnumeration]
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    have fa := free a (by simp)
    have fr : ∀ t∈as, MarkerFree (.pair r .leaf) t := fun t ht=>free t (by simp [ht])
    change (replacements (.pair r .leaf) a ++ liftEnumeration r as).Nodup
    rw [List.nodup_append]
    refine ⟨replacementsNodup _ _ (by intro e;cases e),ih hx.2 fr,?_⟩
    intro x hmx y hmy eq
    subst y
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hmy
    have pa := projectReplacement fa hmx
    have pb := projectReplacement (fr b hb) hm
    rw [pa] at pb
    exact hx.1 (pb.symm ▸ hb)

theorem liftEnumerationExact (r : NTerm) (xs : List NTerm)
    (free : ∀ t∈xs, MarkerFree (.pair r .leaf) t) (u : NTerm) :
    u ∈ liftEnumeration r xs ↔ project (.pair r .leaf) u ∈ xs := by
  constructor
  · intro h
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
    rw [projectReplacement (free _ ht) hm]
    exact ht
  · intro h
    exact List.mem_flatMap.mpr ⟨_,h,allPreimages r u⟩

theorem liftPolynomial (r : NTerm) (xs : List NTerm) (z : Nat) :
    weight z (liftEnumeration r xs) =
      weight (z+z^leaves (.pair r .leaf)) xs := by
  induction xs with
  | nil => simp [liftEnumeration,weight]
  | cons a as ih =>
    change weight z (replacements (.pair r .leaf) a ++ liftEnumeration r as) =
      (z+z^leaves (.pair r .leaf)) ^ leaves a + weight (z+z^leaves (.pair r .leaf)) as
    rw [weightAppend,preimagesPolynomial,ih]

private theorem weightOne (xs : List NTerm) : weight 1 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change 1 ^ leaves a + weight 1 as = as.length + 1
    rw [Nat.one_pow,ih,Nat.add_comm]

theorem liftCount (r : NTerm) (xs : List NTerm) :
    (liftEnumeration r xs).length = weight 2 xs := by
  rw [←weightOne,liftPolynomial]
  simp

/-- Exact finite safe-lift carrier, including the polynomial identity
and its size as the evaluation of the old polynomial at 2. -/
theorem finiteChartLift {M : NTerm → Prop} (r : NTerm) (xs : List NTerm)
    (hx : xs.Nodup) (mem : ∀ t, t ∈ xs ↔ M t)
    (down : ∀ a b, M (.pair a b) → M a ∧ M b) (absent : ¬ M (.pair r .leaf)) :
    ∃ ys : List NTerm, ys.Nodup ∧
      (∀ u, u∈ys ↔ M (project (.pair r .leaf) u)) ∧
      (∀ z, weight z ys = weight (z+z^leaves (.pair r .leaf)) xs) ∧
      ys.length = weight 2 xs := by
  have free : ∀ t ∈ xs, MarkerFree (.pair r .leaf) t :=
    fun t h=>markerFreeOfDown down absent ((mem t).1 h)
  exact ⟨liftEnumeration r xs,liftEnumerationNodup r xs hx free,
    fun u=>(liftEnumerationExact r xs free u).trans (mem _),liftPolynomial r xs,liftCount r xs⟩

#print axioms finiteChartLift
#print axioms exactPreimageCount
end NativeLazyReceipt.ChartCount


namespace NativeLazyReceipt.ChartExamples
def firstMarker : NTerm := .pair .leaf .leaf
def secondMarker : NTerm := .pair firstMarker .leaf
theorem project_leaf_iff (r t : NTerm) :
    project r t = .leaf ↔ t = .leaf ∨ t = r := by
  rw [project.eq_def]
  split
  · rename_i h
    simp [h]
  · rename_i h
    cases t <;> simp_all
theorem firstChart (t : NTerm) :
    project firstMarker t = .leaf ↔ t = .leaf ∨ t = firstMarker :=
  project_leaf_iff _ _
theorem secondChart (t : NTerm) :
    project firstMarker (project secondMarker t) = .leaf ↔
      t = .leaf ∨ t = secondMarker ∨ t = firstMarker ∨
      t = .pair secondMarker .leaf ∨ t = .pair .leaf secondMarker ∨
      t = .pair secondMarker secondMarker := by
  rw [project_leaf_iff,project_leaf_iff]
  suffices h : project secondMarker t = firstMarker ↔
      t = firstMarker ∨ t = .pair secondMarker .leaf ∨
      t = .pair .leaf secondMarker ∨ t = .pair secondMarker secondMarker by rw [h, or_assoc]
  cases t with
  | leaf => simp [firstMarker,secondMarker,project]
  | pair a b =>
    rw [project.eq_def]
    split
    · rename_i he
      simp [firstMarker,secondMarker] at he ⊢
      simp_all
    · rename_i he
      simp only [firstMarker, NTerm.pair.injEq]
      rw [project_leaf_iff,project_leaf_iff]
      constructor
      · rintro ⟨ha|ha,hb|hb⟩ <;> simp_all
      · rintro (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) <;> simp_all

theorem twoLiftLabels :
    NativeLazyReceipt.ChartCount.liftEnumeration firstMarker
      (NativeLazyReceipt.ChartCount.liftEnumeration .leaf [.leaf]) =
    [.leaf,secondMarker,firstMarker,.pair .leaf secondMarker,
       .pair secondMarker .leaf,.pair secondMarker secondMarker] := rfl
theorem twoLiftCardinality :
    (NativeLazyReceipt.ChartCount.liftEnumeration firstMarker
      (NativeLazyReceipt.ChartCount.liftEnumeration .leaf [.leaf])).length = 6 := rfl
#print axioms twoLiftLabels
#print axioms twoLiftCardinality
#print axioms firstChart
#print axioms secondChart
end NativeLazyReceipt.ChartExamples
