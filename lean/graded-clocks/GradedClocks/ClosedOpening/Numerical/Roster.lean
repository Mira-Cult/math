import GradedClocks.ClosedOpening.Numerical.Interface

/-!
# Finite enumeration of the decorated plans at a fixed board

Search terms · valid plan roster | bounded slot alphabet | pool length |
closed binder | finite Build table

At a binder the body uses exactly one available slot. Enumeration tracks
this local arity through the height recursion. The pool contains an
ordered list of entries, including dead entries and repetitions.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical

private def leaves (z : Nat) : List Form :=
  .out :: (List.range z).map Form.slot

def forms : Nat → Nat → List Form
  | z, 0 => leaves z
  | z, h+1 =>
    let fs := forms z h
    let bs := forms 1 h
    leaves z ++ (fs.flatMap fun a => fs.map (Form.arr a)) ++
      bs.map Form.closed ++ bs.map Form.fold

theorem mem_forms {z h : Nat} {a : Form} (e : a.fits z = true)
    (b : a.heightCode ≤ h) : a ∈ forms z h := by
  induction h generalizing z a with
  | zero =>
    cases a <;> simp [Form.heightCode, Form.fits] at b e <;>
      simp_all [forms, leaves]
  | succ h ih =>
    cases a with
    | out => simp [forms, leaves]
    | slot i => simp [Form.fits] at e; simp [forms, leaves, e]
    | arr u v =>
      simp only [Form.fits, Bool.and_eq_true] at e
      simp only [Form.heightCode, Nat.succ_le_succ_iff, Nat.max_le] at b
      simp only [forms, List.mem_append]
      exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨u, ih e.1 b.1,
        List.mem_map.mpr ⟨v, ih e.2 b.2, rfl⟩⟩)))
    | closed u =>
      simp only [forms, List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨u, ih (z := 1) e (Nat.le_of_succ_le_succ b), rfl⟩))
    | fold u =>
      simp only [Form.fits, Bool.and_eq_true] at e
      simp only [forms, List.mem_append]
      exact .inr (List.mem_map.mpr ⟨u, ih e.1 (Nat.le_of_succ_le_succ b), rfl⟩)

private def entries (n d z : Nat) (base : Bool) : List Entry :=
  (.dead :: .port :: (forms z d).map Entry.val).filter (Entry.check n d z base)

private theorem mem_entries {n d z : Nat} {base : Bool} {e : Entry}
    (ok : e.check n d z base = true) : e ∈ entries n d z base := by
  refine List.mem_filter.mpr ⟨?_, ok⟩
  cases e with
  | dead | port => simp
  | val a =>
    simp only [Entry.check, Bool.and_eq_true] at ok
    obtain ⟨f, _, h⟩ := Form.checked.mp ok.1
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨a, mem_forms f h, rfl⟩))))

private def pools (xs : List Entry) : Nat → List (List Entry)
  | 0 => [[]]
  | l+1 => [] :: xs.flatMap fun e => (pools xs l).map (e :: ·)

private theorem mem_pools {xs es : List Entry} {l : Nat} (b : es.length ≤ l)
    (ok : ∀ e ∈ es, e ∈ xs) : es ∈ pools xs l := by
  induction l generalizing es with
  | zero => cases es <;> simp_all [pools]
  | succ l ih =>
    cases es with
    | nil => simp [pools]
    | cons e es =>
      have h := ih (es := es) (Nat.le_of_succ_le_succ b)
        (fun a ha => ok a (List.mem_cons_of_mem _ ha))
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨e, ok e (by simp), List.mem_map.mpr ⟨es, h, rfl⟩⟩))

/-- Complete domain of valid plans. An arbitrary launch can also create an
initial plan with fuel above d. Such a plan fails the validity test. -/
def roster (n d : Nat) : List Plan :=
  let indices := List.range (d+1)
  let plans := indices.flatMap fun z =>
    [false, true].flatMap fun base =>
    ((forms z d).filter (Form.check n d z)).flatMap fun a =>
    (pools (entries n d z base) (d+1)).flatMap fun es =>
    indices.map fun p => (⟨p, z, a, es, base⟩ : Plan)
  plans.filter (fun q => q.valid n d)

theorem mem_roster {n d : Nat} (q : Plan) : q ∈ roster n d ↔ q.valid n d = true := by
  refine ⟨fun h => (List.mem_filter.mp h).2, fun ok => List.mem_filter.mpr ⟨?_, ok⟩⟩
  simp only [Plan.valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.all_eq_true] at ok
  obtain ⟨p, z, l, a, _, es⟩ := ok
  obtain ⟨f, _, h⟩ := Form.checked.mp a
  refine List.mem_flatMap.mpr ⟨q.depth, List.mem_range.mpr (Nat.lt_succ_of_le z), ?_⟩
  refine List.mem_flatMap.mpr ⟨q.base, by cases q.base <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨q.goal, List.mem_filter.mpr ⟨mem_forms f h, a⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨q.pool, mem_pools l (fun e he => mem_entries (es e he)), ?_⟩
  exact List.mem_map.mpr ⟨q.fuel, List.mem_range.mpr (Nat.lt_succ_of_le p), rfl⟩

/-- Even at width zero, the roster contains the zero-fuel launch.
Membership stops exactly at the declared width. -/
theorem initial_mem_roster (n d a : Nat) : Plan.initial a ∈ roster n d ↔ a ≤ d := by
  rw [mem_roster]
  simp [Plan.initial, Plan.valid, Form.check, Form.fits, Form.level, Form.heightCode, Entry.check]
  exact decide_eq_true_iff

end Aperture.Graded.Port.Numerical
