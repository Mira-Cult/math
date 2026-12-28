import GuardedSequent.Stock.StockDerive
namespace RichGentzen.Stock
open Z3Source Signed
variable {k : Nat} {c : Ctx} {p : Pf} {q : Seq} {s : S} {i : Nat} {a : Fm}

theorem free_fits (len : c.length = k) :
    Fits (plain k) c names (fun _ => fresh k) := by
  have e : names = namesOf (fresh k) := by
    funext s i
    exact (fresh_tag k s i).symm
  rw [e]
  exact baseFits _ len

def free_stable (hk : 1 < k) (len : c.length = k) (q : Seq) :
    Stable c (fresh k) (fresh k) (translate c q) := by
  intro s i a d
  apply Good.refl hk
  apply (((free_fits len s i a d).good hk (allowed len a)).ground).positive
  exact List.mem_append_left _ (List.mem_append_left _ (free_mem a d))

def readback (hk : 1 < k) (len : c.length = k) (w : q.wf c = true) (h : Valid k c q) :
    Raw k (translate c q) := by
  simp only [Seq.wf,Bool.and_eq_true,List.all_eq_true] at w
  apply h _ _ (free_stable hk len q)
  · intro a u
    apply (((free_fits len).form hk len (w.1 a u)).ground).positive
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,u,rfl⟩))
  · intro a u
    apply (((free_fits len).form hk len (w.2 a u)).ground).negative
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a,u,rfl⟩)

/-- A syntax-directed, executable compiler that emits an intermediate
rich proof, including typed cuts. The output judgement is exactly the
original guarded translation. -/
def compile (hk : 1 < c.length) (e : infer c p = some q) : Internal.CutTree :=
  (readback hk rfl (OpenWf.checked e) (derive hk rfl e)).tree

theorem checked (hk : 1 < c.length) (e : infer c p = some q) :
    (compile hk e).audit c.length (translate c q) = true := by
  have t := typed_translate hk rfl (OpenWf.checked e)
  simp only [Internal.CutTree.audit,Bool.and_eq_true]
  exact ⟨well_iff.mpr t,(readback hk rfl (OpenWf.checked e) (derive hk rfl e)).check⟩

/-- Actual guarded cut-free output, not an existential and not a
search procedure. -/
def normalize (hk : 1 < c.length) (e : infer c p = some q) : Tree :=
  Direct.normalize (checked hk e)

theorem accepted (hk : 1 < c.length) (e : infer c p = some q) :
    (normalize hk e).audit c.length (translate c q) = true :=
  Direct.accepted (checked hk e)

def run (c : Ctx) (p : Pf) : Option Tree :=
  if hk : 1 < c.length then
    match h : infer c p with
    | none => none
    | some _ => some (normalize hk h)
  else none

theorem succeeds : (run c p).isSome = (decide (1 < c.length) && (infer c p).isSome) := by
  unfold run
  split
  · rename_i hk; split <;> simp_all
  · rename_i hk; simp [hk]

theorem correct {t : Tree} (h : run c p = some t) :
    1 < c.length ∧ pairCheck c p t = true := by
  unfold run at h
  split at h
  · rename_i hk
    split at h
    · contradiction
    · rename_i q e
      injection h with u
      subst t
      exact ⟨hk,by simp [pairCheck,e,accepted hk e]⟩
  · contradiction

#print axioms checked
#print axioms accepted
#print axioms succeeds
#print axioms correct
end RichGentzen.Stock
