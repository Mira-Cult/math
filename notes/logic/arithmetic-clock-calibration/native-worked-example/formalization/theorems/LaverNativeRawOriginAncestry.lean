import LaverNativeRawOriginSeparation
namespace LaverNestedTheoryKernel
open Z3Source RichGentzen RichGentzen.Internal RichGentzen.Signed
open LaverNativeFixedInduction
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def eigenDepth (p : Pf) : Nat := match p with
  | .allR _ _ _ _=>1
  | .exL _ _ _ _=>2
  | _=>0

/-- Source ancestry maps to target ancestry. Structural source steps may
   coalesce at one target address, but an actual eigenvariable constructor
   contributes the complete protected target wrapper: one for allR, two
   for exL. Thus a proper source descendant cannot overwrite that wrapper. -/
def AncestryOrigins (z : RawBuilt) : Prop := ∀ a∈z.origins, ∀ b∈z.origins,
  ∀ tail : List Nat, b.sourcePath=a.sourcePath++tail →
    ∃ delta : List Nat, b.targetPath=a.targetPath++delta ∧ (tail≠[] → eigenDepth a.source≤delta.length)

def AllHead (z : RawBuilt) (i : Nat) : Prop := ∀ o∈z.origins, ∃ tail, o.sourcePath=i::tail

def AllDepth (z : RawBuilt) (n : Nat) : Prop := ∀ o∈z.origins, n≤o.targetPath.length

@[simp] theorem allHead_sourceChild (z : RawBuilt) (i : Nat) : AllHead (z.sourceChild i) i := by
  simp [AllHead,RawBuilt.sourceChild]
@[simp] theorem allHead_wrap1 (f : CutTree→CutTree) (z : RawBuilt) (i : Nat) : AllHead (wrap1 f z) i ↔ AllHead z i := by
  simp [AllHead,wrap1,RawBuilt.targetChild]
@[simp] theorem allHead_leaf (t : CutTree) (i : Nat) : AllHead (RawBuilt.leaf t) i := by simp [AllHead,RawBuilt.leaf]
@[simp] theorem allDepth_zero (z : RawBuilt) : AllDepth z 0 := by simp [AllDepth]
@[simp] theorem allDepth_wrap1 (f : CutTree→CutTree) (z : RawBuilt) (n : Nat) : AllDepth (wrap1 f z) (n+1) ↔ AllDepth z n := by
  simp [AllDepth,wrap1,RawBuilt.targetChild]
@[simp] theorem allDepth_child (z : RawBuilt) (i n : Nat) : AllDepth (z.sourceChild i) n ↔ AllDepth z n := by
  simp [AllDepth,RawBuilt.sourceChild]

@[simp] theorem ancestry_child (z : RawBuilt) (i : Nat) : AncestryOrigins (z.sourceChild i) ↔ AncestryOrigins z := by
  simp [AncestryOrigins,RawBuilt.sourceChild]
@[simp] theorem ancestry_wrap1 (f : CutTree→CutTree) (z : RawBuilt) : AncestryOrigins (wrap1 f z) ↔ AncestryOrigins z := by
  simp [AncestryOrigins,wrap1,RawBuilt.targetChild]
@[simp] theorem ancestry_leaf (t : CutTree) : AncestryOrigins (RawBuilt.leaf t) := by simp [AncestryOrigins,RawBuilt.leaf]

theorem ancestry_wrap2 (f : CutTree→CutTree→CutTree) (z w : RawBuilt)
    {i j : Nat} (hn : i≠j) (hz : AllHead z i) (hw : AllHead w j) :
    AncestryOrigins (wrap2 f z w) ↔ AncestryOrigins z ∧ AncestryOrigins w := by
  constructor
  · intro h
    constructor
    · intro a ha b hb tail he
      obtain ⟨d,hd,hh⟩ := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) _
        (List.mem_append_left _ (List.mem_map.mpr ⟨b,hb,rfl⟩)) tail he
      exact ⟨d,by simpa using hd,hh⟩
    · intro a ha b hb tail he
      obtain ⟨d,hd,hh⟩ := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) _
        (List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩)) tail he
      exact ⟨d,by simpa using hd,hh⟩
  · intro h a ha b hb tail he
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
    all_goals obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    all_goals obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    · obtain ⟨d,hd,hh⟩ := h.1 x hx y hy tail he
      exact ⟨d,by simpa using congrArg (0::·) hd,hh⟩
    · obtain ⟨X,hX⟩ := hz x hx
      obtain ⟨Y,hY⟩ := hw y hy
      change y.sourcePath=x.sourcePath++tail at he
      rw [hX,hY] at he
      exact False.elim (hn (List.cons.inj he).1.symm)
    · obtain ⟨X,hX⟩ := hw x hx
      obtain ⟨Y,hY⟩ := hz y hy
      change y.sourcePath=x.sourcePath++tail at he
      rw [hX,hY] at he
      exact False.elim (hn (List.cons.inj he).1)
    · obtain ⟨d,hd,hh⟩ := h.2 x hx y hy tail he
      exact ⟨d,by simpa using congrArg (1::·) hd,hh⟩

@[simp] theorem ancestry_wrap2_lr (f : CutTree→CutTree→CutTree) (z w : RawBuilt) :
    AncestryOrigins (wrap2 f (z.sourceChild 0) (w.sourceChild 1)) ↔ AncestryOrigins z ∧ AncestryOrigins w := by
  rw [ancestry_wrap2 f _ _ (i:=0) (j:=1) (by decide) (by simp) (by simp),ancestry_child,ancestry_child]
@[simp] theorem ancestry_wrap2_l1 (f : CutTree→CutTree→CutTree) (g : CutTree→CutTree) (z w : RawBuilt) :
    AncestryOrigins (wrap2 f (z.sourceChild 0) (wrap1 g (w.sourceChild 1))) ↔ AncestryOrigins z ∧ AncestryOrigins w := by
  rw [ancestry_wrap2 f _ _ (i:=0) (j:=1) (by decide) (by simp) (by simp),ancestry_child,ancestry_wrap1,ancestry_child]
@[simp] theorem ancestry_wrap2_11 (f : CutTree→CutTree→CutTree) (g h : CutTree→CutTree) (z w : RawBuilt) :
    AncestryOrigins (wrap2 f (wrap1 g (z.sourceChild 0)) (wrap1 h (w.sourceChild 1))) ↔ AncestryOrigins z ∧ AncestryOrigins w := by
  rw [ancestry_wrap2 f _ _ (i:=0) (j:=1) (by decide) (by simp) (by simp),ancestry_wrap1,ancestry_wrap1,ancestry_child,ancestry_child]
@[simp] theorem ancestry_wrap2_leaf1 (f : CutTree→CutTree→CutTree) (g : CutTree→CutTree) (t : CutTree) (w : RawBuilt) :
    AncestryOrigins (wrap2 f (RawBuilt.leaf t) (wrap1 g (w.sourceChild 0))) ↔ AncestryOrigins w := by
  rw [ancestry_wrap2 f _ _ (i:=1) (j:=0) (by decide) (by simp) (by simp)]
  simp

@[simp] theorem ancestry_wrap2_leaf0 (f : CutTree→CutTree→CutTree) (t : CutTree) (w : RawBuilt) :
    AncestryOrigins (wrap2 f (RawBuilt.leaf t) (w.sourceChild 0)) ↔ AncestryOrigins w := by
  rw [ancestry_wrap2 f _ _ (i:=1) (j:=0) (by decide) (by simp) (by simp)]
  simp

def AllNonRoot (z : RawBuilt) : Prop := ∀ o∈z.origins, o.sourcePath≠[]
@[simp] theorem allNonRoot_child (z : RawBuilt) (i : Nat) : AllNonRoot (z.sourceChild i) := by simp [AllNonRoot,RawBuilt.sourceChild]
@[simp] theorem allNonRoot_wrap1 (f : CutTree→CutTree) (z : RawBuilt) : AllNonRoot (wrap1 f z) ↔ AllNonRoot z := by simp [AllNonRoot,wrap1,RawBuilt.targetChild]
@[simp] theorem allNonRoot_wrap2 (f : CutTree→CutTree→CutTree) (z w : RawBuilt) : AllNonRoot (wrap2 f z w) ↔ AllNonRoot z ∧ AllNonRoot w := by
  constructor
  · intro h
    exact ⟨fun a ha=>h {a with targetPath:=0::a.targetPath} (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)),
      fun a ha=>h {a with targetPath:=1::a.targetPath} (List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩
  · intro h o ho
    rcases List.mem_append.mp ho with ho|ho
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho; exact h.1 a ha
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho; exact h.2 a ha
@[simp] theorem allNonRoot_leaf (p : CutTree) : AllNonRoot (RawBuilt.leaf p) := by simp [AllNonRoot,RawBuilt.leaf]

/-- Root source ownership is added without imposing strict depth on
   structural wrappers, but eigenvariable rules must protect their full
   shell from every proper source-descendant edit. -/
theorem ancestry_add (c : Ctx) (p : Pf) (χ : Names) (C : Br) (r : RawRefs) (z : RawBuilt)
    (deep : AllDepth z (eigenDepth p)) (nonroot : AllNonRoot z) :
    AncestryOrigins (addOrigin c p χ C r z) ↔ AncestryOrigins z := by
  constructor
  · intro h a ha b hb tail he
    exact h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) tail he
  · intro h a ha b hb tail he
    rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨[],rfl,by intro hn; change []=[]++tail at he; simp at he; exact False.elim (hn he)⟩
    · exact ⟨b.targetPath,rfl,fun _=>deep b hb⟩
    · have hh : []=a.sourcePath++tail := he
      exact False.elim (nonroot a ha (List.append_eq_nil_iff.mp hh.symm).1)
    · exact h a ha b hb tail he

theorem ancestryOrigins_complete {c p χ C r z} (h : compileRaw c p χ C r=some z) : AncestryOrigins z := by
  induction p generalizing c χ C r z <;> rw [compileRaw.eq_def] at h
  all_goals simp only [Bind.bind,Option.bind] at h
  all_goals repeat' (first | split at h | simp only [Option.map] at h | contradiction)
  all_goals try contradiction
  all_goals simp_all only [audit_optionPure,Option.map_eq_some_iff,audit_leafMatch,Option.some.injEq]
  all_goals splitOriginWitnesses
  all_goals try splitActualTheoryLeaf
  all_goals try contradiction
  all_goals simp_all (config := { failIfUnchanged := false }) only [Option.some.injEq]
  all_goals subst_vars
  all_goals try subst z
  all_goals rw [ancestry_add _ _ _ _ _ _ (by simp [eigenDepth]) (by simp)]
  all_goals simp_all only [ancestry_leaf,ancestry_child,ancestry_wrap1,ancestry_wrap2_lr,ancestry_wrap2_l1,ancestry_wrap2_11,ancestry_wrap2_leaf0,ancestry_wrap2_leaf1,true_and,and_true]
  all_goals first | solve_by_elim | (constructor <;> solve_by_elim)

#print axioms ancestryOrigins_complete
end LaverNestedTheoryKernel
