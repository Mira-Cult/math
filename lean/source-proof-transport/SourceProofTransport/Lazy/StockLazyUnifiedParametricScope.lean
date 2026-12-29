import SourceProofTransport.Lazy.StockLazyUnifiedOrientedOpening

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Algebra Objects Stack eval visible push tag)

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem ScopedSem.roof_support {a : E} {s i : Nat}
    (h : (s,i) ∈ ScopedSem.nominalSupport a) : i < a.roof := by
  induction a with
  | p _ _ => simp [ScopedSem.nominalSupport] at h; cases h; simp [E.roof]; omega
  | slot | zero | bot => simp [ScopedSem.nominalSupport] at h
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => exact ih h
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (jh h) (Nat.le_max_right _ _)

theorem scoped_override_typed {U : Type} {ρ : Objects U} {n s : Nat}
    (sorts : Typed k (visible ρ)) (d : ScopedSem.D U s)
    (dt : OK k [] (tag s d) (.obj s)) : Typed k (visible (scopedOverride ρ s n d)) := by
  intro q i h
  unfold ScopedSem.visible scopedOverride
  split
  · rename_i same
    have s0 := congrArg Prod.fst same
    have n0 := congrArg Prod.snd same
    dsimp at s0 n0
    subst q
    subst i
    exact dt
  · exact sorts q i h

/-- The strong body law with an arbitrary actual parameter implementation.
It is independent of the tag-to-implementation uniqueness that failed
in the two-scope foil. A later original-source proof must derive the
body IH for this explicit full parameter, not infer it from its tag. -/
theorem old_scope_parametric_open {U : Type} (M : Algebra U) (ρ : Objects U) (σ : Stack U)
    {s n : Nat} {a : E} (sorts : Typed k (visible ρ))
    (matrix : OK k [s] a .fm) (room : a.roof ≤ n)
    (d : ScopedSem.D U s) (dOk : OK k [] (tag s d) (.obj s)) :
    eval M (scopedOverride ρ s n d) σ (E.plug (.p s n) 0 a) =
      eval M ρ (push ⟨s,d⟩ σ) a := by
  let ν := scopedOverride ρ s n d
  have old : ScopedSem.EqualOn ν ρ (ScopedSem.nominalSupport a) := by
    intro l i present
    have age : i < n := Nat.lt_of_lt_of_le (ScopedSem.roof_support present) room
    have distinct : (s,n) ≠ (l,i) := by
      intro e
      have bad := congrArg Prod.snd e
      dsimp at bad
      omega
    simp [ν,scopedOverride,distinct]
  have nOK : OK k [] (.p s n) (.obj s) := .p (ScopedSem.level_ok dOk)
  have body := ScopedSem.instanceAt (scoped_override_typed (n:=n) sorts d dOk) matrix nOK (σ:=σ) (M:=M)
  change eval M ν σ (E.plug (.p s n) 0 a) = _ at body
  have chosen : (eval M ν σ (.p s n)).1 = ⟨s,d⟩ := by simp [ν,ScopedSem.eval,scopedOverride,ScopedSem.obj]
  rw [body,chosen]
  exact ScopedSem.eval_agrees_on_support M a _ old

def ParametricBodyAt (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) {s n : Nat} {C F : Frame} {a : E} {r : Role}
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (P : Code R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Env (Code R k) k C F) : Prop :=
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
    (d : Obj R k s), tag s d = t → ∀ (q : CCell R k D (neg (E.plug t 0 a))),
      CrossNeg (hk:=hk) (eval M (scopedOverride ρ s n d) σ (E.plug (.p s n) 0 a)).2 q →
      accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

theorem arbitrary_family_parametric_bridge {s n : Nat} {C F : Frame} {a : E} {r : Role}
    (M : Algebra (CoreTests R k)) (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (P : Code R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (general : ParametricBodyAt (hk:=hk) M ρ σ hf ha P g) :
    CrossPos (hk:=hk) (crossAlls (hk:=hk) (fun d : Obj R k s =>
      (eval M ρ (push ⟨s,d⟩ σ) a).2)) (.family hf ha P g) := by
  apply cross_generated_family
  intro D w t ht d tagEq q linked
  apply general w ht d tagEq q
  have dOk : OK k [] (tag s d) (.obj s) := by rw [tagEq]; exact OK.ofCheck ht
  rw [old_scope_parametric_open M ρ σ sorts matrix ha d dOk]
  exact @linked

#print axioms ScopedSem.roof_support
#print axioms old_scope_parametric_open
#print axioms arbitrary_family_parametric_bridge
end StockLazyUnifiedFront.ScopeCredit

