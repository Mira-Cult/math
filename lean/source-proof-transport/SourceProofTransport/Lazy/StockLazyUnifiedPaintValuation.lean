import SourceProofTransport.Lazy.StockLazyUnifiedCrossFamily

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit.ScopedSem
open RichGentzen
open RichGentzen.Internal (Ren paint Typed)

variable {U : Type} {M : Algebra U} {k s : Nat} {Γ : List Nat} {K : Kind}
  {ν : Objects U} {a : E}

def pullNames (M : Algebra U) (ν : Objects U) (B : StockScopeReady.Ren k) : Objects U :=
  fun s i => proj M s (eval M ν padding (StockScopeReady.lookup B s i)).1

theorem pull_term {B : StockScopeReady.Ren k} (sorts : Typed k (visible ν)) {s i : Nat} (h : s < k)
    (σ : Stack U) :
    (eval M ν σ (StockScopeReady.lookup B s i)).1 = ⟨s,pullNames M ν B s i⟩ ∧
      tag s (pullNames M ν B s i) = paint (visible ν) (StockScopeReady.lookup B s i) := by
  have original := StockScopeReady.lookup_typed B s i h
  have same : eval M ν σ (StockScopeReady.lookup B s i) =
      eval M ν padding (StockScopeReady.lookup B s i) :=
    local_slots sorts original (by intro j h; simp at h)
  obtain ⟨d,e,shown⟩ := exact_value (M:=M) (σ:=padding) sorts original
  unfold pullNames
  rw [same,e,proj_pack]
  exact ⟨rfl,shown.symm⟩

theorem paint_pull {B : StockScopeReady.Ren k} (sorts : Typed k (visible ν)) (h : OK k Γ a K) :
    paint (visible ν) (paint (StockScopeReady.lookup B) a) = paint (visible (pullNames M ν B)) a := by
  induction h with
  | p b => exact ((pull_term (M:=M) (B:=B) sorts b padding).2).symm
  | slot | zero | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => simp only [paint,ih]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [paint,ih,jh]

/-- Actual compiler paint transports object functions, not just tags. -/
theorem eval_pull {B : StockScopeReady.Ren k} (sorts : Typed k (visible ν)) (h : OK k Γ a K)
    (σ : Stack U) :
    eval M ν σ (paint (StockScopeReady.lookup B) a) = eval M (pullNames M ν B) σ a := by
  induction h generalizing σ with
  | @p Γ n s good =>
    have q := StockScopeReady.lookup_typed B s n good
    rw [paint,as_data q,(pull_term (M:=M) (B:=B) sorts good σ).1]
    rfl
  | slot | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [paint,eval,ih]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [paint,eval,ih,jh]
  | abs _ body ih =>
    simp only [paint,eval,paint_pull (M:=M) sorts body,ih]
  | all _ _ ih => simp only [paint,eval,ih]

theorem selected_names_old {s old i r : Nat} {t : E} (ht : t.kind k [] = some (.obj s))
    (different : (s,old) ≠ (r,i)) :
    pullNames M ν [StockScopeReady.Binding.actual old t ht] r i = ν r i := by
  unfold pullNames
  have q : StockScopeReady.lookup [StockScopeReady.Binding.actual old t ht] r i = .p r i := by
    simp [StockScopeReady.lookup,StockScopeReady.Binding.actual,different]
  rw [q]
  exact proj_pack M (ν r i)

theorem selected_names_new {s old : Nat} {t : E} (ht : t.kind k [] = some (.obj s)) :
    pullNames M ν [StockScopeReady.Binding.actual old t ht] s old =
      proj M s (eval M ν padding t).1 := by
  unfold pullNames
  have q : StockScopeReady.lookup [StockScopeReady.Binding.actual old t ht] s old = t := by
    simp [StockScopeReady.lookup,StockScopeReady.Binding.actual]
  rw [q]

def levelOK (k : Nat) : Kind → Prop
  | .fm => True
  | .obj s => s < k

theorem level_ok (h : OK k Γ a K) : levelOK k K := by
  induction h <;> first | assumption | exact True.intro

/-- The exact same one-binding paint used by sourceScopes.specialize. -/
theorem selected_nominal_body {s old : Nat} {a t : E}
    (sorts : Typed k (visible ν)) (ha : OK k [s] a .fm) (room : a.roof ≤ old)
    (ht : t.kind k [] = some (.obj s)) (σ : Stack U) :
    eval M (pullNames M ν [StockScopeReady.Binding.actual old t ht]) σ
        (E.plug (.p s old) 0 a) =
      eval M ν (push (eval M ν σ t).1 σ) a := by
  have ht' : OK k [] t (.obj s) := OK.ofCheck ht
  have source : OK k [] (E.plug (.p s old) 0 a) .fm :=
    RichGentzen.Internal.opened ha (.p (level_ok ht'))
  rw [← eval_pull (B:=[StockScopeReady.Binding.actual old t ht]) sorts source]
  have opened : paint (StockScopeReady.lookup [StockScopeReady.Binding.actual old t ht])
      (E.plug (.p s old) 0 a) = E.plug t 0 (paint E.p a) :=
    StockScopeReady.paintBorn ([] : StockScopeReady.Ren k) (StockScopeReady.Binding.actual old t ht) a room
  rw [opened]
  change eval M ν σ (E.plug t 0 (paint E.p a)) = _
  rw [RichGentzen.Internal.paint_id]
  exact instanceAt sorts ha ht'

/-- The canonical Comp object keeps this actual authored matrix and
its captured valuation for all typed lower-sort semantic arguments. -/
theorem comp_matrix_body (ν : Objects U) (σ : Stack U) {s : Nat} {a t : E}
    (sorts : Typed k (visible ν))
    (ha : OK k [] (.ap (.abs s a) t) .fm) :
    ∃ w : D U (s+1),
      (eval M ν σ (.abs s a)).1 = ⟨s+1,w⟩ ∧
      (∀ d : D U s, w.2 d = (eval M ν (push ⟨s,d⟩ σ) a).2) ∧
      (eval M ν σ (.ap (.abs s a) t)).2 = (eval M ν σ (E.plug t 0 a)).2 := by
  refine ⟨(.abs s (E.close (tags σ) 1 (paint (visible ν) a)),
    fun d => (eval M ν (push ⟨s,d⟩ σ) a).2),rfl,fun _ => rfl,?_⟩
  exact (beta sorts ha).2

#print axioms eval_pull
#print axioms selected_nominal_body
#print axioms comp_matrix_body
end StockLazyUnifiedFront.ScopeCredit.ScopedSem

