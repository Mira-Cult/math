import SourceProofTransport.Lazy.StockLazyUnifiedScopeCounterexample

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit.ScopedSem
open RichGentzen
open RichGentzen.Internal (Ren paint Typed)

variable {U : Type}

/-- The exact nominal support of an authored term; de Bruijn bound
slots live in the separate typed stack and are not closure keys. -/
def nominalSupport : E → List (Nat × Nat)
  | .p s i => [(s,i)]
  | .slot _ | .zero | .bot => []
  | .succ t | .neg t | .abs _ t | .all _ t => nominalSupport t
  | .add a b | .mul a b | .eq a b | .ap a b | .conj a b =>
    nominalSupport a ++ nominalSupport b

def EqualOn (ρ₁ ρ₂ : Objects U) (keys : List (Nat × Nat)) : Prop :=
  ∀ s i, (s,i) ∈ keys → ρ₁ s i = ρ₂ s i

theorem EqualOn.left {ρ₁ ρ₂ : Objects U} {l r : List (Nat × Nat)}
    (h : EqualOn ρ₁ ρ₂ (l++r)) : EqualOn ρ₁ ρ₂ l :=
  fun s i q => h s i (List.mem_append_left r q)

theorem EqualOn.right {ρ₁ ρ₂ : Objects U} {l r : List (Nat × Nat)}
    (h : EqualOn ρ₁ ρ₂ (l++r)) : EqualOn ρ₁ ρ₂ r :=
  fun s i q => h s i (List.mem_append_right l q)

theorem paint_agrees_on_support {ρ₁ ρ₂ : Objects U} (a : E)
    (agree : EqualOn ρ₁ ρ₂ (nominalSupport a)) :
    paint (visible ρ₁) a = paint (visible ρ₂) a := by
  induction a with
  | p s i => exact congrArg (tag s) (agree s i (by simp [nominalSupport]))
  | slot | zero | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih =>
    simp only [paint,ih agree]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [paint,ih agree.left,jh agree.right]

/-- Full object equality, including the higher captured function,
follows from agreement on this exact finite authored support. -/
theorem eval_agrees_on_support (M : Algebra U) {ρ₁ ρ₂ : Objects U} (a : E) (σ : Stack U)
    (agree : EqualOn ρ₁ ρ₂ (nominalSupport a)) :
    eval M ρ₁ σ a = eval M ρ₂ σ a := by
  induction a generalizing σ with
  | p s i =>
    have same := agree s i (by simp [nominalSupport])
    simp only [eval,same]
  | slot | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [eval,ih _ agree]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [eval,ih _ agree.left,jh _ agree.right]
  | abs s body ih =>
    have visible := paint_agrees_on_support body agree
    simp only [eval,visible,ih _ agree]
  | all _ body ih => simp only [eval,ih _ agree]

theorem EqualOn.same_bound_object {ρ₁ ρ₂ : Objects U} {keys : List (Nat × Nat)} {s i : Nat}
    (h : EqualOn ρ₁ ρ₂ keys) (d : D U s) :
    EqualOn (scopedOverride ρ₁ s i d) (scopedOverride ρ₂ s i d) keys := by
  intro t j belongs
  unfold scopedOverride
  split
  · rfl
  · exact h t j belongs

/-- If both actual compiler renamings resolve the same captured
objects on the original source support, their instantiated semantics
coincide even when the two concrete printed terms are different. -/
theorem painted_eval_coupled (M : Algebra U) (a : E) {k : Nat} {Γ : List Nat} {K : Kind}
    (ok : OK k Γ a K) (σ : Stack U) (ρ₁ ρ₂ : Objects U)
    (t₁ : Typed k (visible ρ₁)) (t₂ : Typed k (visible ρ₂))
    (B₁ B₂ : StockScopeReady.Ren k)
    (same : EqualOn (pullNames M ρ₁ B₁) (pullNames M ρ₂ B₂) (nominalSupport a)) :
    eval M ρ₁ σ (paint (StockScopeReady.lookup B₁) a) =
      eval M ρ₂ σ (paint (StockScopeReady.lookup B₂) a) := by
  rw [eval_pull t₁ ok σ,eval_pull t₂ ok σ]
  exact eval_agrees_on_support M a σ same

#print axioms eval_agrees_on_support
#print axioms EqualOn.same_bound_object
#print axioms painted_eval_coupled
end StockLazyUnifiedFront.ScopeCredit.ScopedSem

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open ScopedSem (Objects Stack eval visible pullNames nominalSupport EqualOn)

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem source_painted_instance_contract {s : Nat} {a : E}
    (ρ₁ ρ₂ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts₁ : Typed k (visible ρ₁)) (sorts₂ : Typed k (visible ρ₂))
    (m₁ m₂ : StockScopeReady.Ren k) (matrix : OK k [s] a .fm)
    (joint : ∀ {t : E}, t.kind k [] = some (.obj s) →
      EqualOn (pullNames (crossAlgebra R k hk) ρ₁ m₁)
              (pullNames (crossAlgebra R k hk) ρ₂ m₂) (nominalSupport (E.plug t 0 a))) :
    ∀ {t : E}, t.kind k [] = some (.obj s) →
      (eval (crossAlgebra R k hk) ρ₁ σ (paint (StockScopeReady.lookup m₁) (E.plug t 0 a))).2 =
      (eval (crossAlgebra R k hk) ρ₂ σ (paint (StockScopeReady.lookup m₂) (E.plug t 0 a))).2 := by
  intro t ht
  exact congrArg Prod.snd
    (ScopedSem.painted_eval_coupled _ _ (RichGentzen.Internal.opened matrix (OK.ofCheck ht))
      σ ρ₁ ρ₂ sorts₁ sorts₂ m₁ m₂ (joint ht))

/-- Common actual read contract for a shared nominal interpretation
on exactly the finite support (including the actual request). -/
theorem source_same_scope_transfer {s : Nat} {a : E}
    (ρ₁ ρ₂ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (joint : ∀ {t : E}, t.kind k [] = some (.obj s) → EqualOn ρ₁ ρ₂ (nominalSupport (E.plug t 0 a))) :
    Included (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ₁ σ s a))
      (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ₂ σ s a)) := by
  apply code_owner_transfer
  intro t ht
  have same := congrArg Prod.snd (ScopedSem.eval_agrees_on_support (crossAlgebra R k hk) (E.plug t 0 a) σ (joint ht))
  rw [same]
  intro C a p hp
  exact hp

#print axioms source_painted_instance_contract
#print axioms source_same_scope_transfer
end StockLazyUnifiedFront.ScopeCredit

