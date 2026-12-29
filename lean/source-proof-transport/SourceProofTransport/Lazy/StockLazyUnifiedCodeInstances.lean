import SourceProofTransport.Lazy.StockLazyUnifiedScopedRecipe

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible pullNames tag)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- An index for a *code* test, not a semantic witness. The function
field is never observed by a CodeInstances test. -/
def markedSyntax (R : Root) (k : Nat) (s : Nat) (t : E) : Obj R k s :=
  match s with
  | 0 => t
  | _+1 => (t,fun _ => rejectCores R k)

theorem marked_syntax_tag (R : Root) (k s : Nat) (t : E) :
    tag s (markedSyntax R k s t) = t := by
  cases s <;> rfl

/-- The actual test uses the whole interpreted source term in the
captured valuation. A mark does not act as a set implementation. -/
def codeInstances (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (s : Nat) (a : E) :
    ActualInstances R k s where
  candidate mark := (eval (crossAlgebra R k hk) ρ σ (E.plug (tag s mark) 0 a)).2
  authorized t mark := tag s mark = t
  exactTag := fun _ _ h => h

theorem code_instances_selected {s : Nat} {a t : E} (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) :
    (codeInstances (hk:=hk) ρ σ s a).authorized t (markedSyntax R k s t) ∧
    (codeInstances (hk:=hk) ρ σ s a).candidate (markedSyntax R k s t) =
      (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2 := by
  exact ⟨marked_syntax_tag R k s t,by simp only [codeInstances,marked_syntax_tag]⟩

/-- Every physically typed selected t is covered by the exact lexical
body IH, even if the semantic value's tag differs from t after scope
evaluation. The substituted body and the test agree on the full object. -/
theorem code_test_actual_family {s old : Nat} {C F : Frame} {r : Role} {a : E}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (aOK : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (ih : NamedBodyIH (hk:=hk) ρ σ hf ha P g) :
    CrossPos (hk:=hk) (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ σ s a)) (.family hf ha P g) := by
  apply selected_generated_family
  intro D w t ht mark source q incoming
  apply ih w ht q
  rw [named_body_same_candidate (hk:=hk) ρ σ sorts aOK ha ht]
  have equality : tag s mark = t := source
  change CrossNeg (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug (tag s mark) 0 a)).2 q at incoming
  rwa [equality] at incoming

theorem code_test_actual_spec {C : Frame} {s : Nat} {a t : E}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (ht : t.kind k [] = some (.obj s)) (p : CCell R k C (pos (E.all s a)))
    (h : CrossPos (hk:=hk) (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ σ s a)) p) :
    CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2 (.specOut t ht p) := by
  obtain ⟨auth,same⟩ := code_instances_selected (hk:=hk) (s:=s) (a:=a) (t:=t) ρ σ
  have good : CrossPos (hk:=hk) ((codeInstances (hk:=hk) ρ σ s a).candidate (markedSyntax R k s t))
      (.specOut t ht p) :=
    selected_spec _ ht _ auth p h
  rwa [same] at good

theorem world_code_fresh {s old : Nat} {C F : Frame} {a : E} {r z : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (aOK : OK k [s] a .fm)
    (code : Code R k F) (read : Read F r (neg (E.all s a)))
    (hf : bound (bracket F) ≤ old)
    (P : Code R k (⟨z,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (actual : revealHead hk code = .rule (.fresh s a old z read hf P))
    (port : Included (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ σ s a)) (world.read read).candidate)
    (ih : NamedBodyIH (hk:=hk) ρ σ hf (room read.mem hf) P g) :
    accessible hk (.exec code g) := by
  let created : Occurrence (.family hf (room read.mem hf) P g) hk :=
    ⟨_, code_test_actual_family ρ σ sorts aOK hf _ P g ih⟩
  apply accessible_go hk (y:=samePlay (.family hf (room read.mem hf) P g) (g.read read))
  · rw [next,actual]; rfl
  · exact oriented_play created (world.read read) port (.nil _)

theorem world_code_allT {s : Nat} {a t : E} {C F : Frame} {r z : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (code : Code R k F) (read : Read F r (pos (E.all s a))) (ht : t.kind k [] = some (.obj s))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (actual : revealHead hk code = .rule (.allT s a t z read ht P))
    (port : Included (world.read read).candidate (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ σ s a)))
    (child :
      ∀ o : Occurrence (.specOut t ht (g.read read)) hk,
      o.candidate = (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2 →
      OccurrenceEnv hk (.cons (r:=⟨z,pos (E.plug t 0 a)⟩) (.specOut t ht (g.read read)) g) →
      accessible hk (.exec P (.cons (.specOut t ht (g.read read)) g))) :
    accessible hk (.exec code g) := by
  let created : Occurrence (.specOut t ht (g.read read)) hk :=
    ⟨_, code_test_actual_spec ρ σ ht _ (cross_pos_monotone port (world.read read).realizes)⟩
  apply accessible_go hk (y:=.exec P (.cons (.specOut t ht (g.read read)) g))
  · rw [next,actual]; rfl
  · exact child created rfl (.cons created world)

#print axioms code_test_actual_family
#print axioms code_test_actual_spec
#print axioms world_code_fresh
#print axioms world_code_allT
end StockLazyUnifiedFront.ScopeCredit

