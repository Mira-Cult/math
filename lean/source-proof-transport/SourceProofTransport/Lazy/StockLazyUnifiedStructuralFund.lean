import SourceProofTransport.Lazy.StockLazyUnifiedCrossModalCollars

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedGuardPublish
open ScopedSem (Objects Stack visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Structural proof size for the actual installed literal. In
particular names, layouts and selected numerical witnesses are not
used as depth bounds. -/
def literalHeight : CutTree → Nat
  | .bot | .clash .. | .clashE _ | .impossible .. => 1
  | .notT _ P | .notF _ P | .andT _ _ P | .allT _ _ _ P | .fresh _ _ _ P
  | .betaT _ _ _ P | .betaF _ _ _ P | .thin _ P => literalHeight P + 1
  | .cut _ L T | .andF _ _ L T => max (literalHeight L) (literalHeight T) + 1

/-- The induction tracks scoped proof constructions, not execution
histories. The exact live environment is carried, and its world is
required as a genuine proof-carrying argument. -/
inductive FundamentalTask (R : Root) (k : Nat) (hk : 1 < k) : Type where
  | original {C F : Frame} (source : Handle R k F)
      (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g) : FundamentalTask R k hk
  | scoped {C F D : Frame} (source : Handle R k F) (m : Mount k F D)
      (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g) : FundamentalTask R k hk
  | literal {C F D : Frame} (p : StockReadyAll.SourceTree k F) (m : Mount k F D)
      (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g) : FundamentalTask R k hk

def FundamentalTask.index : FundamentalTask R k hk → Nat × Nat
  | .original h _ _ | .scoped h _ _ _ => (1,StockLogicalBase.sourceHeight h.source.cursor.proof)
  | .literal p _ _ _ => (0,literalHeight p.erase)

def FundamentalTask.command : FundamentalTask R k hk → Sigma (fun C : Frame => CCmd R k C)
  | .original h g _ => ⟨_,.exec (.authored h) g⟩
  | .scoped h m g _ => ⟨_,.exec (m.install (.authored h)) g⟩
  | .literal p mount g _ => ⟨_,.exec (mount.install (.ready p)) g⟩

def FundamentalTask.claim (q : FundamentalTask R k hk) : Prop :=
  accessible hk q.command.2

def FundamentalTask.below (child parent : FundamentalTask R k hk) : Prop :=
  Prod.Lex Nat.lt Nat.lt child.index parent.index

def StructuralIH (q : FundamentalTask R k hk) : Prop :=
  ∀ p : FundamentalTask R k hk, p.below q → p.claim

theorem structural_task_induction
    (clause : ∀ q : FundamentalTask R k hk, StructuralIH q → q.claim) :
    ∀ q : FundamentalTask R k hk, q.claim := by
  intro q
  have W : WellFounded (Prod.Lex Nat.lt Nat.lt) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  have lifted : WellFounded (FundamentalTask.below : FundamentalTask R k hk → _ → Prop) :=
    InvImage.wf FundamentalTask.index W
  exact lifted.induction q (fun p prior => clause p prior)

theorem actual_source_cut_step {C F : Frame} {a : E} {Lp Rp : Pf} {l r : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (h : Handle R k F) (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨r,pos a⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (wf : a.kind k [] = some .fm) {formula : Fm}
    (shape : h.source.cursor.proof = .cut formula Lp Rp)
    (leftSource : L.h.source.cursor.proof = Lp) (rightSource : T.h.source.cursor.proof = Rp)
    (actual : originalHead hk h = .rule (.cut a l r wf (.view L) (.view T)))
    (ih : StructuralIH (.original h g world)) :
    accessible hk (.exec (.authored h) g) := by
  apply original_cut_premises_fund ρ σ sorts h L T g world wf actual
  · intro D w q occurrence aligned childEnv child
    apply ih (.original L.h _ child)
    apply Prod.Lex.right
    change StockLogicalBase.sourceHeight L.h.source.cursor.proof < StockLogicalBase.sourceHeight h.source.cursor.proof
    rw [leftSource,shape]
    simp only [StockLogicalBase.sourceHeight]
    omega
  · intro o aligned childEnv child
    apply ih (.original T.h _ child)
    apply Prod.Lex.right
    change StockLogicalBase.sourceHeight T.h.source.cursor.proof < StockLogicalBase.sourceHeight h.source.cursor.proof
    rw [rightSource,shape]
    simp only [StockLogicalBase.sourceHeight]
    omega

theorem actual_source_and_step {C F : Frame} {a b : E} {Lp Rp : Pf} {r l j : Role}
    (h : Handle R k F) (port : Read F r (neg (.conj a b)))
    (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨j,neg b⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (shape : h.source.cursor.proof = .andR Lp Rp)
    (leftSource : L.h.source.cursor.proof = Lp) (rightSource : T.h.source.cursor.proof = Rp)
    (actual : originalHead hk h = .rule (.andF a b l j port (.view L) (.view T)))
    (X Y : CoreTests R k)
    (chosen : Included (crossAnd (hk:=hk) X Y) (world.read port).candidate)
    (ih : StructuralIH (.original h g world)) :
    accessible hk (.exec (.authored h) g) := by
  apply original_and_premises_fund h port L T g world actual X Y chosen
  · intro D w q occurrence aligned childEnv child
    apply ih (.original L.h _ child)
    apply Prod.Lex.right
    simp [StockLogicalBase.sourceHeight,shape,leftSource]
    omega
  · intro D w q occurrence aligned childEnv child
    apply ih (.original T.h _ child)
    apply Prod.Lex.right
    simp [StockLogicalBase.sourceHeight,shape,rightSource]
    omega

def pending_inherits {C F : Frame} (code : Code R k F) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g) (p : Pending R k C) (actual : next hk (.exec code g) = .pending p) :
    OccurrenceEnv hk p.env := by
  cases chosen : revealHead hk code with
  | demand leaf mount =>
    simp only [next,chosen] at actual
    cases Result.pending.inj actual
    exact world
  | _ => simp [next,chosen] at actual

/-- The six original theory leaves call the actual mounted literal in
the lower induction layer, not an axiom that all Ready commands
terminate. Their old source/reader environment is unchanged. -/
theorem actual_source_theory_step {C F : Frame} (h : Handle R k F)
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (p : Pending R k C) (actual : next hk (.exec (.authored h) g) = .pending p)
    (ih : StructuralIH (.original h g world)) :
    accessible hk (.exec (.authored h) g) := by
  apply actual_theory_ready_fund p actual
  intro t b audit selected exact
  exact ih (.literal (soughtLiteral p b) p.mount p.env
    (pending_inherits (.authored h) g world p actual)) (.left _ _ (Nat.zero_lt_succ 0))

/-- An owned guard body in a logical original branch enters that same
lower literal layer, with the exact already-issued material selected
by GuardBody. No chosen successor can forge a different producer. -/
theorem actual_source_guard_lower {C F D A : Frame} (h : Handle R k A)
    (oldEnv : Env (Code R k) k C A) (old : OccurrenceEnv hk oldEnv)
    (code : Code R k D) (gate : Guard R k F) (m : Mount k F D)
    (env : Env (Code R k) k C D) (new : OccurrenceEnv hk env)
    (actual : revealHead hk code = .guard gate m)
    (ih : StructuralIH (.original h oldEnv old)) :
    accessible hk (.exec code env) := by
  apply guarded_leaf_fund code gate m env actual
  intro body preview
  exact ih (.literal body.body m env new) (.left _ _ (Nat.zero_lt_succ 0))

/-- At the original seed no input realization assumption remains.
The residual compiler obligation is local for arbitrary scoped tasks,
with only the genuinely smaller authored/installed premises as IH. -/
theorem original_seed_from_structural_fund {F : Frame} (h : Handle R k F)
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (caseFund : ∀ q : FundamentalTask R k hk, StructuralIH q → q.claim) :
    accessible hk (StockLazyUnifiedFront.seed h) := by
  let w := seedWorld (hk:=hk) ρ σ F
  exact structural_task_induction caseFund (.original h _ w)

#print axioms structural_task_induction
#print axioms actual_source_cut_step
#print axioms actual_source_and_step
#print axioms actual_source_theory_step
#print axioms actual_source_guard_lower
#print axioms original_seed_from_structural_fund
end StockLazyUnifiedFront.ScopeCredit

