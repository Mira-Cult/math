import SourceProofTransport.Lazy.StockLazyUnifiedSortValuation

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand
open ScopedSem (Algebra Objects eval push visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- A candidate's printed interface is an index, not a lookup key.
The interpretation is used only to test the actual selected cell. -/
abbrev Reader (U : Type) (R : Root) (k : Nat) := U → (a : E) → Bases R k a

def scopedInstance {U : Type} (M : Algebra U) (ρ : Objects U) (σ : ScopedSem.Stack U)
    (Evd : Reader U R k) (a t : E) : Bases R k (E.plug t 0 a) :=
  Evd (eval M ρ (push (eval M ρ σ t).1 σ) a).2 (E.plug t 0 a)

theorem selected_instance_same_bases {U : Type} (M : Algebra U) (ρ : Objects U)
    (σ : ScopedSem.Stack U) (Evd : Reader U R k) {s : Nat} {a t : E}
    (old : Typed k (visible ρ)) (body : OK k [s] a .fm) (actual : OK k [] t (.obj s)) :
    scopedInstance M ρ σ Evd a t =
      Evd (eval M ρ σ (E.plug t 0 a)).2 (E.plug t 0 a) := by
  unfold scopedInstance
  rw [ScopedSem.instanceAt old body actual]

abbrev ReflectedInstance {U : Type} (M : Algebra U) (ρ : Objects U) (σ : ScopedSem.Stack U)
    (Evd : Reader U R k) (a : E) : Prop :=
  ∀ {C t r} (h : Read C r (neg (E.plug t 0 a))),
    Neg (hk:=hk) (scopedInstance M ρ σ Evd a t) (.neutral h)

def instanceSemantics {U : Type} (M : Algebra U) (ρ : Objects U) (σ : ScopedSem.Stack U)
    (Evd : Reader U R k) (s : Nat) (a : E) (H : ReflectedInstance (hk:=hk) M ρ σ Evd a) :
    InstanceTests (badOrderedPole R k hk) s a :=
  orderedInstances (scopedInstance M ρ σ Evd a) (fun h => H h)

/-- The actual source-aligned Gen child needs one parametric hypothesis
on its existing Code under the real selected witness and actual saved
environment. It does not quantify over arbitrary replacement code. -/
theorem semantic_family_body {U : Type} (M : Algebra U) (ρ : Objects U) (σ : ScopedSem.Stack U)
    (Evd : Reader U R k) {s old : Nat} {a : E}
    (H : ReflectedInstance (hk:=hk) M ρ σ Evd a)
    {C F : Frame} {r : Role} (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F)
    (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    (bodyIH : ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
      (q : CCell R k D (neg (E.plug t 0 a))),
      Neg (hk:=hk) (Evd (eval M ρ σ (E.plug t 0 a)).2 (E.plug t 0 a)) q →
      accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))) :
    FamilyBody (instanceSemantics M ρ σ Evd s a H) hf ha P g := by
  intro D w t ht q neg
  have identified := selected_instance_same_bases M ρ σ Evd sorts matrix (OK.ofCheck ht)
  have current : Neg (hk:=hk) (scopedInstance M ρ σ Evd a t) q := neg
  rw [identified] at current
  exact bodyIH w ht q current

/-- Exact actual AllT code uses the same syntactic instance Bases as
the one interpreted with its captured scoped argument. No formula
equality chooses a receiver or reconstructs an object value. -/
theorem selected_semantic_allT {U : Type} (M : Algebra U) (ρ : Objects U) (σ : ScopedSem.Stack U)
    (Evd : Reader U R k) {s : Nat} {a t : E}
    (H : ReflectedInstance (hk:=hk) M ρ σ Evd a)
    (sorts : Typed k (visible ρ)) (matrix : OK k [s] a .fm)
    {C F : Frame} {r z : Role} (code : Code R k F)
    (read : Read F r (pos (E.all s a))) (ht : t.kind k [] = some (.obj s))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (actual : revealHead hk code = .rule (.allT s a t z read ht P))
    (held : ForallPos (instanceSemantics M ρ σ Evd s a H) (g.read read))
    (bodyIH : Pos (hk:=hk) (Evd (eval M ρ σ (E.plug t 0 a)).2 (E.plug t 0 a))
      (.specOut t ht (g.read read)) →
      accessible hk (.exec P (.cons (.specOut t ht (g.read read)) g))) :
    accessible hk (.exec code g) := by
  apply allT_head_fund (instanceSemantics M ρ σ Evd s a H) code read ht P g actual held
  intro passed
  apply bodyIH
  intro D w q neg
  apply passed w q
  change Neg (hk:=hk) (scopedInstance M ρ σ Evd a t) q
  rw [selected_instance_same_bases M ρ σ Evd sorts matrix (OK.ofCheck ht)]
  exact neg

#print axioms selected_instance_same_bases
#print axioms semantic_family_body
#print axioms selected_semantic_allT
end StockLazyUnifiedFront.ScopeCredit

