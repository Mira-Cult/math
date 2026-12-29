import SourceProofTransport.Lazy.StockLazyUnifiedPaintValuation

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open ScopedSem (Algebra Objects Stack eval visible pullNames push)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- This is a constructor-specific logical IH for one exact source
child. Its scopes are the original live lexical environments plus the
actual typed instance selected by a request. It quantifies no substitute
handler code and no arbitrary differently-implemented same-tag object. -/
def NamedBodyIH {s old : Nat} (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C F : Frame} {a : E} {r : Role}
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) : Prop :=
  let M := crossAlgebra R k hk
  ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
    (q : CCell R k D (neg (E.plug t 0 a))),
    CrossNeg (hk:=hk) (eval M (pullNames M ρ [StockScopeReady.Binding.actual old t ht])
      σ (E.plug (.p s old) 0 a)).2 q →
    accessible hk (.exec ((sourceScopes R k).specialize P hf ha ht) (.cons q (w.env g)))

theorem named_body_same_candidate (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {s old : Nat} {a t : E} (sorts : Typed k (visible ρ))
    (body : OK k [s] a .fm) (room : a.roof ≤ old) (ht : t.kind k [] = some (.obj s)) :
    let M := crossAlgebra R k hk
    (eval M (pullNames M ρ [StockScopeReady.Binding.actual old t ht]) σ
      (E.plug (.p s old) 0 a)).2 = (eval M ρ σ (E.plug t 0 a)).2 := by
  have e := ScopedSem.selected_nominal_body (M:=crossAlgebra R k hk) sorts body room ht σ
  exact congrArg Prod.snd (e.trans (ScopedSem.instanceAt sorts body (OK.ofCheck ht)).symm)

/-- Actual rooted Family+Request rule with ordinary structural IH on
the same named authored child. Candidate equality opens through the
actual singleton renaming and through the scoped body, not its printed
formula or an arbitrary higher-order description of the witness. -/
theorem selected_authored_family_fund (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {s old : Nat} {C F : Frame} {a t : E} {r : Role} {n : Nat}
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (ih : NamedBodyIH (hk:=hk) ρ σ hf ha P g)
    (ht : t.kind k [] = some (.obj s)) (q : CCell R k C (neg (E.plug t 0 a)))
    (chosen : CrossNeg (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2 q)
    (z : Zig rootBeta (E.all s a) (E.all s a) n) :
    accessible hk (.play (.family hf ha P g) (.request t ht q) z) := by
  apply accessible_go hk (selected_family_rigid hf ha P g ht q z)
  apply ih (.id _) ht q
  change CrossNeg (hk:=hk) (eval (crossAlgebra R k hk)
    (pullNames (crossAlgebra R k hk) ρ [StockScopeReady.Binding.actual old t ht])
    σ (E.plug (.p s old) 0 a)).2 q
  rw [named_body_same_candidate (hk:=hk) ρ σ sorts body ha ht]
  exact chosen

/-- A canonical comprehension membership uses exactly its application
matrix candidate at the actual ordered port. Literal beta cast uses
the same candidate for the actual guarded body; it does not allocate
work, prove arbitrary Good, or recover an owner from the object tag. -/
theorem canonical_comp_member_fund (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {s : Nat} {a t : E}
    (sorts : Typed k (visible ρ)) (well : OK k [] (.ap (.abs s a) t) .fm)
    (p : CCell R k C (pos (.ap (.abs s a) t))) (q : CCell R k C (neg (E.plug t 0 a)))
    (held : CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (.ap (.abs s a) t)).2 p)
    (selected : CrossNeg (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2 q) :
    accessible hk (.play p q (.forth rfl (.nil _))) := by
  have semantics := (ScopedSem.beta (M:=crossAlgebra R k hk) (σ:=σ) sorts well).2
  rw [← semantics] at selected
  exact held (.id _) q selected (.forth rfl (.nil _))

def boolAlgebra : Algebra Bool :=
  ⟨false,fun _ _ => false,(fun b => !b),(fun b c => b && c),fun _ _ => false,fun _ _ => false⟩

def sameTagFoil (b : Bool) : ScopedSem.D Bool 1 := (.abs 0 .bot,fun _ => b)

theorem same_tag_is_not_candidate_identity :
    ScopedSem.tag 1 (sameTagFoil false) = ScopedSem.tag 1 (sameTagFoil true) ∧
    (eval boolAlgebra (ScopedSem.free boolAlgebra) ScopedSem.padding (.abs 0 .bot)).1 =
      ⟨1,sameTagFoil false⟩ ∧
    sameTagFoil false ≠ sameTagFoil true := by
  refine ⟨rfl,rfl,?_⟩
  intro eq
  have contradiction := congrArg (fun d : ScopedSem.D Bool 1 => d.2 .zero) eq
  cases contradiction

#print axioms selected_authored_family_fund
#print axioms canonical_comp_member_fund
#print axioms same_tag_is_not_candidate_identity
end StockLazyUnifiedFront.ScopeCredit

