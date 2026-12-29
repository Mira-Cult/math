import SourceProofTransport.Lazy.StockLazyUnifiedCodeInstances
import SourceProofTransport.Lazy.StockLazyUnifiedEigenChain

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible pullNames tag)
open StockScopeReady (Binding lookup mapFrame readMap)

variable {R : Root} {k : Nat} {hk : 1 < k}

structure MountedFresh {F A : Frame} {s old : Nat} {a : E} {r z : Role}
    (o : Mount k F A) (principal : Read F r (neg (E.all s a)))
    (hf : bound (bracket F) ≤ old)
    (P : Code R k (⟨z,neg (E.plug (.p s old) 0 a)⟩::F)) (hk : 1 < k) where
  matrix : E
  new : Nat
  claim : bound (bracket A) ≤ new
  port : Read A r (neg (.all s matrix))
  sameSlot : port.slot = principal.slot
  bodyMount : Mount k (⟨z,neg (E.plug (.p s old) 0 a)⟩::F)
                   (⟨z,neg (E.plug (.p s new) 0 matrix)⟩::A)
  reveal : revealHead hk (o.install (Code.sleeve (.fresh s a old z principal hf) P)) =
    .rule (.fresh s matrix new z port claim (bodyMount.install P))
  typed : OK k [s] a .fm → OK k [s] matrix .fm

/-- The actual Fresh paint uses the actual mapped roof to pick the
binder, preserves the original port, and mounts the same pending
closure body. No code from an external higher-order value is used. -/
noncomputable def mounted_fresh {F A : Frame} {s old : Nat} {a : E} {r z : Role}
    (o : Mount k F A) (principal : Read F r (neg (E.all s a)))
    (hf : bound (bracket F) ≤ old)
    (P : Code R k (⟨z,neg (E.plug (.p s old) 0 a)⟩::F)) : MountedFresh o principal hf P hk := by
  induction o with
  | named => exact ⟨a,old,hf,principal,rfl,.named _,rfl,id⟩
  | @paint B _ A parent ih =>
    let e := ih principal hf P
    let new := bound (bracket (mapFrame B A))
    let E' := Binding.nominal k s e.new new :: B
    have eq : mapFrame E' (⟨z,neg (E.plug (.p s e.new) 0 e.matrix)⟩::A) =
        ⟨z,neg (E.plug (.p s new) 0 (paint (lookup B) e.matrix))⟩::mapFrame B A := by
      change (⟨z,neg (paint (lookup E') (E.plug (.p s e.new) 0 e.matrix))⟩::mapFrame E' A) = _
      have expr : paint (lookup E') (E.plug (.p s e.new) 0 e.matrix) =
          E.plug (.p s new) 0 (paint (lookup B) e.matrix) :=
        StockScopeReady.paintBorn B (Binding.nominal k s e.new new) e.matrix (room e.port.mem e.claim)
      have tail : mapFrame E' A = mapFrame B A :=
        StockScopeReady.map_unchanged (Binding.nominal k s e.new new) B A e.claim
      rw [expr,tail]
    refine ⟨paint (lookup B) e.matrix,new,Nat.le_refl _,readMap B e.port,e.sameSlot,
      eq ▸ Mount.paint E' e.bodyMount,?_,?_⟩
    · change (revealHead hk (parent.install (Code.sleeve (.fresh s a old z principal hf) P))).paint B = _
      rw [e.reveal]
      simp only [Head.paint,Instr.paintHead,Head.rule.injEq]
      have legal (e0 : mapFrame E' (⟨z,neg (E.plug (.p s e.new) 0 e.matrix)⟩::A) =
         ⟨z,neg (E.plug (.p s new) 0 (paint (lookup B) e.matrix))⟩::mapFrame B A) :
         codeTransport e0 (.paint E' (e.bodyMount.install P)) =
           (e0 ▸ Mount.paint E' e.bodyMount).install P :=
        mount_transport e0 (.paint E' e.bodyMount) P
      rw [legal]
    · intro body
      exact RichGentzen.Internal.repaint (e.typed body) (StockScopeReady.lookup_typed B)
  | cast h parent ih =>
    cases h
    let e := ih principal hf P
    refine ⟨e.matrix,e.new,e.claim,e.port,e.sameSlot,e.bodyMount,?_,e.typed⟩
    change (revealHead hk (parent.install (Code.sleeve (.fresh s a old z principal hf) P))).cast rfl = _
    rw [e.reveal]
    rfl

/-- Same-origin specialization of the actual mounted Fresh closure:
the new slot tests the full authored renamed object and all others
stay in their existing physical capture. No function from a merely
same-tag packet enters the premise. -/
theorem mounted_code_fresh_body {F A C : Frame} {s old : Nat} {a : E} {r z : Role}
    (o : Mount k F A) (principal : Read F r (neg (E.all s a))) (hf : bound (bracket F) ≤ old)
    (P : Code R k (⟨z,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C A) (world : OccurrenceEnv hk g)
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (aOK : OK k [s] a .fm)
    (owns : let f := mounted_fresh (hk:=hk) o principal hf P
      Included (selectedAlls (hk:=hk) (codeInstances (hk:=hk) ρ σ s f.matrix))
        (world.read f.port).candidate)
    (child : let f := mounted_fresh (hk:=hk) o principal hf P
      ∀ {D : Frame} (w : Future C D) {t : E} (ht : t.kind k [] = some (.obj s))
        (q : CCell R k D (neg (E.plug t 0 f.matrix))),
        let X := (eval (crossAlgebra R k hk)
          (pullNames (crossAlgebra R k hk) ρ [Binding.actual f.new t ht]) σ
          (E.plug (.p s f.new) 0 f.matrix)).2
        ∀ v : Occurrence q hk, v.candidate = X →
          OccurrenceEnv hk (.cons (r:=⟨z,neg (E.plug t 0 f.matrix)⟩) q (w.env g)) →
          let scope := actualSpecializationMount f.bodyMount f.claim (room f.port.mem f.claim) ht
          accessible hk (.exec (scope.install P) (.cons q (w.env g)))) :
    accessible hk (.exec (o.install (Code.sleeve (.fresh s a old z principal hf) P)) g) := by
  let f := mounted_fresh (hk:=hk) o principal hf P
  apply world_code_fresh ρ σ sorts (f.typed aOK) _ f.port f.claim _ g world f.reveal owns
  intro D w t ht q valid
  rw [actualSpecializationMount_install]
  exact child w ht q ⟨_,valid⟩ rfl (.cons ⟨_,valid⟩ (world.future w))

#print axioms mounted_fresh
#print axioms mounted_code_fresh_body
end StockLazyUnifiedFront.ScopeCredit

