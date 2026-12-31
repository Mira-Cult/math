import OriginalSeedRecoder.Arithmetic.PRARecode
import OriginalSeedRecoder.Arithmetic.PRAMove
import OriginalSeedRecoder.Arithmetic.PRAPublic

/-! The parameterized width register and original literal fixed-width
recognizer agree in arbitrary PRA models at every externally fixed
width. This is a checked numerical simulation, not a host truth
equivalence. -/
namespace Aperture.PRA.FixedWidth
open Bridge Code Exec Graded
variable {M : Type} [Ops M] [Model M]

@[pra_exec] theorem fixedProtectE (d : Nat) (f : E) (s : Fin 1→M) :
    eval (Graded.Code.protect d f) s=Exec.protect (lit d) (eval f s) := by
  unfold Graded.Code.protect Exec.protect
  simp only [pra_exec,pra_eval]

theorem fixedMoveSlot (d : Nat) (x : M) :
    at1 (Graded.Code.moveSlot d) x=Pool.transfer (lit d) x := by
  unfold at1 Graded.Code.moveSlot Pool.transfer
  simp only [pra_exec,pra_eval,lit]

theorem reverseAt (d : Nat) (v w : M) :
    at1 (revStep (Graded.Code.moveSlot d)) (pairN v w) =
      pairN (tail v) (consN (Pool.transfer (lit d) (head v)) w) := by
  unfold at1 revStep
  simp only [pra_eval,fstPair,sndPair]
  rw [fixedMoveSlot]
  rfl

theorem dragMany (d : Nat) (n q : M) :
    run Wide.drag n (pairN (lit d) q)=
      pairN (lit d) (run (revStep (Graded.Code.moveSlot d)) n q) := by
  refine Model.induction (fun i =>
    run Wide.drag i (pairN (lit d) q)=
      pairN (lit d) (run (revStep (Graded.Code.moveSlot d)) i q))
    (by pra_matrix) ?_ ?_ n
  · rw [runZ,runZ]
  · intro i ih
    rw [runS,ih,runS]
    let x := run (revStep (Graded.Code.moveSlot d)) i q
    change at1 Wide.drag (pairN (lit d) x)=pairN (lit d) (at1 (revStep (Graded.Code.moveSlot d)) x)
    rw [←Specialize.decode x,Pool.dragOne,reverseAt]

@[pra_exec] theorem fixedMovePoolE (d : Nat) (l : E) (s : Fin 1→M) :
    eval (Graded.Code.movePool d l) s=Exec.movePool (lit d) (eval l s) := by
  unfold Graded.Code.movePool Exec.movePool
  simp only [pra_eval,left,right]
  change pairN (F (eval l s)) (at2 (mapCode (Graded.Code.moveSlot d)) (F (eval l s)) (G (eval l s))) = _
  rw [dragMany,sndPair]
  unfold at2 mapCode
  simp only [pra_eval]
  unfold revMap at *
  simp only [pra_eval,lit]
  unfold at2
  simp only [pra_eval]

@[pra_exec] theorem fixedBuildE (d : Nat) (x k a p l : E) (s : Fin 1 → M) :
    eval (Graded.Code.buildCode d x k a p l) s = build (lit d) (eval x s) (eval k s) (eval a s) (eval p s) (eval l s) := by
  unfold Graded.Code.buildCode build
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedArrowCallE (d : Nat) (x k data : E) (s : Fin 1 → M) :
    eval (Graded.Code.arrowCall d x k data) s = arrowCall (lit d) (eval x s) (eval k s) (eval data s) := by
  unfold Graded.Code.arrowCall arrowCall
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedCallE (d : Nat) (x k f : E) (s : Fin 1 → M) :
    eval (Graded.Code.callCode d x k f) s = call (lit d) (eval x s) (eval k s) (eval f s) := by
  unfold Graded.Code.callCode call
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedOpeningE (d : Nat) (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.openingCode d x k) s = opening (lit d) (eval x s) (eval k s) := by
  unfold Graded.Code.openingCode opening
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedObserveE (d : Nat) (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.observeCode d x k) s = observe (lit d) (eval x s) (eval k s) := by
  unfold Graded.Code.observeCode observe
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedSendE (d : Nat) (c x k z : E) (s : Fin 1 → M) :
    eval (Graded.Code.send d c x k z) s = send (lit d) (eval c s) (eval x s) (eval k s) (eval z s) := by
  unfold Graded.Code.send send
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedKeepE (d : Nat) (c z k u : E) (s : Fin 1 → M) :
    eval (Graded.Code.keepPayload d c z k u) s = keep (lit d) (eval c s) (eval z s) (eval k s) (eval u s) := by
  unfold Graded.Code.keepPayload keep
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedReceiveE (d : Nat) (c x k z : E) (s : Fin 1 → M) :
    eval (Graded.Code.receive d c x k z) s = receive (lit d) (eval c s) (eval x s) (eval k s) (eval z s) := by
  unfold Graded.Code.receive receive
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedHitE (d : Nat) (c x k z r : E) (s : Fin 1 → M) :
    eval (Graded.Code.hitCode d c x k z r) s = Exec.hit (lit d) (eval c s) (eval x s) (eval k s) (eval z s) (eval r s) := by
  unfold Graded.Code.hitCode Exec.hit
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedLaunchE (d : Nat) (x k a : E) (s : Fin 1 → M) :
    eval (Graded.Code.launchCode d x k a) s = launch (lit d) (eval x s) (eval k s) (eval a s) := by
  unfold Graded.Code.launchCode launch
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedSecondE (d : Nat) (x k u : E) (s : Fin 1 → M) :
    eval (Graded.Code.continueCode d x k u) s = Exec.second (lit d) (eval x s) (eval k s) (eval u s) := by
  unfold Graded.Code.continueCode Exec.second
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedUnpackE (d : Nat) (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.openCode d x k) s = unpack (lit d) (eval x s) (eval k s) := by
  unfold Graded.Code.openCode unpack
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedLoopE (d : Nat) (x k u : E) (s : Fin 1 → M) :
    eval (Graded.Code.loopCode d x k u) s = Exec.loop (lit d) (eval x s) (eval k s) (eval u s) := by
  unfold Graded.Code.loopCode Exec.loop
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedAskE (d : Nat) (k f a : E) (s : Fin 1 → M) :
    eval (Graded.Code.askCode d k f a) s = ask (lit d) (eval k s) (eval f s) (eval a s) := by
  unfold Graded.Code.askCode ask
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedWireE (g d : Nat) (x k w z r a : E) (s : Fin 1 → M) :
    eval (Graded.Code.wireCode g d x k w z r a) s = wire (lit g) (lit d) (eval x s) (eval k s) (eval w s) (eval z s) (eval r s) (eval a s) := by
  unfold Graded.Code.wireCode wire
  simp only [pra_exec,pra_eval] <;> rfl

@[pra_exec] theorem fixedDispatchE (g d : Nat) (x k op a : E) (s : Fin 1 → M) :
    eval (Graded.Code.dispatch g d x k op a) s = dispatch (lit g) (lit d) (eval x s) (eval k s) (eval op s) (eval a s) := by
  unfold Graded.Code.dispatch dispatch
  simp only [pra_exec,pra_eval] <;> rfl

theorem machines (g d : Nat) (q a : M) :
    at1 (Wide.machine g) (pairN (pairN (lit d) q) a)=
      at1 (Graded.Code.machine g d) (pairN q a) := by
  unfold at1 Wide.machine Graded.Code.machine
  simp only [Specialize.staticDispatch,pra_exec,pra_eval]

def mark (d t : M) := cond t Z (S (pairN d (P t)))
def inject (d s : M) := pairN (F s) (mark d (G s))

theorem markZ (d : M) : mark d Z=Z := by rw [mark,condZ]
theorem markS (d q : M) : mark d (S q)=S (pairN d q) := by rw [mark,condS,predS]
theorem injectPair (d w t : M) : inject d (pairN w t)=pairN w (mark d t) := by
  rw [inject,fstPair,sndPair]

theorem kernels (g d : Nat) (q a : M) :
    at2 (Wide.kernel g) (pairN (lit d) q) a=
      mark (lit d) (at2 (Graded.Code.transitionCode g d) q a) := by
  unfold at2 Wide.kernel Graded.Code.transitionCode
  rw [oneE,pairE,Equations.proj,Equations.proj,oneE,pairE,Equations.proj,Equations.proj]
  unfold at1 Wide.carry
  rw [chooseE]
  simp only [pra_eval]
  have h := machines g d q a
  unfold at1 at h
  rw [h]
  simp only [left,pra_eval]
  rfl

theorem advancePair (g d : Nat) (w t : M) :
    at1 (advance (Wide.kernel g)) (pairN w (mark (lit d) t))=
      inject (lit d) (at1 (advance (Graded.Code.transitionCode g d)) (pairN w t)) := by
  rcases Specialize.split w with rfl|⟨a,v,rfl⟩
  · rw [advanceStop,advanceStop,injectPair]
  rcases casesZS t with rfl|⟨s,rfl⟩
  · rw [markZ,Specialize.inactive,Specialize.inactive,injectPair,markZ]
  rw [markS,advanceLive,advanceLive,injectPair,kernels]

theorem commute (g d : Nat) (s : M) :
    at1 (advance (Wide.kernel g)) (inject (lit d) s)=
      inject (lit d) (at1 (advance (Graded.Code.transitionCode g d)) s) := by
  rw [←Specialize.decode s,injectPair,advancePair]

theorem inspect (d s : M) : at1 liveTest (inject d s)=at1 liveTest s := by
  unfold at1 liveTest inject
  simp only [pra_eval]
  rcases casesZS (G s) with e|⟨i,e⟩
  · rw [e,markZ,condZ]
  · rw [e,markS,condS,condS]

theorem recode (g d : Nat) (n s : M) :
    run (advance (Wide.kernel g)) n (inject (lit d) s)=
      inject (lit d) (run (advance (Graded.Code.transitionCode g d)) n s) := by
  refine Model.induction (fun i=>
    run (advance (Wide.kernel g)) i (inject (lit d) s)=
      inject (lit d) (run (advance (Graded.Code.transitionCode g d)) i s))
    (by pra_matrix) ?_ ?_ n
  · rw [runZ,runZ]
  · intro i ih;rw [runS,ih,commute,runS]

theorem sameValid (g d : Nat) (w : M) :
    at1 (Wide.legalCode g) (consN (lit d) w)=
      at1 (Graded.Code.legalCode g d) w := by
  rw [Specialize.fixedCheck]
  unfold at1 Graded.Code.legalCode
  simp only [pra_eval]
  rw [← inspect (lit d),← recode g d,injectPair]
  rw [show (lit (Graded.Code.initial+1):M)=S (lit Graded.Code.initial) from rfl,markS]
  rfl

#print axioms sameValid
end Aperture.PRA.FixedWidth
