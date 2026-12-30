
import StockLazyUnifiedRigidLaws

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Descent (Stream)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code next revealHead sourceScopes)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (playStep)

abbrev CEnv (R : StockTheoryLeafEnvelope.Root) (k : Nat) (C F : Frame) :=
  StockLazyUnifiedCell.Env (Code R k) k C F

/-- The already reached computation is the hole. This entails exact
actual prefix costs for any tail, including queries; no terminal is
evaluated to recover the binding. -/
def Ingress (n : Nat) (source target : Job) : Prop :=
  ∀ (g : Stream) {result : Data} {marks : List Mark},
    Actual g target result marks → Actual g source result (List.replicate n .tick ++ marks)

theorem Ingress.thenDo {a b c : Job} {n m : Nat} (x : Ingress n a b) (y : Ingress m b c) :
    Ingress (n+m) a c := by
  intro g r marks done
  simpa only [← List.append_assoc,List.replicate_append_replicate] using x g (y g done)

theorem callIngress (body : Aperture.Pure.Oracle.E) (ρ : Env) (arg : Data) :
    Ingress 1 (.invoke (.clos body ρ) arg) (.run body (extend arg ρ)) :=
  by
  intro g result marks h
  exact .beta h

theorem openIngress (ρc ρp : Env) (i a b : Nat) (M : Aperture.Pure.Oracle.E)
    (has : ρc i = .clos (Source.AndIntro.pairBody a b) ρp) :
    Ingress 10 (.run (Source.AndIntro.openBoth i M) ρc)
      (.run M (extend (ρp b) (extend (ρp a) ρc))) := by
  intro g y t tail
  let S : Data := .clos (.lam M) ρc
  let Su : Data := .clos M (extend (ρp a) ρc)
  unfold Source.AndIntro.openBoth
  refine Actual.bind (x:=S) (p:=[.tick]) (q:=List.replicate 8 Mark.tick ++ t) Actual.lam (Actual.call ?_)
  change Actual g (.invoke (ρc i) S) y (List.replicate 7 Mark.tick ++ t)
  rw [has]
  refine Actual.beta ?_
  unfold Source.AndIntro.pairBody
  refine Actual.bind (x:=Su) (p:=List.replicate 3 Mark.tick) (q:=List.replicate 2 Mark.tick++t) ?_ ?_
  · exact Actual.call (.beta Actual.lam)
  · exact Actual.call (.beta tail)

def exactPair {F : Frame} {a b : Form} {l r : Role}
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F)) (ρ : Env) : Data :=
  .clos (Source.AndIntro.pairBody 1 0) (pairFields L R ρ)

def openCapture {F : Frame} {a b : Form} {l r : Role}
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F)) (producer split : Env) : Env :=
  let pair := exactPair L R producer
  let both := pairFields L R producer
  extend (both 0) (extend (both 1) (extend pair split))

/-- Actual current receiver only. The two allocations retain producer
capture, while the saved K uses the distinct split capture. -/
theorem andPairIngress {F D : Frame} {a b : Form} {src l r x y : Role}
    (q : Read F src (neg (.conj a b)))
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F))
    (K : Body (⟨x,pos a⟩::⟨y,pos b⟩::D))
    (ρ σ : Env)
    (owner : ρ q.slot = .clos (Source.AndIntro.openBoth 0 (openedBody K).1) σ) :
    Ingress 18 (.run (andR q L R).1 ρ)
      (.run (openedBody K).1 (openCapture L R ρ σ)) := by
  have one : Ingress 7 (.run (andR q L R).1 ρ) (.invoke (ρ q.slot) (exactPair L R ρ)) :=
    by
      intro g r marks h
      exact andRActual q L R ρ h
  rw [owner] at one
  have two := callIngress (Source.AndIntro.openBoth 0 (openedBody K).1) σ (exactPair L R ρ)
  have three := openIngress (extend (exactPair L R ρ) σ) (pairFields L R ρ) 0 1 0
    (openedBody K).1 rfl
  exact one.thenDo (two.thenDo three)

theorem pairOrderedRead {F D : Frame} {a b : Form} {l r : Role}
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F)) (ρ σ : Env) (i : Nat) :
    openCapture L R ρ σ
        ((swapPush (layout D) (P (V a)) (P (V b)) (Pair (V a) (V b))).slot i) =
      extend (.clos L.1 ρ)
        (extend (.clos (rightBody (a:=a) R).1 (extend (.clos L.1 ρ) ρ)) σ) i := by
  rcases i with _|_|i <;> rfl

theorem twoRealClassSteps {root : StockTheoryLeafEnvelope.Root} {k : Nat} (hk : 1 < k)
    {C F D : Frame} {a b : Form} {l r x y src : Role}
    (u : Code root k F)
    (L : Code root k (⟨l,neg a⟩::F)) (R : Code root k (⟨r,neg b⟩::F))
    (K : Code root k (⟨x,pos a⟩::⟨y,pos b⟩::D))
    (err : Read F src (neg (.conj a b)))
    (known : revealHead hk u = .rule (.andF a b l r err L R))
    (prod : CEnv root k C F) (split : CEnv root k C D)
    (owner : prod.read err = .split K split) :
    let pair := Cell.pair (.clos L prod) (.clos R prod)
    next hk (.exec u prod) = .act (.go (.play pair (.split K split) (.nil (RichGentzen.E.conj a b)))) ∧
    next hk (.play pair (.split K split) (.nil (RichGentzen.E.conj a b))) =
      .act (.go (.exec K (.cons (.clos L prod) (.cons (.clos R prod) split)))) := by
  constructor
  · simp only [next,known,StockLazyUnifiedCommand.exec,owner]
  · rfl

#print axioms openIngress
#print axioms andPairIngress
#print axioms pairOrderedRead
#print axioms twoRealClassSteps
end Aperture.Tier.RigidLazyCompiler
