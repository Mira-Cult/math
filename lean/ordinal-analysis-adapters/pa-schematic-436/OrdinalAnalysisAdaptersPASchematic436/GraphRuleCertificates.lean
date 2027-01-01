import L2Logic.PAReplay.PAGraphReplay
import L2Logic.PRGraphCompose
import L2Logic.PRGraphSuccessor
import PALogic.NumericCheck.PACertificateRaw
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

-- Replay the actual source proofs in the PA-only calculus, with its
-- existing kernel-enforced exclusion of comprehension.
pa_replay L2Logic.ACA0.Context.graphCompIntro
pa_replay L2Logic.ACA0.Context.graphRecZeroIntro
pa_replay L2Logic.ACA0.Context.graphRecSuccIntro
pa_replay L2Logic.ACA0.Context.conjListElim
pa_replay L2Logic.ACA0.Context.introImp
pa_replay L2Logic.ACA0.Context.hyp

namespace PALogic.PRRepresentation
open PALogic.Spec.PA Aperture.Bridge L2Logic.PAOnly L2Logic.L2
open PALogic.Spec.TraceEncoding
open PAProofReplay.L2Logic.ACA0.Context

def graphCompBody {m n:Nat}(f:PR n)(gs:Fin n→PR m):PALogic.Spec.PA.Form :=
  let ts:Fin m→Term:=fun i=>.var i.val
  let zs:Fin n→Term:=fun j=>.var (m+j.val)
  let out:Term:=.var (m+n)
  .imp (conjList (List.ofFn fun j=>compile (gs j) ts (zs j)))
    (.imp (compile f zs out) (compile (.comp f gs) ts out))

def graphZeroBody {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Form :=
  let ts:Fin m→Term:=fun i=>.var i.val
  let out:Term:=.var m
  .imp (compile b ts out) (compile (.recN b s) (Fin.cases .zero ts) out)

def graphSuccBody {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Form :=
  let ts:Fin m→Term:=fun i=>.var i.val
  let n:Term:=.var m
  let u:Term:=.var (m+1)
  let out:Term:=.var (m+2)
  .imp (compile (.recN b s) (Fin.cases n ts) u)
    (.imp (compile s (Fin.cases u (Fin.cases n ts)) out)
      (compile (.recN b s) (Fin.cases (.succ n) ts) out))

theorem graphCompBodyDerives {m n:Nat}(f:PR n)(gs:Fin n→PR m):PALogic.Spec.PA.Derives (graphCompBody f gs) := by
  let ts:Fin m→Term:=fun i=>.var i.val
  let zs:Fin n→Term:=fun j=>.var (m+j.val)
  let out:Term:=.var (m+n)
  let p:=ofPA (conjList (List.ofFn fun j=>compile (gs j) ts (zs j)))
  let q:=ofPA (compile f zs out)
  let r:=ofPA (compile (.comp f gs) ts out)
  have h:D (fun _=>False) [] (.imp p (.imp q r)) := by
    apply PAProofReplay.L2Logic.ACA0.Context.introImp
    apply PAProofReplay.L2Logic.ACA0.Context.introImp
    apply PAProofReplay.L2Logic.ACA0.Context.graphCompIntro f gs ts zs out
    · intro j
      exact PAProofReplay.L2Logic.ACA0.Context.conjListElim (ps:=List.ofFn (fun j=>compile (gs j) ts (zs j)))
        (PAProofReplay.L2Logic.ACA0.Context.hyp (by simp [p])) _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    · exact PAProofReplay.L2Logic.ACA0.Context.hyp (by simp [q,L2Logic.ACA0.Context.graph])
  have e:=h (fun _ h=>False.elim h)
  change PALogic.Spec.PA.Derives (.imp (erase p) (.imp (erase q) (erase r))) at e
  simpa only [p,q,r,eraseOfPA,graphCompBody,ts,zs,out] using e

theorem graphZeroBodyDerives {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Derives (graphZeroBody b s) := by
  let ts:Fin m→Term:=fun i=>.var i.val
  let out:Term:=.var m
  let p:=ofPA (compile b ts out)
  let r:=ofPA (compile (.recN b s) (Fin.cases .zero ts) out)
  have h:D (fun _=>False) [] (.imp p r) := by
    apply PAProofReplay.L2Logic.ACA0.Context.introImp
    exact PAProofReplay.L2Logic.ACA0.Context.graphRecZeroIntro b s ts out (PAProofReplay.L2Logic.ACA0.Context.hyp (by simp [p,L2Logic.ACA0.Context.graph]))
  have e:=h (fun _ h=>False.elim h)
  change PALogic.Spec.PA.Derives (.imp (erase p) (erase r)) at e
  simpa only [p,r,eraseOfPA,graphZeroBody,ts,out] using e

theorem graphSuccBodyDerives {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Derives (graphSuccBody b s) := by
  let ts:Fin m→Term:=fun i=>.var i.val
  let n:Term:=.var m
  let u:Term:=.var (m+1)
  let out:Term:=.var (m+2)
  let p:=ofPA (compile (.recN b s) (Fin.cases n ts) u)
  let q:=ofPA (compile s (Fin.cases u (Fin.cases n ts)) out)
  let r:=ofPA (compile (.recN b s) (Fin.cases (.succ n) ts) out)
  have h:D (fun _=>False) [] (.imp p (.imp q r)) := by
    apply PAProofReplay.L2Logic.ACA0.Context.introImp
    apply PAProofReplay.L2Logic.ACA0.Context.introImp
    exact PAProofReplay.L2Logic.ACA0.Context.graphRecSuccIntro b s ts n u out
      (PAProofReplay.L2Logic.ACA0.Context.hyp (by simp [p,L2Logic.ACA0.Context.graph]))
      (PAProofReplay.L2Logic.ACA0.Context.hyp (by simp [q,L2Logic.ACA0.Context.graph]))
  have e:=h (fun _ h=>False.elim h)
  change PALogic.Spec.PA.Derives (.imp (erase p) (.imp (erase q) (erase r))) at e
  simpa only [p,q,r,eraseOfPA,graphSuccBody,ts,n,u,out] using e

def graphClose (n:Nat)(p:PALogic.Spec.PA.Form):PALogic.Spec.PA.Form := (List.range n).foldr PALogic.Spec.PA.Form.all p

theorem graphCloseDerives (n:Nat)(p:PALogic.Spec.PA.Form)(hp:PALogic.Spec.PA.Derives p):
    PALogic.Spec.PA.Derives (graphClose n p) := by
  unfold graphClose
  generalize List.range n=xs
  induction xs with
  | nil=>exact hp
  | cons x xs ih=>exact .gen x ih

def graphCompLaw {m n:Nat}(f:PR n)(gs:Fin n→PR m):PALogic.Spec.PA.Form :=
  graphClose (m+n+1) (graphCompBody f gs)
def graphZeroLaw {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Form := graphClose (m+1) (graphZeroBody b s)
def graphSuccLaw {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Form := graphClose (m+3) (graphSuccBody b s)

theorem graphCompLawDerives {m n:Nat}(f:PR n)(gs:Fin n→PR m):PALogic.Spec.PA.Derives (graphCompLaw f gs) :=
  graphCloseDerives _ _ (graphCompBodyDerives f gs)
theorem graphZeroLawDerives {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Derives (graphZeroLaw b s) :=
  graphCloseDerives _ _ (graphZeroBodyDerives b s)
theorem graphSuccLawDerives {m:Nat}(b:PR m)(s:PR (m+2)):PALogic.Spec.PA.Derives (graphSuccLaw b s) :=
  graphCloseDerives _ _ (graphSuccBodyDerives b s)
#print axioms graphCompLawDerives
#print axioms graphZeroLawDerives
#print axioms graphSuccLawDerives
end PALogic.PRRepresentation
