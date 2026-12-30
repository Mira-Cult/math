import SourceProofTransport.Common.FixedCompReturnedChoiceFunding

namespace Aperture.Tier.FixedCompReturnedChoice.Repeated
open Aperture.Pure.Oracle (E Data Dialogue Eval Has Run initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source.Comprehension
open Aperture.Tier.Source.Tame (Check)

namespace Point

/-- Exact original comp-provider capture and active caller tail are
separate. The term never inspects or changes either old tail. -/
structure Frame where
  packageCapture : OEnv
  callerTail : OEnv
  i : Nat
  payload : Data

def pkg (x : Frame) := Data.clos packBody x.packageCapture
def callEnv (x : Frame) := extend x.payload (extend (.num x.i) x.callerTail)
def cb (x : Frame) := Data.clos (.lam (.lam point)) (callEnv x)
def pEnv (x : Frame) := extend (cb x) x.packageCapture

private theorem bindLeaf {ρ : OEnv} {f b : E} {v : Data} {d : Dialogue}
    (e : Eval (.run f ρ) (.leaf v))
    (k : Eval (.run b (extend v ρ)) d) : Eval (.run (.bind f b) ρ) d := by
  refine Eval.bind (k := fun _ => d) e ?_
  intro y hy
  cases hy
  exact k

theorem original_pack_code :
    packBody = deliver (.lam (Source.Stabilize.step
      (Source.Stabilize.step Source.Stabilize.bottom))) Zero.make (attests .nat) := rfl

def st (x : Frame) : Data :=
  .clos (Source.Stabilize.step (Source.Stabilize.step Source.Stabilize.bottom)) (pEnv x)
def se (x : Frame) : OEnv := extend (st x) (pEnv x)
def gd (x : Frame) : Data := .clos Zero.guardBody (extend (st x) (se x))
def de (x : Frame) : OEnv := extend (gd x) (se x)
def cert (x : Frame) : Data := .clos Source.twins (de x)
def ce' (x : Frame) : OEnv := extend (cert x) (de x)
def partSt (x : Frame) : Data :=
  .clos (.lam point) (extend (st x) (callEnv x))
def partGd (x : Frame) : Data :=
  .clos point (extend (gd x) (extend (st x) (callEnv x)))

def pt (x : Frame) : OEnv :=
  extend (cert x) (extend (gd x) (extend (st x) (callEnv x)))
def twinsEnv (x : Frame) : OEnv := extend (.num x.i) (de x)
def twin (x : Frame) : Data := .clos (.ret 0) (twinsEnv x)
def pair (x : Frame) : Data :=
  .clos (Source.AndIntro.pairBody 0 0) (extend (twin x) (twinsEnv x))
def pairK (x : Frame) : Data := .clos (.lam pointBranch) (extend (pair x) (pt x))
def outK (x : Frame) : Data :=
  .clos pointBranch (extend (twin x) (extend (pair x) (pt x)))
def fields (x : Frame) : OEnv :=
  extend (twin x) (extend (twin x) (extend (pair x) (pt x)))
def observed (x : Frame) : OEnv := extend x.payload (extend x.payload (fields x))

structure Delivered (x : Frame) : Type where
  certCall : Eval (.invoke (cert x) (.num x.i)) (.leaf (pair x))
  selectedOut : Eval (.invoke (pairK x) (twin x)) (.leaf (outK x))
  inCall : Eval (.run (.call 0 6) (fields x)) (.leaf x.payload)
  outCall : Eval (.run (.call 2 0) (extend x.payload (fields x))) (.leaf x.payload)

def authentic (x : Frame) : Delivered x :=
  ⟨.beta (bindLeaf .lam .lam),.beta .lam,.call (.beta .ret),.call (.beta .ret)⟩

/-- The point observer is deliberately parametric over the outcome of the
actual returned proof application, not a branch on n. -/
theorem actual_package (x : Frame) (d : Delivered x) {b : Nat}
    (choice : Eval (.run observeChoice (observed x)) (.leaf (.num b))) :
    Eval (.invoke (pkg x) (cb x)) (.leaf (.num b)) := by
  unfold pkg
  rw [original_pack_code]
  apply Eval.beta
  unfold deliver
  apply bindLeaf (v := st x) .lam
  apply bindLeaf (v := gd x)
  · unfold Zero.make
    exact bindLeaf .lam (.call (.beta .lam))
  apply bindLeaf (v := cert x) .lam
  apply bindLeaf (v := cb x)
    (show Eval (.run (.ret 3) (ce' x)) (.leaf (cb x)) from .ret)
  apply bindLeaf (v := partSt x) (.call (.beta .lam))
  apply bindLeaf (v := partGd x) (.call (.beta .lam))
  apply Eval.call
  apply Eval.beta
  unfold point
  apply bindLeaf (v := pair x) (.call d.certCall)
  apply bindLeaf (v := pairK x) .lam
  apply Eval.call
  apply Eval.beta
  unfold Source.AndIntro.pairBody
  apply bindLeaf (v := outK x) (.call d.selectedOut)
  apply Eval.call
  apply Eval.beta
  unfold pointBranch
  exact bindLeaf d.inCall (bindLeaf d.outCall choice)


def injected (tag : Bool) (base : OEnv) : Data :=
  .clos (.lam (.call (if tag then 0 else 1) 2)) base

def frame (provider tail : OEnv) (i : Nat) (tag : Bool) (v : OEnv) : Frame :=
  ⟨provider,tail,i,injected tag v⟩

theorem observe_injected (provider tail : OEnv) (i : Nat) (tag : Bool) (v : OEnv) :
    Eval (.run observeChoice (observed (frame provider tail i tag v))) (.leaf (.num tag.toNat)) := by
  let x := frame provider tail i tag v
  unfold observeChoice chooseLeft chooseRight
  apply bindLeaf (v := .clos .zero (observed x)) .lam
  cases tag with
  | false =>
    apply bindLeaf
      (v := .clos (.call 1 2) (extend (.clos .zero (observed (frame provider tail i false v))) v))
      (.call (.beta .lam))
    apply bindLeaf Eval.lam
    exact .call (.beta (.call (.beta .zero)))
  | true =>
    apply bindLeaf
      (v := .clos (.call 0 2) (extend (.clos .zero (observed (frame provider tail i true v))) v))
      (.call (.beta .lam))
    apply bindLeaf Eval.lam
    exact .call (.beta (.call (.beta (bindLeaf .zero (.succ rfl)))))

theorem selects_after_In_Out (provider tail : OEnv) (i : Nat) (tag : Bool) (v : OEnv) :
    let x := frame provider tail i tag v
    Eval (.invoke (pkg x) (cb x)) (.leaf (.num tag.toNat)) :=
  actual_package _ (authentic _) (observe_injected provider tail i tag v)

end Point

end Aperture.Tier.FixedCompReturnedChoice.Repeated
