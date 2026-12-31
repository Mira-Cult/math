import NativeQueryComputability.SourceExchangeCompiler
import NativeQueryComputability.SourceExchangePlanGood
/-! Actual source transport leaf, with no replacement proof predicate. -/
namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment NativeQuery.SourceExchangeEvents
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents NativeQuery.SourceNumberEvents
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceStabilityEvents
open NativeQuery.FrameAddressMachine (History Represents)
open Aperture.Graded.PrimitiveDescent.Walk (form)
open NativeQuery.SourcePortMachine

def transportEvents (t : SortTy) (n i j : Nat) (h : History) (f x k : Nat) : Events :=
  let p:=(compilePlan (forSetEnv t i j) n).1
  bindE p.2.2 G (emitCode (h,f,x) p.1) (callE (k+1) 0)

theorem transportExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (i j : Nat) (allow : c.allows (.set t)=true)
    (hi : i<c.depth (.set t)) (hj : j<c.depth (.set t))
    (ha : a.wf (c.push (.set t))=true)
    (l : Ls Δ [equation t i j,act (interpret (forSetEnv t i j).1) a])
    (k : Rs Δ [act (interpret (forSetEnv t i j).2) a]) :
    transportEvents t (form a) i j h l.top l.tail.top k.top =
      emitProof (proof (Exchange.change (forSetExact t allow i j hi hj) a ha).1) Δ l k := by
  let env:=forSetEnv t i j
  let p:=changeP env a
  have m := (changeMatches (forSetExact t allow i j hi hj) env rfl rfl a ha).1
  unfold transportEvents
  rw [compilePlanExact]
  change bindE (quote p.1).2.2 G (emitCode (h,l.top,l.tail.top) (quote p.1).1) (callE (k.top+1) 0)=_
  rw [quoteTypes,emitCodeExact _ (changeGood env a).1,m.target,
    m.events Δ h R l.top l.tail.top l.typed l.tail.typed]
  rw [proofExact]
  rfl

theorem proofCastEvents {c : Ctx} {a b a' b' e : Fm}
    (q : Proof c [e,a] [b]) (al : a=a') (ar : b=b') (Δ : Frame c)
    (l : Ls Δ [e,a']) (k : Rs Δ [b']) (F : List Nat→List Nat→Events)
    (hq : ∀ (u : Ls Δ [e,a]) (v : Rs Δ [b]), emitProof q Δ u v=F (addresses u) (addresses v))
    (h₁ : Proof c [e,a] [b']=Proof c [e,a] [b])
    (h₂ : Proof c [e,a'] [b']=Proof c [e,a] [b']) :
    emitProof (h₂.mpr (h₁.mpr q)) Δ l k=F (addresses l) (addresses k) := by
  subst a';subst b'
  exact hq l k

theorem setLeafExact {c : Ctx} {h : History} {Δ : Frame c} (R : Represents h Δ)
    (t : SortTy) (a : Fm) (i j : Nat)
    (hw : (c.allows (.set t) && (Tm.setVar t i).has c (.set t) &&
        (Tm.setVar t j).has c (.set t) && a.wf (c.push (.set t)))=true)
    (l : Ls Δ [equation t i j,a.subst (.set t) 0 (.setVar t i)])
    (k : Rs Δ [a.subst (.set t) 0 (.setVar t j)]) :
    transportEvents t (form a) i j h l.top l.tail.top k.top =
      emitProof (Exchange.set c t (.setVar t i) (.setVar t j) a hw) Δ l k := by
  symm
  obtain ⟨m,ha⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨n,hy⟩ := Bool.and_eq_true_iff.mp m
  obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp n
  have hi : i<c.depth (.set t) := by
    have hh : c.allows (.set t)=true ∧ i<c.depth (.set t) := by simpa [Tm.has,Tm.wf,Tm.ty] using hx
    exact hh.2
  have hj : j<c.depth (.set t) := by
    have hh : c.allows (.set t)=true ∧ j<c.depth (.set t) := by simpa [Tm.has,Tm.wf,Tm.ty] using hy
    exact hh.2
  let q := proof (Exchange.change (forSetExact t allow i j hi hj) a ha).1
  have al : act (interpret (forSetEnv t i j).1) a=a.subst (.set t) 0 (.setVar t i) := (plugged t a 0 i).symm
  have ar : act (interpret (forSetEnv t i j).2) a=a.subst (.set t) 0 (.setVar t j) := (plugged t a 0 j).symm
  let F : List Nat→List Nat→Events := fun u v=>transportEvents t (form a) i j h (u.headD 0) (u.tail.headD 0) (v.headD 0)
  have hq (u : Ls Δ [equation t i j,act (interpret (forSetEnv t i j).1) a])
    (v : Rs Δ [act (interpret (forSetEnv t i j).2) a]) :
    emitProof q Δ u v=F (addresses u) (addresses v) := by
    rw [←transportExact R t a i j allow hi hj ha u v]
    simp [F,topExact]
  have hclone := proofCastEvents q al ar Δ l k F hq
    (congrArg (fun b=>Proof c [equation t i j,act (interpret (forSetEnv t i j).1) a] [b]) ar.symm)
    (congrArg (fun b=>Proof c [equation t i j,b] [a.subst (.set t) 0 (.setVar t j)]) al.symm)
  simp only [F,topExact,List.headD_cons,List.tail_cons] at hclone
  -- Both transports are the original equality proof's transports.
  unfold Exchange.set
  dsimp only
  exact hclone
#print axioms setLeafExact
end NativeQuery.SourceExchangePlanCode
