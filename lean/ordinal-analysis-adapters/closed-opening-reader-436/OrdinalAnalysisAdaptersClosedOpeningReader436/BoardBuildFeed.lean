import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBuildOpening
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def feedRaw (A D : Form) (f x : Term) : Term :=
  rawLet f (rawTick (rawLet x.weaken (.app (.app (padRaw (.arr D A)) (.var 1)) (.var 0))))

theorem feedTermRaw {Γ : List Ty} (A D : Form) (z : Nat) (ha : A.fits z) (hd : D.fits z)
    (f : Checked Γ (valueType (.arr D A))) (x : Checked Γ (valueType D)) :
    (feedTerm A D z ha hd f x).term=feedRaw A D f.term x.term := by
  simp [feedTerm,feedRaw,Checked.app,Checked.lam,Checked.appendEnv,Checked.var,Checked.top,
    Checked.tick,Checked.letIn,Checked.weaken,Checked.draw,rawTick,rawLet,padRawExact]

theorem feedChild {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) (D : Form) (hd : (q.child D).valid m d)
    (ha : (q.child (.arr D q.goal)).valid m d) (pos : 0<q.fuel)
    (Q : SlotBank) (stable : ∀ i,Stable (Q i)) (xs : List Cell) (e : List Value)
    (hp : EnvPool m d op q Q xs e) (x : Cell) :
    LocalSim m d op (Related m d op q.goal q.depth Q)
      (.run x [.build (q.child (.arr D q.goal)) xs,.second (q.child D) xs])
      (.eval (feedBranch h rec D).term e .done) := by
  let fterm := (rec (q.child (.arr D q.goal)) ha).term
  let xterm := (rec (q.child D) hd).term
  have hraw : (feedBranch h rec D).term=feedRaw q.goal D fterm xterm := by
    unfold feedBranch
    rw [dite_eq_left hd,dite_eq_left ha]
    erw [feedTermRaw]
  rw [hraw]
  have hfirst := sound (q.child (.arr D q.goal)) ha (by simp [Plan.child]; omega) Q stable xs e hp x
  change LocalSim m d op (Related m d op (.arr D q.goal) q.depth Q) (.run x [.build (q.child (.arr D q.goal)) xs]) (.eval fterm e .done) at hfirst
  change LocalSim m d op _ (appendPhysical (.run x [.build (q.child (.arr D q.goal)) xs]) [.second (q.child D) xs])
    (.eval (rawLet fterm _) e .done)
  apply localLet (by simp [localState,localOp]) hfirst
  intro f v hv
  apply localPay (relatedStable m d op q.goal q.depth Q stable)
  intro a ha'
  have hsecond := sound (q.child D) hd (by simp [Plan.child]; omega) Q stable xs e hp f
  have hs : LocalSim m d op (Related m d op D q.depth Q) (.run f [.build (q.child D) xs]) (.eval xterm.weaken (v::e) .done) :=
    hsecond.transport (.eval Nat.succ (EnvMatch.weaken _ _) .done) (relatedStable m d op D q.depth Q stable)
  change LocalSim m d op _ (appendPhysical (.run f [.build (q.child D) xs]) [.call (wrap d f)])
    (.eval (rawLet xterm.weaken _) (v::e) .done)
  apply localLet (by simp [localState,localOp]) hs
  intro y w hy
  let ep := w::v::e
  have hw := relatedWrap (A:=.arr D q.goal) (z:=q.depth) (validFits ha) stable hv ep
  have hcall := hw y w hy
  have hstart := padFunctionStart op (.arr D q.goal) (.var 0) ep 1 v rfl
  have hend : QuietPath op (.eval (.var 0) ep (.fn (padValue (.arr D q.goal) ep v) .done))
    (.call (padValue (.arr D q.goal) ep v) w .done) := .step rfl (.step rfl (.refl _))
  exact LocalSim.quiet (hstart.trans hend) hcall

#print axioms feedChild
end Aperture.Graded.Port.DirectReader
