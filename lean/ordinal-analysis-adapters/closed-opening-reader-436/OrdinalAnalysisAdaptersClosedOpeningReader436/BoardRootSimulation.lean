import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBuildCompiler
import ParameterFreeReaders.Fundamental
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

def baseSlots : SlotBank := fun _ _ _=>True

theorem baseStable : ∀ i,Stable (baseSlots i) := fun _=>stableTrivial

theorem initialArgsSound (m d : Nat) (op : ParameterFreeReaders.Op) (p : Nat) :
    ∃ vs,EnvPool m d op (Plan.initial p) baseSlots [wrap d .dot] vs ∧
      ArgsQuiet op [] (.cons portGround (.cons portRequest .nil) : Args [] (context (Plan.initial p))) vs := by
  let gv := padValue .out [] (.lam (.num 0) [])
  let fv := padValue Form.request [] (.lam (bodyRaw portRequestRaw) [])
  have hg := relatedWrap (z:=0) (by decide) baseStable (relatedRawGround m d op baseSlots []) []
  have hf := relatedWrap (A:=Form.request) (z:=0) (by decide) baseStable (relatedRawPort m d op baseSlots baseStable []) []
  have hq : QuietPath op (.eval portGround.term [] .done) (.ret gv .done) := by
    change QuietPath op (.eval (.app (pad .out 0 (by decide)).term (.lam (.num 0))) [] .done) _
    rw [padRawExact]
    exact padLambdaInvoke .out (.num 0) []
  have hq' : QuietPath op (.eval portRequest.term [] .done) (.ret fv .done) := by
    change QuietPath op (.eval (.app (pad Form.request 0 (by decide)).term rawPortRequest.term) [] .done) _
    rw [padRawExact,portRequestExact]
    exact padLambdaInvoke Form.request (bodyRaw portRequestRaw) []
  exact ⟨[gv,fv],⟨[gv,fv],[],rfl,.port hg hf .nil,rfl⟩,.cons hq (.cons hq' .nil)⟩

theorem launchBranchValid (m d : Nat) (op : ParameterFreeReaders.Op) (p : Nat) (h : p≤d) :
    LocalEndSim m d op (.run .dot [.build (Plan.initial p) [wrap d .dot],.observe])
      (.eval (launchBranchDir m d p).term [] .done) := by
  obtain ⟨vs,hp,hargs⟩:=initialArgsSound m d op p
  let hv := initialValid m d p h
  have hs := compileDirSound m d op (p+1) (Plan.initial p) hv (by simp [Plan.initial])
    baseSlots baseStable [wrap d .dot] vs hp .dot
  let args : Args [] (context (Plan.initial p)) := .cons portGround (.cons portRequest .nil)
  have hlocal := invokeLocal (compileDir m d (p+1) (Plan.initial p) hv) (contextPF hv)
    args vs hargs (relatedStable m d op .out 0 baseSlots baseStable) hs
  have hobs (x : Cell) (v : Value) (hr : Related m d op .out 0 baseSlots x v) :
      LocalEndSim m d op (.run x [.observe]) (.eval observerRaw [v] .done) :=
    relatedObserve m d op baseSlots x v hr
  unfold launchBranchDir
  rw [dite_eq_left h]
  change LocalEndSim m d op (appendPhysical (.run .dot [.build (Plan.initial p) [wrap d .dot]]) [.observe])
    (.eval (rawLet (invoke (compileDir m d (p+1) (Plan.initial p) hv) (contextPF hv) args).term observerRaw) [] .done)
  exact terminalLet (by simp [localState,localOp]) hlocal _ hobs

theorem invalidLaunchBuild (m d p a : Nat) (h : d<p) :
    step (board m d) .dot [.observe] a (.build (Plan.initial p) [wrap d .dot])=.blocked := by
  have hv : (Plan.initial p).valid m d=false := by simp [Plan.initial,Plan.valid,Nat.not_le.mpr h]
  have hn : (Plan.initial p).build m d 1 a=none := by simp [Plan.build,Plan.enabled,hv]
  simp [step,board,hn,pick]

theorem Sim.discard {R : Cell→Value→Prop} {p : ReturnTree Cell} {q : ReturnTree Value}
    (h : Sim R p q) : Sim (fun _ _=>True) (terminalize p) q := by
  induction p generalizing q with
  | leaf oa => cases oa <;> trivial
  | node xs ih =>
    intro i
    obtain ⟨t,ht,hs⟩:=h i
    exact ⟨t,ht,ih i hs⟩

theorem launchInvalid (m d : Nat) (op : ParameterFreeReaders.Op) (p : Nat) (h : d<p) :
    LocalEndSim m d op (.run .dot [.build (Plan.initial p) [wrap d .dot],.observe])
      (.eval (rawTick (.num 0)) [] .done) := by
  intro hp hc
  apply Sim.discard
  exact localPay (R:=fun _ _=>True) stableTrivial .dot [.observe] (.build (Plan.initial p) [wrap d .dot])
    (.num 0) [] (fun a _=>by rw [invalidLaunchBuild m d p a h]; exact localBlocked) hp hc

theorem launchMenuBranch (m d : Nat) (op : ParameterFreeReaders.Op) (p : Nat) :
    LocalEndSim m d op (.run .dot [.build (Plan.initial p) [wrap d .dot],.observe])
      (.eval ((((List.range (d+1)).map (launchBranchDir m d))[min p (d+1)]?).getD (tick (num 0))).term [] .done) := by
  by_cases h : p≤d
  · have hl : p<d+1 := by omega
    have he : min p (d+1)=p := Nat.min_eq_left (by omega)
    rw [he]
    simp [hl]
    exact launchBranchValid m d op p h
  · have hh : d<p := by omega
    have he : min p (d+1)=d+1 := Nat.min_eq_right (by omega)
    rw [he]
    have eq : ((List.range (d+1)).map (launchBranchDir m d))[d+1]?=none := List.getElem?_eq_none (by simp)
    rw [eq]
    exact launchInvalid m d op p hh

theorem chooseMenuBranchAcc {Γ : List Ty} {A : Ty} (xs : List (Checked Γ A)) (fallback : Checked Γ A)
    (op : ParameterFreeReaders.Op) (e : List Value)
    (h : Acc (Step op) (.eval (chooseMenu xs fallback).term e .done)) (n : Nat) :
    Acc (Step op) (.eval (xs[n]?.getD fallback).term e .done) := by
  let ts := xs.map (fun x=>x.weaken .nat)
  let f := fallback.weaken .nat
  let body := (selectList (top trivial) ts f).term
  have ha : Acc (Step op) (.eval body (.num n::e) .done) :=
    (((((h.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta
  have hn : QuietPath op (.eval (.var 0) (.num n::e) .done) (.ret (.num n) .done) := .step rfl (.refl _)
  obtain ⟨c,hsel,hm⟩:=selectRawSelect hn (ts.map Checked.term) f.term
  have hbody : body=selectRaw (.var 0) (ts.map Checked.term) f.term := selectRawExact _ _ _
  rw [←hbody] at hsel
  have eq : ((ts.map Checked.term)[n]?.getD f.term)=((xs[n]?.getD fallback).term).weaken := by
    unfold ts f
    simp only [List.map_map,List.getElem?_map]
    cases xs[n]? <;> rfl
  rw [eq] at hm
  have mm := (MatchSteps.one (.eval Nat.succ (EnvMatch.weaken e (.num n)) .done)).trans hm
  exact mm.accPull (hsel.acc ha)

/-- The actual closed reader simulates every full legal decorated
play, including all unbounded replies and refused initial launches. -/
theorem directBoardSimulation (m d : Nat) (op : ParameterFreeReaders.Op) :
    LocalEndSim m d op (start : Position) (.eval (boardReaderDir m d).term [] .done) := by
  intro hp hc
  let xs := (List.range (d+1)).map (launchBranchDir m d)
  let f : Checked [] .nat := tick (num 0)
  obtain ⟨q,hq,hs⟩:=chooseMenuSimulation xs f op [] hc
  change Sim (fun _ _=>True) _ (readerTree op (.eval (chooseMenu xs f).term [] .done) hc)
  rw [hq]
  unfold start at hp ⊢
  rw [physicalTreeNext]
  change Sim (fun _ _=>True) (.node _) (.node q)
  apply Sim.pay (fun p=>min p (d+1))
  intro p
  change Sim (fun _ _=>True)
     (terminalize (physicalTree m d (.run .dot [.build (Plan.initial p) [wrap d .dot],.observe]) _)) _
  have ac := chooseMenuBranchAcc xs f op [] hc (min p (d+1))
  have hm := launchMenuBranch m d op p (hp.inv (.move .dot [] .launch p)) ac
  have hb := hs (min p (d+1))
  rw [totalReaderAcc ac] at hb
  exact Sim.relate (Sim.trans hm hb) (fun _ _ _=>trivial)

theorem actualBoardTreeUpper (m d : Nat) (op : ParameterFreeReaders.Op)
    (hp : Acc (Edge (board m d)) (start : Position)) :
    branch (fun _=>true) (start : Position) hp ≼
      (readerTree op (.eval (boardReaderDir m d).term [] .done)
        (closedReader_accessible (boardReaderDirTyped m d) op)).erase := by
  have h := directBoardSimulation m d op hp (closedReader_accessible (boardReaderDirTyped m d) op)
  have h' := h.eraseLe
  rw [terminalizeErase] at h'
  exact Aperture.Tree.trans (physicalEraseExact hp).2 h'

#print axioms directBoardSimulation
#print axioms actualBoardTreeUpper
end Aperture.Graded.Port.DirectReader
