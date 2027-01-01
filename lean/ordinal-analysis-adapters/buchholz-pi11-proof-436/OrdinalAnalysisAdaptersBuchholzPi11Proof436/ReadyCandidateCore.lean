import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLogic
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.Candidates
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename graphBadBodyAt
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one
open Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem discharge_ready {Γ : Sequent} {q : Formula} (as : Sequent)
    (d : Derives B truth (as++Γ) q) (h : ∀ a∈as,Derives B truth Γ a)
    (history : PR 2) (op : PR 3)
    (hd : PRAReady history op d) (hh : ∀ a ha,PRAReady history op (h a ha)) :
    PRAReady history op (discharge as d h) := by
  induction as with
  | nil=>exact hd
  | cons a as ih=>
    simp only [discharge]
    apply ih
    · apply PRAReady.cut
      · exact PRAReady.weaken _ _ (hh a List.mem_cons_self)
      · exact PRAReady.weaken _ _ hd
    · intro x hx; exact hh x (List.mem_cons_of_mem _ hx)
section
attribute [local simp] goodBodyAt compBodyAt instArrow arrowDomainAt callCompAt
section
attribute [local simp] instGood
derive_ready goodElim
derive_ready goodIntro
end
derive_ready compElim
derive_ready compIntro
derive_ready arrowElim
derive_ready arrowIntro
end
derive_ready useSequent
derive_ready withGraph
derive_ready useBack
@[local simp] theorem renameVarReady (f : Nat→Nat) (a : Nat) : (NTerm.var a).rename f=.var (f a) := rfl
@[local simp] theorem renameNumReady (f : Nat→Nat) (a : Nat) : (NTerm.num a).rename f=.num a := rfl
@[local simp] theorem renameShift3SubReady (k : NTerm) :
    (k.rename (fun n=>n+3)).subst (argSub (.var 0))=k.rename (fun n=>n+2) := by cases k <;> rfl
@[local simp] theorem subVarZeroReady : (NTerm.var 0).subst (argSub (.var 0))=.var 0 := rfl
section
attribute [local simp] goodNatRename graphBadBodyAt Formula.at Formula.subst Formula.rename retOK_subst
@[local simp] theorem graphBadBodySubReady (i sym : Nat) (args : List NTerm) (t : NTerm) :
    (graphBadBody i sym args).subst (argSub t)=.conj (.arith sym (args++[t]) true) (.row i t false) := graphBadBodyAt i sym args t
derive_ready goodToNumReturn
end
derive_ready Closure.drawFundamental
@[local simp] theorem evalRenameReady (s : RuntimeSymbols) (t e k : NTerm) (r : Nat→Nat) :
    (evalOK s t e k).rename r=evalOK s (t.rename r) (e.rename r) (k.rename r) := by
  rw [Formula.rename_as_subst,evalOK_subst]
  rfl
derive_ready Closure.fnFrameGoodCore
derive_ready Closure.fnFrameGood
attribute [local simp] PRSource.graphBody
derive_ready Closure.argFrameGoodCore
derive_ready Closure.argFrameGood
derive_ready Closure.appFundamentalCore
#print axioms Closure.appFundamentalCore_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
