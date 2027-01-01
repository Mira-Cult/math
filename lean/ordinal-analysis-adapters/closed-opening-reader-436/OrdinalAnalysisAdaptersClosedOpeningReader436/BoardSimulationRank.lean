import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPhysicalFrames
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardTargetLet
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ReturnTree
open Aperture.Tree
open ParameterFreeReaders

/-- Every possible raw Wire digit has exactly the same transition as
its canonical accepted digit; other instructions accept all digits. -/
theorem legalRepresentative (m d : Nat) (x : Cell) (k : List Frame) (o : Frame) (a : Nat) :
    legalDigit (forced a o) o=true ∧
      step (board m d) x k a o=step (board m d) x k (forced a o) o := by
 cases o with
 | wire w z r => exact ⟨by simp [legalDigit,forced],rfl⟩
 | _ => exact ⟨rfl,rfl⟩

theorem branchCongr {m d : Nat} {s t : Position} (e : s=t)
    (hs : Acc (Edge (board m d)) s) (ht : Acc (Edge (board m d)) t) :
    branch (fun _=>true) s hs=branch (fun _=>true) t ht := by cases e; rfl

/-- The decorated partial-digit return tree has the exact full rank
preorder of the original board branch tree. Canonical Wire digits
suffice; blocked illegal children do not increase its rank. -/
theorem physicalEraseExact {m d : Nat} {s : Position} (h : Acc (Edge (board m d)) s) :
    (physicalTree m d s h).erase ≼ branch (fun _=>true) s h ∧
      branch (fun _=>true) s h ≼ (physicalTree m d s h).erase := by
 induction h with
 | intro s hh ih =>
   cases s with
   | blocked => exact ⟨trivial,trivial⟩
   | run x k =>
     cases k with
     | nil => exact ⟨trivial,trivial⟩
     | cons o k =>
       rw [physicalTreeNext,unfoldBranch]
       simp only [ite_true]
       constructor
       · intro a
         refine ⟨a,?_⟩
         by_cases ha : legalDigit a o=true
         · simpa [ha] using (ih _ (.move x k o a)).1
         · simp [ha,ReturnTree.erase,Aperture.Tree.Below]
       · intro a
         obtain ⟨ha,e⟩:=legalRepresentative m d x k o a
         refine ⟨forced a o,?_⟩
         change branch (fun _=>true) (step (board m d) x k a o) _ ≼
           (if legalDigit (forced a o) o then physicalTree m d (step (board m d) x k (forced a o) o) _ else .leaf none).erase
         rw [ite_eq_left ha]
         have hle := (ih _ (.move x k o (forced a o))).2
         have eq : branch (fun _=>true) (step (board m d) x k a o) (hh _ (.move x k o a)) =
             branch (fun _=>true) (step (board m d) x k (forced a o) o) (hh _ (.move x k o (forced a o))) := by
           exact branchCongr e _ _
         rw [eq]; exact hle

/-- Full target microstep tree; unlike readerTree, this retains one
quiet node at each private head. -/
noncomputable def readerFullTree (op : ParameterFreeReaders.Op) (c : ParameterFreeReaders.Config)
    (h : Acc (ParameterFreeReaders.Step op) c) : ReturnTree Value :=
 Acc.rec (motive:=fun _ _=>ReturnTree Value) (fun c _ recs=>
   match e : head op c with
   | .done v => .leaf (some v)
   | .draw es k => .node (fun n=>recs (.ret (.num n) k) (headDraw op c es k e ▸ ParameterFreeReaders.Step.draw))
   | .next d => .node (fun n=>if n=0 then recs d (headNext op c d e) else .leaf none)
   | .stuck => .leaf none) h

theorem readerFullUnfold {op c} (h : Acc (ParameterFreeReaders.Step op) c) :
    readerFullTree op c h =
    match e : head op c with
    | .done v => .leaf (some v)
    | .draw es k => .node (fun n=>readerFullTree op (.ret (.num n) k) (h.inv (headDraw op c es k e ▸ ParameterFreeReaders.Step.draw)))
    | .next d => .node (fun n=>if n=0 then readerFullTree op d (h.inv (headNext op c d e)) else .leaf none)
    | .stuck => .leaf none := by cases h; rfl

theorem readerFullNext {op c d} (h : Acc (ParameterFreeReaders.Step op) c) (e : head op c=.next d) :
    readerFullTree op c h=.node (fun n=>if n=0 then readerFullTree op d (h.inv (headNext op c d e)) else .leaf none) := by
 rw [readerFullUnfold]; split
 · rename_i v he; rw [e] at he; contradiction
 · rename_i es k he; rw [e] at he; contradiction
 · rename_i d' he; have eq:=e.symm.trans he; cases eq; rfl
 · rename_i he; rw [e] at he; contradiction

theorem readerFullStuck {op c} (h : Acc (ParameterFreeReaders.Step op) c) (e : head op c=.stuck) :
    readerFullTree op c h=.leaf none := by
 rw [readerFullUnfold]; split
 · rename_i v he; rw [e] at he; contradiction
 · rename_i es k he; rw [e] at he; contradiction
 · rename_i d he; rw [e] at he; contradiction
 · rfl

theorem readerFullDraw {op e k} (h : Acc (ParameterFreeReaders.Step op) (.eval .draw e k)) :
    readerFullTree op (.eval .draw e k) h=.node (fun n=>readerFullTree op (.ret (.num n) k) (h.inv .draw)) := by
 rw [readerFullUnfold]; rfl

theorem readerFullDone {op v} (h : Acc (ParameterFreeReaders.Step op) (.ret v .done)) :
    readerFullTree op (.ret v .done) h=.leaf (some v) := by rw [readerFullUnfold]; rfl

theorem readerQueryLeFull {op c} (h : Acc (ParameterFreeReaders.Step op) c) :
    (readerTree op c h).erase ≼ (readerFullTree op c h).erase := by
 induction h with
 | intro c hh ih =>
   cases e : head op c with
   | done v =>
     have hc:=headDone op c v e; subst c
     rw [readerTreeDone,readerFullDone]; trivial
   | draw es s =>
     have hc:=headDraw op c es s e; subst c
     rw [readerTreeDraw,readerFullDraw]
     exact fun n=>⟨n,ih _ .draw⟩
   | next d =>
     rw [readerTreeNext _ e,readerFullNext _ e]
     have h := ih _ (headNext op c d e)
     let f : Nat→Aperture.Tree Nat := fun n=>(if n=0 then readerFullTree op d ((Acc.intro c hh).inv (headNext op c d e)) else .leaf none).erase
     have hchild := Aperture.Tree.child f 0
     exact Aperture.Tree.trans h (by simpa [f,ReturnTree.erase] using hchild)
   | stuck => rw [readerTreeStuck _ e,readerFullStuck _ e]; trivial

/-- Exact actual board-to-reader rank bridge once the structural
value-relation simulation is supplied. No proof-height extraction. -/
theorem simulationRank {m d : Nat} {s : Position} {op c}
    (hs : Acc (Edge (board m d)) s) (hc : Acc (ParameterFreeReaders.Step op) c)
    (R : Cell→Value→Prop) (h : Sim R (physicalTree m d s hs) (readerTree op c hc)) :
    branch (fun _=>true) s hs ≼ (readerFullTree op c hc).erase :=
 Aperture.Tree.trans (physicalEraseExact hs).2
   (Aperture.Tree.trans h.eraseLe (readerQueryLeFull hc))

#print axioms physicalEraseExact
#print axioms readerQueryLeFull
#print axioms simulationRank
end Aperture.Graded.Port.DirectReader
