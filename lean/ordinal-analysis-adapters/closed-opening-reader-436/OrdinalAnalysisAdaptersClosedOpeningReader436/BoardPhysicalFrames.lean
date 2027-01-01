import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardFrameSimulation
import GradedClocks.ClosedOpening.BoardObservationRank
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ReturnTree

def localOp (o : Frame) : Prop :=
 match o with
 | .launch | .observe | .ask _ => False
 | _ => True

def appendPhysical (s : Position) (k : List Frame) : Position :=
 match s with
 | .blocked => .blocked
 | .run x u => .run x (u++k)

theorem pickAppend (l : List Cell) (i : Nat) (k u : List Frame) :
    pick l i (k++u)=appendPhysical (pick l i k) u := by
 unfold pick; split <;> rfl

theorem hitAppend (d z c : Nat) (r : Bool) (x : Cell) (k u : List Frame) :
    hit d z r c x (k++u)=appendPhysical (hit d z r c x k) u := by
 unfold hit
 repeat' first | split | rfl

theorem localAppend (R : Rules Plan (Raw.Stencil 0)) (x : Cell)
    (k u : List Frame) (o : Frame) (a : Nat) (hl : localOp o) :
    step R x (k++u) a o=appendPhysical (step R x k a o) u := by
 cases o with
 | launch | observe | ask => contradiction
 | build p l =>
   simp only [step]; split
   · exact pickAppend _ _ _ _
   · rfl
   · rfl
   · rfl
   · rfl
 | call f =>
   cases f <;> try rfl
   rename_i h m r f; cases h <;> rfl
 | opening =>
   cases x <;> try rfl
   · rename_i n b; cases b <;> rfl
   · rename_i h m r f; cases h <;> rfl
 | wire w z r =>
   simp only [step]; split
   · rfl
   · exact hitAppend _ _ _ _ _ _ _
   · rfl
   · rfl
 | loop n f => cases n <;> rfl
 | _ => rfl

def localState : Position→Prop
 | .blocked => True
 | .run _ k => ∀ o∈k,localOp o

theorem localPreserved (R : Rules Plan (Raw.Stencil 0)) (x : Cell)
    (k : List Frame) (o : Frame) (a : Nat) (h : localState (.run x (o::k))) :
    localState (step R x k a o) := by
 have ho:=h o List.mem_cons_self
 have hk : ∀ t∈k,localOp t := fun t ht=>h t (List.mem_cons_of_mem _ ht)
 cases o with
 | launch | observe | ask => contradiction
 | build p l =>
   simp only [step]; split
   · unfold pick; split <;> first | exact hk | trivial
   all_goals simp [localState,List.mem_cons,localOp]; exact hk
 | call f =>
   cases f <;> try first | trivial | exact hk
   · simp [step,localState,localOp,List.mem_cons]; exact hk
   · simp [step,localState,localOp,List.mem_cons]; exact hk
   · simp [step,localState,localOp,List.mem_cons]; exact hk
   · rename_i j m r f
     cases j with
     | zero => trivial
     | succ h => simp [step,localState,localOp,List.mem_cons]; exact hk
 | opening =>
   cases x <;> try first | trivial | exact hk
   · simp [step,localState,localOp,List.mem_cons]; exact hk
   · simp [step,localState,localOp,List.mem_cons]; exact hk
   · rename_i n b; cases b <;> first | trivial | exact hk
   · rename_i j m r f; cases j with
     | zero => trivial
     | succ h => simp [step,localState,localOp,List.mem_cons]; exact hk
 | wire w z r =>
   simp only [step]; split
   · exact hk
   · unfold hit; repeat' first | split | exact hk | trivial
   · exact hk
   · exact hk
 | loop n f =>
   cases n with
   | zero => exact hk
   | succ n => simp [step,localState,localOp,List.mem_cons]; exact hk
 | second p l => simp [step,localState,localOp,List.mem_cons]; exact hk
 | «unseal» => simp [step,localState,localOp,List.mem_cons]; exact hk
 | transport => exact hk

noncomputable def physicalTree (m d : Nat) (s : Position)
    (h : Acc (Edge (board m d)) s) : ReturnTree Cell :=
  Acc.rec (motive:=fun _ _=>ReturnTree Cell) (fun s _ recs=>match s with
    | .blocked => .leaf none
    | .run x [] => .leaf (some x)
    | .run x (o::k) => .node fun a=>
      if legalDigit a o then recs _ (.move x k o a) else .leaf none) h

theorem physicalTreeNext {m d : Nat} (x : Cell) (k : List Frame) (o : Frame)
    (h : Acc (Edge (board m d)) (.run x (o::k))) :
    physicalTree m d (.run x (o::k)) h=.node (fun a=>
      if legalDigit a o then physicalTree m d (step (board m d) x k a o) (h.inv (.move x k o a))
      else .leaf none) := by
 cases h
 rfl

theorem physicalTreeBlocked {m d : Nat} (h : Acc (Edge (board m d)) .blocked) :
    physicalTree m d .blocked h=.leaf none := by cases h; rfl
theorem physicalTreeReturn {m d : Nat} (x : Cell) (h : Acc (Edge (board m d)) (.run x [])) :
    physicalTree m d (.run x []) h=.leaf (some x) := by cases h; rfl

noncomputable def physicalContinuation (m d : Nat) (k : List Frame) (x : Cell) : ReturnTree Cell := by
  classical
  exact if h : Acc (Edge (board m d)) (.run x k) then physicalTree m d (.run x k) h else .leaf none

theorem physicalTreeCongr {m d : Nat} {s t : Position} (e : s=t)
    (hs : Acc (Edge (board m d)) s) (ht : Acc (Edge (board m d)) t) :
    physicalTree m d s hs=physicalTree m d t ht := by cases e; rfl

/-- Actual local frame decomposition. The continuation tree matters only
at returned cells which are reachable in the appended execution. -/
theorem physicalGraft {m d : Nat} {s : Position} (h : Acc (Edge (board m d)) s)
    (hs : localState s) (k : List Frame)
    (hk : Acc (Edge (board m d)) (appendPhysical s k)) :
    physicalTree m d (appendPhysical s k) hk =
      (physicalTree m d s h).graft (physicalContinuation m d k) := by
  induction h with
  | intro s hh ih =>
    cases s with
    | blocked => rw [physicalTreeBlocked]; change physicalTree m d .blocked _=.leaf none; exact physicalTreeBlocked _
    | run x u =>
      cases u with
      | nil =>
        rw [physicalTreeReturn]
        change Acc (Edge (board m d)) (.run x k) at hk
        change physicalTree m d (.run x k) _ = physicalContinuation m d k x
        unfold physicalContinuation
        rw [dite_eq_left hk]
      | cons o u =>
        change Acc (Edge (board m d)) (.run x (o::(u++k))) at hk
        change physicalTree m d (.run x (o::(u++k))) hk = _
        rw [physicalTreeNext,physicalTreeNext]
        apply congrArg ReturnTree.node
        funext a
        split
        · rename_i he
          have e := localAppend (board m d) x u k o a (hs _ List.mem_cons_self)
          have hh' : Acc (Edge (board m d)) (appendPhysical (step (board m d) x u a o) k) :=
            e ▸ hk.inv (.move x (u++k) o a)
          have hstep : Edge (board m d) (step (board m d) x u a o) (.run x (o::u)) := .move x u o a
          have h' := ih _ hstep (localPreserved _ _ _ _ _ hs) hh'
          simp only [he,ite_true]
          exact (physicalTreeCongr e _ hh').trans h'
        · rename_i he
          simp [he,ReturnTree.graft]

#print axioms localAppend
#print axioms localPreserved
#print axioms physicalGraft
end Aperture.Graded.Port.DirectReader
