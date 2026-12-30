import WellFoundedRanks.Tree
import GradedClocks.Internal.ApertureRaw
namespace Aperture

open Tree

-- Stops is in Prop. Use accessibility to extract trees of actual moves.
variable {P W : Type} {R : Rules P W}
inductive Edge (R : Rules P W) : State P W → State P W → Prop where
  | move (x k op a) : Edge R (step R x k a op) (.run x (op::k))

theorem accessible {s} (h : Stops R s) : Acc (Edge R) s := by
  induction h with
  | next _ ih =>
    constructor
    intro _ e
    cases e with
    | move _ _ _ a => exact ih a
  | _ => constructor; intro _ e; cases e

noncomputable section

def branch (keep : Op P W → Bool) (s : State P W) (h : Acc (Edge R) s) : Tree Nat :=
  Acc.rec (motive := fun _ _ => Tree Nat) (fun s _ recs => match s with
  | .blocked | .run _ [] => .leaf
  | .run x (op::k) =>
    let children := fun a => recs _ (.move x k op a)
    if keep op then .node children else children 0) h

theorem unfoldBranch (keep : Op P W → Bool) (x k op)
    (h : Acc (Edge R) (.run x (op::k))) :
    branch keep _ h =
      let children := fun a => branch keep (step R x k a op) (h.inv (.move x k op a))
      if keep op then .node children else children 0 := by
  cases h
  rfl

def prompt : I → Bool
  | .launch | .build .. | .wire .. | .ask .. => true
  | _ => false

def cap (d : Nat) (full : Bool) :=
  branch (fun op => full || prompt op) start (accessible (clockStops d))

def Q (full : Bool) : Nat → Tree Nat
  | 0 => cap 0 full
  | d+1 => join (Q full d) (cap (d+1) full)

theorem increasing (d : Nat) (full : Bool) :
    Q full d ≼ Q full (d+1) ∧ ¬ (Q full (d+1) ≼ Q full d) := joinLeft _ _

theorem capQ (d : Nat) (full : Bool) : cap d full ≼ Q full d := by
  cases d
  · exact Tree.refl _
  · exact joinRight _ _

namespace Raw
variable {d : Nat}

def visible : Instr d → Bool
  | .ask .. => true
  | _ => false

theorem rankMap (b : Body d) (s : Config d) (hs : Stops (rules b) s)
    (hc : Stops (clock d) (project s)) (full : Bool) :
    branch (fun op => full || visible op) s (accessible hs) ≼
    branch (fun op => full || prompt op) (project s) (accessible hc) := by
  induction hs with
  | blocked =>
    generalize accessible (Stops.blocked (R := rules b)) = h
    cases h; trivial
  | done x =>
    generalize accessible (Stops.done (R := rules b) x) = h
    cases h; trivial
  | @next x k op all ih =>
    let K := fun o => full || prompt o
    let L := fun o : Instr d => full || visible o
    let F := fun a => branch L _ (accessible (all a))
    let J := fun a => branch K _ ((accessible hc).inv
      (.move (erase x) (k.map instr) (instr op) a))
    have sim (a : Nat) : F a ≼ J ((control b op).getD a) := by
      have h : Stops (clock d) (project (step (rules b) x k a op)) := by
        rw [stepMap]
        cases hc with
        | next j => exact j _
      have q := ih a h
      unfold J
      generalize e : (control b op).getD a = t
      have E := stepMap b op x k a
      rw [e] at E
      unfold F
      generalize (accessible hc).inv (.move (erase x) (k.map instr) (instr op) t) = h'
      revert h'
      rw [← E]
      exact fun _ => q
    change branch L (.run x (op::k)) _ ≼ branch K (.run (erase x) (instr op :: k.map instr)) _
    rw [unfoldBranch,unfoldBranch K (erase x) (k.map instr) (instr op) (accessible hc)]
    change (if L op then Tree.node F else F 0) ≼ (if K (instr op) then Tree.node J else J 0)
    split
    · rename_i e
      have ke : K (instr op) = true := by cases op <;> simp_all [K,L,visible,prompt,instr]
      rw [ite_eq_left ke]
      exact fun a => ⟨_,sim a⟩
    · split
      · exact Tree.trans (sim 0) (child J _)
      · rename_i e
        have no : control b op = none := by cases op <;> simp_all [K,prompt,instr,control]
        simpa [no] using sim 0

def runTree (p : Prog) (ok : p.width ≤ d) (full : Bool) :=
  branch (fun op => full || visible op) start (accessible (rawStops p ok))

theorem upper (p : Prog) (ok : p.width ≤ d) (full : Bool) :
    runTree p ok full ≼ cap d full :=
  rankMap _ _ (rawStops p ok) (clockStops d) full

#print axioms upper
end Raw
end
end Aperture
