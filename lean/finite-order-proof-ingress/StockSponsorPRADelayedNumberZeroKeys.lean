import StockSponsorPRADelayedNumberLocal
import StockModelStaticDispatch

/-! Germ of the complete numerical Number builder: actual historical
dispatch, actual zero job, real ground child and exact returned piece.
A primitive recursive invariant describes just these two genuine words.
The remaining Start/Step/Run programs need their own closure laws. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberLocal
open Aperture.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one left right pair chooseZero constant)
open StockSponsor.Static (Branch dispatch readTag)
open StockSponsor.Static.Numerals
open StockModelStaticDispatch (either_entry)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def kind : PR 1 := left (.proj 0)
def opcode : PR 1 := readTag (left (right (.proj 0)))
def starts : Branch := dispatch opcode
  [startGroundCase.box,startPlusCase.box,startTimesCase.box,startCarryCase.box]
def steps : Branch := dispatch opcode
  [stepGroundCase.box,stepPlusCase.box,stepTimesCase.box,stepCarryCase.box]
def runs : Branch := dispatch opcode
  [runOldCase.box,runZeroCase.box,runSuccCase.box,runAddCase.box,runMulCase.box]
def historical : Branch := dispatch kind [starts,steps,runs]

theorem actual_entry : clauses.term.entry = historical.entry := rfl
theorem actual_turn : clauses.term.turn = historical.turn := rfl
theorem actual_bound : clauses.term.bound = historical.bound := rfl

def groundPR {k : Nat} (q : PR k) : PR k := pNode2 0 q .zero
def zeroPR {k : Nat} : PR k := pNode1 1 (pNode0 2)
def startPR {k : Nat} (c : PR k) : PR k := pair .zero (pair (groundPR (one Aperture.Code.first c)) (one Aperture.Code.second c))
def runPR {k : Nat} (c : PR k) : PR k :=
  pair (constant 2) (pair zeroPR (pair (groundPR (one Aperture.Code.first c)) (one Aperture.Code.second c)))

def pre : PR 2 :=
  chooseZero (pEq (.proj 1) (startPR (.proj 0)))
    (pEq (.proj 1) (runPR (.proj 0))) (constant 1)
def post : PR 3 := pEq (.proj 2) (pair .zero (one Aperture.Code.second (.proj 0)))

theorem pre_eval (q C w : M) : at2 pre (pairN q C) w = O ↔
    w = start (ground q) C ∨ w = run zeroTerm (ground q) C := by
  let v := push (pairN q C) (push w Fin.elim0)
  have e0 : v 0 = pairN q C := rfl
  have e1 : v 1 = w := rfl
  have h1 : at1 Aperture.Code.first (pairN q C) = q := fstPair ..
  have h2 : at1 Aperture.Code.second (pairN q C) = C := sndPair ..
  change eval pre v = O ↔ _
  unfold pre
  rw [chooseE,pEqE]
  have s : eval (startPR (.proj 0)) v = start (ground q) C := by
    unfold startPR start groundPR ground
    simp only [pairE,pNode2E,oneE,Equations.proj,e0,h1,h2,Equations.zero] <;> rfl
  have r : eval (runPR (.proj 0)) v = run zeroTerm (ground q) C := by
    unfold runPR run zeroPR zeroTerm eZeroM groundPR ground
    simp only [pairE,pNode2E,pNode1E,pNode0E,oneE,Equations.proj,e0,
      h1,h2,Equations.zero,constant_eval] <;> rfl
  rw [Equations.proj,e1,s]
  by_cases h : w = start (ground q) C
  · rw [ite_eq_left h,condO,constant_eval,lit_one]
    exact ⟨fun _ => .inl h,fun _ => rfl⟩
  · rw [ite_eq_right h,condZ,pEqE,Equations.proj,e1,r,ite_one_iff]
    exact ⟨Or.inr,fun e => e.resolve_left h⟩

theorem post_eval (q C w out : M) : at3 post (pairN q C) w out = O ↔ out = noPiece C := by
  let v := push (pairN q C) (push w (push out Fin.elim0))
  have e0 : v 0 = pairN q C := rfl
  have e2 : v 2 = out := rfl
  change eval post v = O ↔ _
  unfold post noPiece
  rw [pEqE,ite_one_iff,pairE,Equations.zero,oneE,Equations.proj,Equations.proj,e0,e2]
  exact Iff.of_eq (congrArg (fun a => out = pairN Z a) (sndPair q C))

theorem kind_eval (w : M) : at1 kind w = F w := by
  unfold at1 kind
  rw [leftE,Equations.proj]; rfl

theorem opcode_eval (w : M) : at1 opcode w = Aperture.PRA.head (F (G w)) := by
  unfold at1 opcode readTag
  rw [headE,leftE,rightE,Equations.proj]; rfl

#print axioms actual_entry
#print axioms pre_eval
#print axioms post_eval
#print axioms kind_eval
#print axioms opcode_eval
end StockSponsor.PRA.Delayed.NumberLocal
