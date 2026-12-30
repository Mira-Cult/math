import StockSponsorPRAFromTree
import SourceProofTransport.Sponsor.StockSponsorNumberPR

/-! Two genuine local clauses of the original numerical Number builder.
The decoded model context is preserved, including a nonstandard frame.
The actual runZero child is the historical start call, not a fabricated
empty output. Rank/validity of that child is passed explicitly. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.NumberLocal
open Aperture.PRA
open StockSponsor.Static (Rep Calc Task Clause Pack Piece code)
open RichGentzen (E Br)
open StockSponsor.Static.Numerals (startGroundCase startGroundIn Gauge rel make)
variable {M : Type} [Ops M] [Model M]

def ground (q : M) := node2M 0 q Z
def start (p C : M) := pairN Z (pairN p C)
def run (t p C : M) := pairN (lit 2) (pairN t (pairN p C))
def zeroTerm : M := node1M 1 eZeroM
def noPiece (C : M) := pairN Z C

/-! The only casts introduced by the compiler's proof of a Task are
in its indexed result/source/relation families, not the branch data. -/
theorem box_cast {X A : Type} [Pack A] {u v : X → Nat}
    {P Q : X → Nat → Nat → Prop} {a b : X → A}
    (eu : u = v) (ep : P = Q) (ea : a = b)
    (e : Task u P a = Task v Q b) (p : Task v Q b) : (e.mpr p).box = p.box := by
  cases eu
  cases ep
  cases ea
  rfl

theorem Rep_answer_M {X A : Type} [Pack A] (u : X → Nat) (g : X → A) (x : M) :
    at1 (Rep.answer u g).out.pr x = G x := by
  unfold Rep.answer
  rw [Calc_snd_M,Calc_input_M]

private def sgData : Rep (fun x : E × Br => code (startGroundIn x))
    (fun x => ((Gauge.ground x.1),x.2)) :=
  Rep.answer (fun _ => 0) _

private def startCore : Task (fun x : E × Br => code (startGroundIn x))
    (fun x => rel (startGroundIn x)) (fun x => (([],x.2) : Piece)) :=
  (Rep.nil.pair sgData.second).finish

theorem start_box : startGroundCase.box = startCore.box := by
  unfold startGroundCase startCore sgData
  dsimp only
  exact box_cast rfl rfl (by funext x; simp only [startGroundIn,make]) _ _

theorem start_ground (q C : M) (Pre : M → Prop) (Post : M → M → Prop) :
    BranchAllM startGroundCase.box (start (ground q) C) Pre Post
      (fun a => a = noPiece C) := by
  rw [start_box]
  dsimp only [startCore,BranchAllM,Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq]
  apply pure_all_M
  rw [Rep_pair_M,Rep_nil_M,Rep_second_M,sgData,Rep_answer_M,start,sndPair,sndPair] <;> rfl

#print axioms start_box
#print axioms start_ground
end StockSponsor.PRA.Delayed.NumberLocal
