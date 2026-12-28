import StockSponsorPRARecodeChain
import StockSponsorPRAMotorWires

/-!
**Search terms** · unary PR map | certifiedPR | debt at fixed offset | graph history sibling | Motor finite reserve | literalValid
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair eqIf)
open Aperture.PRA
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open Aperture.Graded.PrimitiveDescent.Encoded (reverseDigits)
open Aperture.Graded.Wide (literalValid)
open Aperture.Code (revMap add hd tl)
open StockSponsor.Live.WOEditor.Interval.Timed.Notation (smallPR)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsorSeedDomain (certifiedPR)

def launchPR : PR 1 := one DescentReview.Raw.run01 inputPR
def startCode (p : M) := at1 launchPR p

theorem chainSeat (p n : M) :
    at2 chain p n = seat (F (G (startCode p))) (F (startCode p))
      (History.word reverseDigits (startCode p) n) := by
  rw [chainAt,DescentReview.Raw.wide01,composed,allAt]
  have a : startCode p = at1 DescentReview.Raw.run01 (at1 inputPR p) := oneE ..
  rw [a]

/-- At positive offset, add the residual debt to the final reply.
Reversing zero letters at the seed leaves an empty history. -/
def branchPR : PR 3 :=
  let s := one launchPR (.proj 0 : PR 3)
  let n := PR.proj (1 : Fin 3)
  let w := two reverseDigits n s
  let t := inc (pair (add (hd w) (.proj 2)) (tl w))
  pair (one Aperture.Code.first (one Aperture.Code.second s))
    (inc (pair (one Aperture.Code.first s) (two (revMap (.proj 0)) n t)))

def stack (s n d : M) :=
  let w := at2 reverseDigits n s
  consN (Aperture.PRA.head w ⊕ₚ d) (Aperture.PRA.tail w)

def digits (s n d : M) := G (roll n (stack s n d))

theorem branchAt (p n d : M) :
    at3 branchPR p n d =
      seat (F (G (startCode p))) (F (startCode p)) (digits (startCode p) n d) := by
  unfold at3 branchPR
  simp only [pairE,oneE,twoE,Equations.proj,fE,gE,incE,addE,headE,tailE,
    arg0,arg1,arg2,reverseMany]
  rfl

theorem digitsZero (s n : M) : digits s n Z = History.word reverseDigits s n := by
  unfold digits stack History.word History.part
  rcases casesZS n with rfl|⟨i,rfl⟩
  · rw [roll,runZ,sndPair,roll,runZ,sndPair]
  dsimp only
  rw [(privateTrace s).snoc,headCons,tailCons,addZ]

theorem branchZero (p n : M) : at3 branchPR p n Z = at2 chain p n := by
  rw [branchAt,digitsZero,chainSeat]

/-- Use MotorPrice's two-digit reserve at the same grade and width if
a malformed input produced an illegal candidate. This gives a total map
into the calibrated domain. On a certified trajectory the test succeeds. -/
def protect : PR 2 :=
  let m := PR.proj (0 : Fin 2)
  eqIf (one literalValid m) (inc .zero) m (two smallPR m (.proj 1))

theorem protectValid (m d : M) : at1 literalValid (at2 protect m d) = O := by
  unfold at2 protect
  by_cases e : at1 literalValid m = O
  · rw [eqIfSame,Equations.proj]
    · exact e
    · rw [oneE,Equations.proj,incE,Equations.zero]; exact e
  rw [eqIfDiff,twoE,Equations.proj,Equations.proj,Motor.small,Motor.lowValid]
  rw [oneE,Equations.proj,incE,Equations.zero]; exact e

theorem protectEq (m d : M) (ok : at1 literalValid m = O) : at2 protect m d = m := by
  unfold at2 protect
  rw [eqIfSame,Equations.proj]
  · rfl
  rw [oneE,Equations.proj,incE,Equations.zero]; exact ok

/-- A single old tagged mark is the only input. The proof, offset and
debt come from the word itself. No separate stage or certificate is supplied. -/
def image : PR 1 :=
  let w := PR.proj (0 : Fin 1)
  let m := one Aperture.Code.second w
  let d := field m 3
  two protect (Pool.three branchPR (one Aperture.Code.first w) (field m 2) d) d

theorem imageAt (w : M) :
    at1 image w = at2 protect (at3 branchPR (F w) (fieldM (G w) 2) (fieldM (G w) 3))
      (fieldM (G w) 3) := by
  unfold at1 image
  simp only [twoE,Pool.threeE,oneE,fieldE,Equations.proj,fE,gE,arg0]

theorem imageValid (w : M) : at1 literalValid (at1 image w) = O := by
  rw [imageAt,protectValid]

theorem imageEq (p n : M) (ok : at1 provesPR p = O) :
    at1 image (at2 certifiedPR p n) = at2 chain p n := by
  rw [imageAt,certifiedPR_eval,FomegaPR_raw,fstPair,sndPair,fieldM_node3_2,
    fieldM_node3_3,branchZero,protectEq _ _ (graphAdmitted p n ok)]

#print axioms chainSeat
#print axioms branchAt
#print axioms branchZero
#print axioms protectValid
#print axioms imageAt
#print axioms imageValid
#print axioms imageEq
end StockSponsor.PRA.Recode
