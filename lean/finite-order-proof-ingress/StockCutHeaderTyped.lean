import StockCutRolesTyped
import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceArena
import StockIndexedUnifiedPRRawPlay

/-! Source-owned Cut header construction. Its two View words are from
the original checked source split, not alternate equal-print proofs. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockCutHeaderTyped
open Aperture.Bridge (PR)
open RichGentzen
open Z3Source (Pf Fm Site)
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal (Handle CutInput revealAuthCut sideG sideL sideR)
open StockIndexedCutTree (Frame bracket)
open StockLazyUnifiedFront (shellHead Code)
open StockLazyUnifiedCommand (Instr)
open StockIndexedUnifiedFiniteWords (ArenaWords frameWord codeWord)
open StockIndexedUnifiedPRSourceArena (instrWord)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRRawPlay (node5 node5Run)
open StockIndexedUnifiedPRTableAt (three runThree)
open StockIndexedUnifiedPRScope (run5)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open Aperture.PRA (at3)
open Aperture.PRA.StockModelCutRoles (edgePR)
open Aperture.PRA.StockCutRolesTyped (nativeRole)

def headerPR : PR 5 :=
  let F := PR.proj 0
  let path := PR.proj 1
  let A := PR.proj 2
  let L := PR.proj 3
  let R := PR.proj 4
  node5 141 A (three edgePR F path .zero) (three edgePR F path (Aperture.Code.inc .zero)) L R

theorem header_run (F : Frame) (path : Site) (A L R : Nat) :
    run5 headerPR (frameWord F) (vec path) A L R =
      nodeCode 141 [A,StockIndexedUnifiedFiniteWords.roleWord (StockLazyShellLocal.edgeRole path F 0),
        StockIndexedUnifiedFiniteWords.roleWord (StockLazyShellLocal.edgeRole path F 1),L,R] := by
  unfold run5 headerPR
  rw [node5Run,runThree,runThree]
  change nodeCode 141 [A,at3 edgePR (frameWord F) (vec path) 0,
    at3 edgePR (frameWord F) (vec path) 1,L,R] = _
  rw [nativeRole,nativeRole]

def exactOn {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k) (p : Site)
    (pivot : RichGentzen.E) (i : Instr (Code R k) k F) : Prop :=
  match i with
  | .cut _ _ _ _ L R =>
    instrWord W i = run5 headerPR (frameWord F) (vec p) (termWord pivot) (codeWord W L) (codeWord W R) ∧
    (match L,R with
     | .view l,.view r => l.h.source.path = p++[0] ∧ r.h.source.path = p++[1]
     | _,_ => False)
  | _ => False

/-- On the actual guarded/left/right decomposition, exact typed
head vs numeric header reifier. I is the CutInput from actual infer. -/
theorem auth_cut {R : Root} {k : Nat} {G P D : Frame} (hk : 1 < k)
    (W : ArenaWords R k) (u : Handle R k (G++P++D)) (a : Fm) (l r : Pf)
    (tag : u.source.cursor.proof = .cut a l r)
    (I : CutInput u.source.cursor.ctx a l r u.source.header)
    (G' : bracket G = sideG u.source.cursor) (P' : bracket P = sideL u.source.cursor I.ant)
    (D' : bracket D = sideR u.source.cursor I.suc) :
    exactOn W u.source.path (form (nominal u.source.cursor.binders) a)
      (shellHead (revealAuthCut u a l r tag I hk G' P' D')) := by
  unfold exactOn revealAuthCut StockLazyShellLocal.revealCut shellHead
  constructor
  · rw [header_run]
    rfl
  · exact ⟨rfl,rfl⟩

#print axioms auth_cut
end StockCutHeaderTyped

