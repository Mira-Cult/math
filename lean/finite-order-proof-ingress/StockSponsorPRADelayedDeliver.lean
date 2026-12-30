import StockSponsorPRADelayedCaps

/-!
**Search terms** · numerical proof pieces | signed suffix | checked continuations
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Linked
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockD4OldRootSigned (rootG c_eval)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Roster (Visible roster guard_hit)
open Numeric (guard term readName)
open Static.Occurrence (inputWord)
open StockIndexedUnifiedPRTableAt (three)
open Aperture.Code (add pred)

variable {ctx : X → Z3Source.Ctx} {tm : X → Tm} {m : X → Nat} {a : X → E} {C : X → Br}

variable {l : X → Static.Scope}
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRTermCheck (termHasPR)
open Aperture.Code (chooseZero)

open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockScopedLinkedNumber (Basis Layout)
open RichGentzen (Names Line)
open Numeric (readName)

open Static (closeBound tick period)
open Static.Numerals (Term clauses)
variable {t : X → Term} {w : X → E}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

open Aperture.Code (eqIf)
open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockLegacyInitGate (equalEval)

open Static.Numerals (Gauge)
open NumberRank (runc plus mul carry)

open Static.Numerals
open NumberLocal (box_cast Rep_answer_M historical)

open NumberLocal (kind_eval starts runs steps)
open Closing (input_fst answer_val not_empty)
open StockRawAppend (app)
open Static (Piece)

open NumberLocal (opcode)

open Closing (inside check_clash check_offer check_deny check_affirm check_inst check_split)
open Numeric (Stable slot)

def Keeps (D H : M) := size D ≤ₚ size H ∧ run tailPR (size H ⊖ₚ size D) H = D
variable {D H K e y r T : M}

theorem keeps_self (D : M) : Keeps D D := ⟨leR _,by rw [subSelf,runZ]⟩

theorem keeps_push (a D : M) : Keeps D (consN a D) := by
  unfold Keeps
  rw [StockModelOrderedCat.size_cons]
  refine ⟨leStep _,?_⟩
  have e : S (size D) ⊖ₚ size D = O := by
    have h := sub_add_left (size D) O
    rwa [O,addS,addZ] at h
  rw [e,O,runS,runZ,tail_model,tailCons]

theorem Keeps.trans (u : Keeps D H) (v : Keeps H K) : Keeps D K := by
  refine ⟨leTrans u.1 v.1,?_⟩
  have eq : size K ⊖ₚ size D = (size K ⊖ₚ size H) ⊕ₚ (size H ⊖ₚ size D) := by
    have aug : size D ⊕ₚ ((size K ⊖ₚ size H) ⊕ₚ (size H ⊖ₚ size D)) = size K := by
      rw [addComm (size K ⊖ₚ size H),← addAssoc,invSub _ _ u.1,invSub _ _ v.1]
    exact (congrArg (· ⊖ₚ size D) aug.symm).trans (sub_add_left ..)
  rw [eq,run_add,v.2,u.2]

theorem Keeps.push (u : Keeps D H) (a : M) : Keeps D (consN a H) :=
  u.trans (keeps_push ..)

theorem Keeps.mem (u : Keeps D H) (v : memM e D = O) : memM e H = O := by
  have back : ∀ i : M, memM e (run tailPR i H) = O → memM e H = O := by
    apply Model.induction
    · unfold memM run; pra_matrix
    · rw [runZ]; exact id
    intro i ih h
    rw [runS,tail_model] at h
    apply ih
    generalize run tailPR i H = x at *
    by_cases z : x = Z
    · rw [z,StockPairRaw.tail_zero,memM_Z] at h
      exact False.elim (Equations.nz _ h.symm)
    rw [← cons_eta x z]
    exact memM_cons_tail h
  exact back _ (by rw [u.2]; exact v)

def Delivers (D target piece t : M) :=
  Keeps D (G piece) ∧ memM (sPosM target) (G piece) = O ∧
    (treeCheckM t (G piece) = O → treeCheckM (complete piece t) D = O)

theorem stitch {z a b : M} (l : Delivers D y a (complete b T))
    (r : Delivers (G a) z b T) : Delivers D z (joinPieces a b) T := by
  unfold Delivers
  rw [complete_join]
  unfold joinPieces
  rw [sndPair]
  exact ⟨l.1.trans r.1,r.2.1,fun h => l.2.2 (r.2.2 h)⟩

theorem idle (D a T : M) (h : memM (sPosM a) D = O) :
    Delivers D a (pairN Z D) T := by
  unfold Delivers
  rw [sndPair,complete_pair,apply_nil]
  exact ⟨keeps_self _,h,id⟩

def rightT (a b D : M) :=
  consN (sPosM b) (consN (sNegM (eNegM b)) (consN (sNegM (eConjM a (eNegM b))) D))

def applyT (a b l t : M) :=
  trNotTM (eConjM a (eNegM b)) (trAndFM a (eNegM b) l (trNotFM b t))

theorem use_imp {a b l t : M} (h : memM (sPosM (arrM a b)) D = O)
    (left : treeCheckM l (consN (sNegM a) (consN (sNegM (eConjM a (eNegM b))) D)) = O)
    (ok : treeCheckM t (rightT a b D) = O) : treeCheckM (applyT a b l t) D = O := by
  apply check_deny h
  apply check_offer (inside ..) left
  exact check_affirm (inside ..) ok

#print axioms Keeps.mem
#print axioms stitch
#print axioms use_imp
end Linked
end StockSponsor.PRA.Delayed
