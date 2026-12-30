import StockSponsorPRADelayedPathRequests
/-!
**Search terms** · EqSubst | historical Relate | quantifier-free induction | simultaneous ASK and MOVE | signed route
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

open Aperture.Code (one two left right constant add chooseZero)
open StockIndexedUnifiedPRBadTest (times)
open Static (period tick)
open RelateCodeModel (rawAsk rawMove)
open ExtDiagonalLink (linkM descriptor)
open ReadDispatch (historical)

open Static (Calc Rep closeBound)
open Static.Relate (Job Link Need clauses D weight ht_le)
open RelateCodeModel (calc_mul calc_scale solve_eval)
variable {X : Type} {u : X → Nat} {l : X → Bool} {s : X → Z3Source.SortTy}
variable {v : X → Link} {a : X → Need} {d : X → D}


open Linked (flag Terms termRow Keeps pairTerm)
open Aperture.Code (pair first second)

variable {P R : M → M → Prop}
variable {C H d e x y z t : M}

open Static (endRules exposureRules)
open Static.Relate (Exposure)
open DRecWire (menu caseList tagAt)

open Linked (readRoof openPartM readAsk_eval readPart_eval job_left job_right complete Delivers
  keeps_self keeps_push joinPieces join_eval stitch)
open Closing (inside)
open ExtDiagonalMoves (selected read_tag flipWord bothWord)
variable {a b q rev T : M}

namespace Jobs
open Base (checks extends_qf choose_term)
open Linked (binaryTerm completeTerm secondTerm atTerm wordTerm Covers Below)
open Covariance (fst_term)
variable {A B D J K L N U V : M → M}

open Upper (source freshA freshB)
open Linked.ReadSet (L lhs rhs)

def Smaller (R : M → M → Prop) (n w : M) := rank w <ₚ n → Valid R w
def Both (R : M → M → Prop) (n w : M) := Smaller R n (F w) ∧ Smaller R n (G w)

theorem asc (h : Rules P R) (s d C : M)
    (u : Both R (askRank s d) (up (Aperture.PRA.P s) d C)) : Solve R s d C := by
  by_cases z : s = Z
  · rw [z]; exact Base.solve_zero h _ _
  rw [← pos z] at u ⊢
  rw [predS] at u
  simp only [Both,up,fstPair,sndPair] at u
  apply Upper.successor h
  · apply (go_valid ..).mp
    apply u.1
    rw [go_rank]
    exact move_to_set ..
  apply (go_valid ..).mp
  apply u.2
  rw [go_rank]
  exact move_to_set ..

theorem chains_step (h : Rules P R) (s d e a b q r C T : M)
    (l : R (pairN (S s) C) d) (v : R (pairN (S s) C) e)
    (mid : G (ends d) = F (ends e))
    (u : Both R (moveRank s (node2M 6 d e) q) (down s (node2M 6 d e) a b q r C T)) :
    Travel R s (node2M 6 d e) a b q r C T := by
  unfold down at u
  rw [fieldM_node2_1,fieldM_node2_2,fieldM_node2_0,ite_eq_right (lit_ne (a:=6) (b:=0) (by decide)),
    ite_eq_right (lit_ne (a:=6) (b:=5) (by decide))] at u
  have dl : moveRank s d q <ₚ moveRank s (node2M 6 d e) q :=
    sub_move _ (by rw [ht_chain]; exact leSucc (le_maxM_left ..)) (leTrans (leStep _) (leStep _))
  have dr : moveRank s e (both q) <ₚ moveRank s (node2M 6 d e) q :=
    sub_move _ (by rw [ht_chain]; exact leSucc (le_maxM_right ..)) (by rw [both,ht_both]; exact leR _)
  by_cases dir : r = Z
  · simp only [ite_eq_left dir,Both,walk,fstPair,sndPair] at u
    apply forward h dir l v mid
    · apply (go_valid ..).mp
      apply u.1
      rw [go_rank]; exact dl
    apply (go_valid ..).mp
    apply u.2
    rw [go_rank]; exact dr
  simp only [ite_eq_right dir,Both,back,fstPair,sndPair] at u
  apply backward h dir l v mid
  · apply (go_valid ..).mp
    apply u.1
    rw [go_rank]; exact dr
  apply (go_valid ..).mp
  apply u.2
  rw [go_rank]; exact dl

theorem desc (h : Rules P R) (s d a b q r C T : M)
    (u : Both R (moveRank s d q) (down s d a b q r C T)) : Travel R s d a b q r C T := by
  intro path
  obtain ⟨_,hx,hy,step⟩ := (h.openAt ..).mp path
  rcases step with ⟨e,w⟩|⟨_,z,_⟩|⟨e,l⟩|⟨e,l,v,m⟩
  · rw [e] at path u hx hy ⊢
    rw [ends,Numeric.ends_read,fstPair] at hx
    rw [ends,Numeric.ends_read,sndPair] at hy
    refine read_step h w hx hy ?_ path
    apply (req_valid ..).mp
    simp only [Both,down,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,ite_true,fstPair] at u
    exact u.1 (by rw [req_rank]; exact ask_to_read ..)
  · exact False.elim (Equations.nz _ z)
  · rw [e] at path u ⊢
    refine flip_step h l ?_ path
    apply (go_valid ..).mp
    simp only [Both,down,fieldM_node1_0,fieldM_node1_1,lit_ne (a:=5) (b:=0) (by decide),
      ite_false,ite_true,fstPair] at u
    apply u.1
    rw [go_rank]
    exact sub_move _ (by rw [ht_flip]; exact leR _) (by rw [ht_flip]; exact leStep _)
  rw [e] at path u ⊢
  exact chains_step h _ _ _ _ _ _ _ _ _ l v m u path

theorem induct (h : Rules P R) : ∀ w, Valid R w := by
  refine binaryQF (Valid R) rank (fun w => F (children w)) (fun w => G (children w))
    (valid_test h) rank_term (termAt fst_term children_term) (secondTerm children_term) ?_
  intro w
  obtain ⟨m,s,d,C,a,b,q,r,T,rfl⟩ := decompose w
  rw [rank,decode,children,decode,Valid,decode]
  intro l k
  by_cases e : m = Z
  · rw [ite_eq_left e,ite_eq_left e,rank_ask] at l k
    exact ⟨fun _ => asc h _ _ _ ⟨l,k⟩,fun ne => False.elim (ne e)⟩
  rw [ite_eq_right e,ite_eq_right e,rank_move] at l k
  exact ⟨fun z => False.elim (e z),fun _ => desc h _ _ _ _ _ _ _ _ ⟨l,k⟩⟩

theorem checked (h : Rules P R) : Checked R :=
  ⟨fun _ _ _ => (req_valid ..).mp (induct h _),
   fun _ _ _ _ _ _ _ _ => (go_valid ..).mp (induct h _)⟩

end Jobs

theorem substitution : TreeSound (M:=M) 27 Static.Provider.make4.out.pr := by
  obtain ⟨P,h⟩ := digits (M:=M)
  obtain ⟨R,k⟩ := paths h
  exact Covariance.after_paths k (Jobs.checked k)

#print axioms Jobs.induct
#print axioms Jobs.checked
#print axioms substitution
end StockSponsor.PRA.Delayed.Paths
