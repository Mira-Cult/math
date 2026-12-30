import StockSponsorPRADelayedMatrixOrient
/-!
**Search terms** · EqSubst | QF invariant | oriented equality | iterated descriptor flips | original read
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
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


open StockIndexedUnifiedPRRawPaintRows (mapVec)
open Linked (Keeps)
variable {v s t a i C H k : M}
def found (xs s i : M) := seek (pairN s i) xs
def desc (xs s i : M) := G (G (Aperture.PRA.P (found xs s i)))
def High (v C s i : M) := F v ≠ Z →
  (s = Z → lhs v Z i = rhs v Z i ∧ i <ₚ size (nums v) ∧
    valAtM i (nums v) = lhs v Z i ∧ memM (sPosM (Numeric.guard Z (lhs v Z i))) C = O) ∧
  (s ≠ Z → found (slots v) s i ≠ Z ∧
    Directed C s (lhs v s i) (rhs v s i) (desc (slots v) s i))

theorem high_push (e : Keeps C H) (h : High v C s i) : High v H s i := by
  intro m
  constructor
  · intro r
    obtain ⟨x,y,z,p⟩ := (h m).1 r
    exact ⟨x,y,z,e.mem p⟩
  intro r
  obtain ⟨x,p⟩ := (h m).2 r
  exact ⟨x,p.weaken e⟩

theorem high_flip (f : M) (h : High v C s i) : High (reverse f v C) C s i := by
  unfold reverse
  intro m
  rw [rev,view,fstPair] at m
  constructor
  · intro r
    obtain ⟨x,y,z,p⟩ := (h m).1 r
    unfold lhs rhs at *
    rw [(rev_scopes ..).1,(rev_scopes ..).2,← x]
    simp only [rev,view,nums,fstPair,sndPair] at *
    exact ⟨trivial,y,z,p⟩
  intro r
  obtain ⟨x,p⟩ := (h m).2 r
  rw [lhs,rhs,(rev_scopes ..).1,(rev_scopes ..).2]
  have key_eq (a w : M) : key (at2 (Static.binary swaps) a w) = pairN s i ↔ key a = pairN s i := by
    rw [swap_slot,key_matches,fstPair,sndPair,fstPair,key_matches]
  have e (w : M) : found (slots (rev v w)) s i =
      S (at2 (Static.binary swaps) (Aperture.PRA.P (found (slots v) s i)) w) := by
    simp only [rev,view,slots,sndPair]
    exact seek_map _ _ _ _ (fun a => key_eq a w) _ x
  rw [desc,e,predS,swap_slot,sndPair,sndPair]
  exact ⟨Equations.nz _,p.flip⟩

theorem high_here (v : M) (h : IssuedAt s a H k) : High (extend v s a H k) H s Z := by
  intro _
  have mem := h.mem
  constructor
  · intro e
    subst s
    rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,held,held,Numeric.read_head,Numeric.read_head]
    simp only [nums,extend,view,fstPair,sndPair,
      ite_true,size_cons,valAtM_cons_Z]
    exact ⟨trivial,leSucc (leZ _),trivial,mem⟩
  intro e
  rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,held,held,Numeric.read_head,Numeric.read_head]
  simp only [desc,found,slots,extend,view,sndPair,ite_eq_right e,seek_cons,key,fstPair,
    ite_true,predS]
  rw [Numeric.guard,condNZ e] at mem
  exact ⟨Equations.nz _,direct mem⟩

theorem high_later (s a k : M) (h : High v H t i) :
    High (extend v s a H k) H t (if s = t then S i else i) := by
  intro m
  rw [extend,view,fstPair] at m
  constructor
  · intro e
    subst t
    obtain ⟨x,y,z,p⟩ := (h m).1 rfl
    rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,read_later,read_later]
    simp only [nums,extend,view,fstPair,sndPair]
    by_cases b : s = Z
    · rw [ite_eq_left b,ite_eq_left b,size_cons,valAtM_cons_S]
      exact ⟨x,leSucc y,z,p⟩
    rw [ite_eq_right b,ite_eq_right b]
    exact ⟨x,y,z,p⟩
  intro e
  obtain ⟨live,p⟩ := (h m).2 e
  rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,read_later,read_later]
  have step : found (slots (extend v s a H k)) t (if s = t then S i else i) =
      S (at2 shiftPR (Aperture.PRA.P (found (slots v) t i)) s) := by
    have r := seek_map shiftPR s _ _ (fun p => shifted_key p t i s) (slots v) live
    simp only [found,slots,extend,view,sndPair]
    by_cases u : s = Z
    · rw [ite_eq_left u]; exact r
    rw [ite_eq_right u,seek_cons,ite_eq_right]
    · exact r
    rw [key_matches,fstPair,sndPair,fstPair]
    rintro ⟨eq,b⟩
    rw [ite_eq_left eq] at b
    exact Equations.nz _ b.symm
  rw [desc,step,predS,shift_slot]
  refine ⟨Equations.nz _,?_⟩
  split
  · rw [sndPair,sndPair]; exact p
  exact p

#print axioms high_flip
#print axioms high_here
#print axioms high_later
end StockSponsor.PRA.Delayed.Covariance
