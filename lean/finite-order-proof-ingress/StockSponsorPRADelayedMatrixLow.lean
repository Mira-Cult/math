import StockSponsorPRADelayedMatrixLines
/-!
**Search terms** · EqSubst | QF invariant | Matrix.low | arithmetic covariance | checked lines | weakening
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

open Linked (Keeps keeps_self)
variable {R : M → M → M → M → Prop}

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockNatMatrixCov (Cell)
open Static (Rep)
open StockModelEmptyGuardRoster (binary_m)
variable {X : Type} {u : X → Nat} {g : X → Cell}
variable {D H C : M}

variable {v s t i a k : M}
open Anchored (mapAtM mapAt_length mapAt_lookup)

def lhs (v s i : M) := readName (lscope v) s i
def rhs (v s i : M) := readName (rscope v) s i

def Low (v C s i : M) := F v = Z →
  (s = Z → i <ₚ size (cells v) ∧ CellOK C (lhs v Z i) (rhs v Z i) (valAtM i (cells v))) ∧
  (s ≠ Z → lhs v s i = rhs v s i ∧ memM (sPosM (guard s (lhs v s i))) C = O)

theorem low_push (e : Keeps C H) (h : Low v C s i) : Low v H s i := by
  intro m
  exact ⟨fun z => ⟨((h m).1 z).1,((h m).1 z).2.weaken e⟩,
    fun z => ⟨((h m).2 z).1,e.mem ((h m).2 z).2⟩⟩

theorem rev_cells (v w : M) : cells (rev v w) = mapAtM (Static.binary twists) (cells v) w := by
  simp only [rev,view,cells,sndPair,fstPair,mapAtM]

theorem low_flip (f : M) (h : Low v C s i) : Low (reverse f v C) C s i := by
  unfold reverse
  intro m
  rw [rev,view,fstPair] at m
  constructor
  · intro z
    obtain ⟨lt,ok⟩ := (h m).1 z
    rw [rev_cells,lhs,rhs,(rev_scopes ..).1,(rev_scopes ..).2,mapAt_lookup _ _ lt,flip_cell]
    refine ⟨?_,ok.flip⟩
    rw [size,mapAt_length]
    exact lt
  intro nz
  obtain ⟨eq,mem⟩ := (h m).2 nz
  unfold lhs rhs at *
  rw [(rev_scopes ..).1,(rev_scopes ..).2,← eq]
  exact ⟨rfl,mem⟩

theorem IssuedAt.mem (h : IssuedAt s a H k) :
    memM (sPosM (guard s a)) H = O := by
  rw [← h.2.2]
  exact Anchored.original_membership h.2.1

theorem extend_cells (v s a H k : M) :
    cells (extend v s a H k) =
      if s = Z then consN (self a (size H ⊖ₚ k)) (cells v) else cells v := by
  simp only [extend,view,cells,fstPair,sndPair]

theorem low_here (v : M) (h : IssuedAt s a H k) : Low (extend v s a H k) H s Z := by
  intro _
  have mem := h.mem
  constructor
  · intro e
    subst s
    rw [extend_cells,ite_eq_left rfl,size_cons,valAtM_cons_Z,lhs,rhs,
      (extend_scopes ..).1,(extend_scopes ..).2,held,held,Numeric.read_head,Numeric.read_head]
    rw [Numeric.guard,condZ] at mem
    exact ⟨leSucc (leZ _),self_ok _ mem⟩
  intro _
  rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,held,held,Numeric.read_head,Numeric.read_head]
  exact ⟨rfl,mem⟩

theorem read_later (s t a b i : M) :
    readName (held s a b) t (if s = t then S i else i) = readName b t i := by
  by_cases e : s = t
  · subst t; rw [ite_eq_left rfl,held,Numeric.read_tail]
  rw [ite_eq_right e,held,read_skip _ _ _ _ _ e]

theorem low_later (s a k : M) (h : Low v H t i) :
    Low (extend v s a H k) H t (if s = t then S i else i) := by
  intro m
  rw [extend,view,fstPair] at m
  constructor
  · intro z
    subst t
    obtain ⟨lt,ok⟩ := (h m).1 rfl
    rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,read_later,read_later,extend_cells]
    by_cases e : s = Z
    · rw [ite_eq_left e,ite_eq_left e,size_cons,valAtM_cons_S]
      exact ⟨leSucc lt,ok⟩
    rw [ite_eq_right e,ite_eq_right e]
    exact ⟨lt,ok⟩
  intro nz
  rw [lhs,rhs,(extend_scopes ..).1,(extend_scopes ..).2,read_later,read_later]
  exact (h m).2 nz

#print axioms low_push
#print axioms low_flip
#print axioms low_here
#print axioms low_later
end StockSponsor.PRA.Delayed.Covariance
