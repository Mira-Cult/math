import SourceProofTransport.Sponsor.StockSponsorExposure
/-!
**Search terms** · exact successful exposure | arbitrary finish continuation |
oriented lower arithmetic | restored NatView | reverse prefix composition |
retained natural relation tree
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
open StockSealedRelationTermSelf (Desc NatTerm Mode Request Sketch NumSupport NatView)
open StockScopedLinkedNumber (Basis Layout prepareNumber)
open Numerals (Term)

open Relate

namespace Relate

open StockSealedRelationTermSelf (expose FinishNat natRefute)

theorem trace (d : Desc) (i : Nat) (C : Br) (f : FinishNat) {p : Tree}
    (h : expose d i C f = some p) :
    let e := showNat (project d) false
    ∃ v t, f (e.1.2 ++ C) v = some t ∧ e.2 = view v ∧ p = plugTree e.1 t := by
  induction d generalizing i C f p with
  | read x y j =>
    rw [expose] at h
    split at h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨t,hit,g⟩ := h
      exact ⟨_,t,hit,rfl,(Option.some.inj g).symm⟩
    · contradiction
  | natSelf x j =>
    rw [expose] at h
    split at h
    · exact ⟨_,p,h,rfl,rfl⟩
    · contradiction
  | natTermSelf z =>
    rw [expose] at h
    exact ⟨_,p,h,by simp only [showNat,project,view,aid,shift,alone,held,term_value],rfl⟩
  | natLink x y j k r =>
    rw [expose] at h
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;>
      split at h <;> first | contradiction | exact ⟨_,p,h,rfl,rfl⟩
  | diagonal => rw [expose] at h; contradiction
  | sym d ih =>
    rw [expose] at h
    obtain ⟨v,t,e,eq,p⟩ := ih _ _ _ h
    simp only [project,showNat,flipView,eq,view]
    exact ⟨_,t,e,rfl,p⟩
  | trans d e ih jh =>
    rw [expose] at h
    obtain ⟨v,q,g,ve,hq⟩ := ih _ _ _ h
    obtain ⟨u,t,g',ue,ht⟩ := jh _ _ _ g
    simp only [project,showNat,sequence,List.append_assoc,ue,ve,view]
    refine ⟨_,t,g',?_,?_⟩
    · simp only [aid_up]
    · rw [hq,ht]
      simp only [plugTree,List.foldr_append]

def good : Mode → Bool
  | .good => true
  | .relation => false

theorem nat_ok {k : Nat} {r : Request} {x y : E} {p : Tree}
    (e : r.d.ends = some (x,y)) (h : natRefute k r x y = some p) :
    nat false (good r.mode) (project r.d) r.roof = p := by
  unfold natRefute at h
  obtain ⟨v,t,ft,ve,pt⟩ := trace _ _ _ _ h
  simp only [nat,endpoints e,ve,pt]
  congr 1
  split at ft
  case isTrue => contradiction
  cases m : r.mode with
  | good =>
    rw [m] at ft
    exact supply_eq ft
  | relation =>
    rw [m] at ft
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ft
    obtain ⟨p,hp,q,hq,last⟩ := ft
    have ep := supply_eq hp
    have eq := supply_eq hq
    rw [aid_up] at ep eq
    simpa only [finish,good,Bool.false_eq_true,ite_false,view,ep,eq] using!
      (Option.some.inj last)

#print axioms trace
#print axioms nat_ok

end Relate
end StockSponsor.Static
