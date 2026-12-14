import TMLibPA.CertifiedArithmetic
import StairCore.ObjectCon

namespace StairCore.ObjectConPA
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open StairCore.ObjectCon
set_option autoImplicit false

theorem exact_slot (j : Nat) (i a : Term) :
    slot j i a =
      boundedSlot 21 (railB j) (.succ (.mul (.succ i) (railC j))) a := rfl

def exprView : CExpr → PackedExpr
  | .var i => .var i
  | .num n => .num n
  | .pack a b => .pack (exprView a) (exprView b)

theorem exprView_term (n : Nat) (a : CExpr) : (exprView a).toTerm n = a.term n := by
  induction a with
  | var _ | num _ => rfl
  | pack a b ha hb => simp [exprView,PackedExpr.toTerm,CExpr.term,ha,hb,positivePair,pair]

theorem exprView_vars (a : CExpr) : (exprView a).vars = a.vars := by
  induction a with
  | var _ | num _ => rfl
  | pack a b ha hb => simp [exprView,PackedExpr.vars,CExpr.vars,ha,hb]

def capTerm : Term := allNumerators ((List.range 5).map railB)

theorem slot_parameter_bound (j : Nat) (h : j<5) (i : Term) (o k : Nat)
    (a : CExpr) (ha : k ∈ a.vars) (hv : 21 ∉ (a.term o).vars) :
    Derives (.imp (slot j i (a.term o)) (lex (.var (o+k)) capTerm)) := by
  have hs : railB j ∈ (List.range 5).map railB := List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩
  have hr : 21 ∉ (railB j).vars := by
    have hn : 21 ≠ 1+2*j := by omega
    simp [railB,Term.vars,hn]
  have hv' : 21 ∉ ((exprView a).toTerm o).vars := by rwa [exprView_term]
  have ha' : k ∈ (exprView a).vars := by rwa [exprView_vars]
  have h := relayed_slot_parameter_bound 21 (railB j) (.succ (.mul (.succ i) (railC j)))
    _ hs o k (exprView a) ha' hr hv'
  rwa [exprView_term,← exact_slot] at h

#print axioms slot_parameter_bound
end StairCore.ObjectConPA
