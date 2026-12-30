import SourceProofTransport.Sponsor.StockSponsorComparison
import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceArena
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles

/-!
**Search terms** · faithful Bill coding | primitive recursive comparison |
closures with captures | finite word | syntax bound

The code is a prefix tree on the existing tuple and list codes. The same
tags can be used for different sorts. Arg and Plan have disjoint tags
so one substitution engine can handle both.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Number
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRScaffold
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectNode inspectVec
  matchTag matchTagRun valueRun unaryExact)
open StockIndexedUnifiedPRSourceArena (vecInjective nodeEq)
open StockIndexedUnifiedPRTable (triLower)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)


mutual
def arg : Arg → Nat
  | .slot i => nodeCode 0 [i]
  | .unit => nodeCode 1 []
  | .pair x y => nodeCode 2 [arg x,arg y]
  | .fn p => nodeCode 3 [plan p]
  | .one p x => nodeCode 4 [plan p,arg x]
  | .two p x y => nodeCode 5 [plan p,arg x,arg y]
def plan : Plan → Nat
  | .stop => nodeCode 6 []
  | .reserve p => nodeCode 7 [plan p]
  | .both r p q => nodeCode 8 [r.toNat,plan p,plan q]
  | .use f x => nodeCode 9 [arg f,arg x]
  | .push x p => nodeCode 10 [arg x,plan p]
  | .route is p => nodeCode 11 [vec is,plan p]
  | .split p => nodeCode 12 [plan p]
end

mutual
def value : V → Nat
  | .unit => 0
  | .pair l r => nodeCode 1 [value l,value r]
  | .fn p g => nodeCode 2 [plan p,store g]
def store : Store → Nat
  | [] => 0
  | x::g => encode (value x) (store g) + 1
end

def bill : Bill → Nat
  | .zero => 0
  | .cap b => nodeCode 1 [bill b]
  | .both r b c => nodeCode 2 [r.toNat,bill b,bill c]
  | .apply f x => nodeCode 3 [value f,value x]

def markWord (a : Mark) := nodeCode 4 [bill a.bill,a.offset,a.debt]

def optionBill : Option Bill → Nat
  | none => 0
  | some b => bill b + 1

theorem store_vec (g : Store) : store g = vec (g.map value) := by
  induction g <;> simp_all [store,vec]

theorem lookup (g : Store) (i : Nat) : inspectWord (store g) i = value (get g i) := by
  rw [store_vec,inspectVec,List.getElem?_map,get]
  cases g[i]? <;> rfl

theorem bit_eq {r s : Bool} : r.toNat = s.toNat ↔ r = s := by
  cases r <;> cases s <;> decide

theorem vec_eq {x y : List Nat} : vec x = vec y ↔ x = y :=
  ⟨fun h => vecInjective h,congrArg vec⟩

theorem node_pos {n xs} : nodeCode n xs ≠ 0 := Nat.succ_ne_zero _

mutual
theorem arg_inj (x y : Arg) (e : arg x = arg y) : x = y := by
  cases x <;> cases y <;> simp [arg,nodeEq] at e ⊢
  · exact e
  · exact ⟨arg_inj _ _ e.1,arg_inj _ _ e.2⟩
  · exact plan_inj _ _ e
  · exact ⟨plan_inj _ _ e.1,arg_inj _ _ e.2⟩
  · exact ⟨plan_inj _ _ e.1,arg_inj _ _ e.2.1,arg_inj _ _ e.2.2⟩
termination_by structural x

theorem plan_inj (x y : Plan) (e : plan x = plan y) : x = y := by
  cases x <;> cases y <;> simp [plan,nodeEq,bit_eq,vec_eq] at e ⊢
  · exact plan_inj _ _ e
  · exact ⟨e.1,plan_inj _ _ e.2.1,plan_inj _ _ e.2.2⟩
  · exact ⟨arg_inj _ _ e.1,arg_inj _ _ e.2⟩
  · exact ⟨arg_inj _ _ e.1,plan_inj _ _ e.2⟩
  · exact ⟨e.1,plan_inj _ _ e.2⟩
  · exact plan_inj _ _ e
termination_by structural x
end

mutual
theorem value_inj (x y : V) (e : value x = value y) : x = y := by
  cases x <;> cases y <;> simp [value,nodeEq,node_pos,Ne.symm node_pos] at e ⊢
  · exact ⟨value_inj _ _ e.1,value_inj _ _ e.2⟩
  · exact ⟨plan_inj _ _ e.1,store_inj _ _ e.2⟩
termination_by structural x

theorem store_inj (g h : Store) (e : store g = store h) : g = h := by
  cases g <;> cases h <;> simp [store] at e ⊢
  have same := congrArg decode e
  rw [decoded,decoded,Prod.mk.injEq] at same
  exact ⟨value_inj _ _ same.1,store_inj _ _ same.2⟩
termination_by structural g
end

theorem bill_inj (x y : Bill) (e : bill x = bill y) : x = y := by
  induction x generalizing y <;> cases y <;>
    simp [bill,nodeEq,node_pos,Ne.symm node_pos,bit_eq] at e ⊢
  · exact (by apply_assumption; exact e)
  · exact ⟨e.1,by apply_assumption; exact e.2.1,by apply_assumption; exact e.2.2⟩
  · exact ⟨value_inj _ _ e.1,value_inj _ _ e.2⟩

theorem mark_inj {x y : Mark} (e : markWord x = markWord y) : x = y := by
  cases x; cases y
  simp [markWord,nodeEq] at e ⊢
  exact ⟨bill_inj _ _ e.1,e.2⟩

theorem option_eq {x y : Option Bill} : optionBill x = optionBill y ↔ x = y := by
  cases x <;> cases y <;> simp [optionBill]
  exact ⟨bill_inj _ _,congrArg bill⟩

theorem cons_lower (x : Nat) (xs : List Nat) : x + vec xs + 1 ≤ vec (x::xs) := by
  rw [vec,encode]
  have := triLower (x+vec xs)
  omega

theorem one_lower (tag x : Nat) : x+1 ≤ nodeCode tag [x] := by
  have h := cons_lower tag [x]
  have j := cons_lower x []
  change _ ≤ vec [tag,x]
  omega

theorem two_lower (tag x y : Nat) : x+y+1 ≤ nodeCode tag [x,y] := by
  have h := cons_lower tag [x,y]
  have j := cons_lower x [y]
  have a := cons_lower y []
  change _ ≤ vec [tag,x,y]
  omega

theorem three_lower (tag x y z : Nat) : x+y+z+1 ≤ nodeCode tag [x,y,z] := by
  have h := cons_lower tag [x,y,z]
  have j := cons_lower x [y,z]
  have a := cons_lower y [z]
  have b := cons_lower z []
  change _ ≤ vec [tag,x,y,z]
  omega

#print axioms bill_inj
#print axioms mark_inj

end StockSponsor.Number
