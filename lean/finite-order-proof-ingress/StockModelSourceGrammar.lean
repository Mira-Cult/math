import StockPRAActualTable
import StockSponsorOriginalRawProof
import StockPRAStackGo

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelSourceGrammar
open Bridge Code
open StockSponsorSourceWordCheck (Kind Rule parsePR gateSlots gates dispatch checkAt clauses)
open StockWordFields (const_model field_model push_model tailN)
open StockStackGo (field_fit)
open StockPairRaw (mass_strict head_zero tail_zero)
open StockActualTable (rows result result_at prior_exact)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRArithmetic (field)

variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def Parsed (k : Kind) (w : M) : Prop := at1 (parsePR k) w = O

def SlotType : StockSponsorSourceWordCheck.Slot → M → Prop
  | .scalar,_ => True
  | .paCode,w => w <ₚ lit 6
  | .child k,w => Parsed k w

def Slots (w : M) : Nat → List StockSponsorSourceWordCheck.Slot → Prop
  | _,[] => True
  | i,k::ks => SlotType k (StockWordFields.nth w i) ∧ Slots w (i+1) ks

noncomputable def pickModel (t : M) : List Rule → Option (List StockSponsorSourceWordCheck.Slot)
  | [] => none
  | (j,l)::ls => if t = lit j then some l else pickModel t ls

theorem diff_strict (a b : M) : b ⊖ₚ a ≠ Z ↔ a <ₚ b := by
  constructor
  · intro h
    have q := addBack b a h
    rw [← pos h,addSucc] at q
    change S a ≤ₚ b
    rw [← q,← addS]
    exact leParts' _ _
  · intro h
    rw [ltDiff h]
    exact Equations.nz _

theorem nth_le (w : M) (i : Nat) : StockWordFields.nth w i ≤ₚ w := by
  by_cases e : w = Z
  · rw [e]
    have z : StockWordFields.nth (Z : M) i = Z := by
      have t : tailN i (Z:M) = Z := by induction i <;> simp_all only [tailN,tail_zero]
      rw [StockWordFields.nth,t,head_zero]
    rw [z]
    exact leR _
  · exact leTrans (field_fit i w) (leTrans (leStep _) (mass_strict (i+1) w e))

theorem nth_payload_lower (tag payload : M) (i : Nat) :
    S (StockWordFields.nth payload i) ≤ₚ consN tag payload :=
  leTrans (leSucc (nth_le payload i)) (consGrows _ _)

theorem gateSlots_exact {k : Nat} (h t p : PR k) (v : Fin k → M)
    (table : eval t v = rows StockSponsorSourceWordCheck.step (eval h v))
    (low : ∀ i, S (StockWordFields.nth (eval p v) i) ≤ₚ eval h v) (i : Nat) (ls : List StockSponsorSourceWordCheck.Slot) (yes : PR k) :
    eval (gateSlots h t p i ls yes) v =
      if Slots (eval p v) i ls then eval yes v else Z := by
  induction ls generalizing i with
  | nil => rw [gateSlots,Slots,ite_eq_left True.intro]
  | cons q qs ih =>
    cases q with
    | scalar =>
      rw [gateSlots,ih]
      simp only [Slots,SlotType,true_and]
    | paCode =>
      unfold gateSlots
      rw [ltIf,chooseE,subE,const_model,field_model,ih,Equations.zero]
      have e := (diff_strict (StockWordFields.nth (eval p v) i) (lit 6))
      by_cases fit : StockWordFields.nth (eval p v) i <ₚ lit 6
      · rw [condNZ (e.mpr fit)]
        simp only [Slots,SlotType,fit,true_and]
      · have zero : lit 6 ⊖ₚ StockWordFields.nth (eval p v) i = Z := by
          by_cases h : lit 6 ⊖ₚ StockWordFields.nth (eval p v) i = Z
          · exact h
          · exact False.elim (fit (e.mp h))
        rw [zero,condZ]
        simp only [Slots,SlotType,fit,false_and,ite_false]
    | child c =>
      unfold gateSlots
      change eval (eqIf (field (StockIndexedUnifiedPRTable.priorPR h (field p i) t) c.index)
        (StockIndexedUnifiedPRPaintThin.constant 1) (gateSlots h t p (i+1) qs yes) .zero) v = _
      have old := prior_exact StockSponsorSourceWordCheck.step h (field p i) t v table (by rw [field_model]; exact low i)
      have ref : eval (field (StockIndexedUnifiedPRTable.priorPR h (field p i) t) c.index) v =
          at1 (parsePR c) (StockWordFields.nth (eval p v) i) := by
        rw [field_model,old,field_model]
        unfold at1 parsePR
        rw [field_model,oneE,Equations.proj]
        rfl
      by_cases e : Parsed c (StockWordFields.nth (eval p v) i)
      · have ht : eval (field (StockIndexedUnifiedPRTable.priorPR h (field p i) t) c.index) v =
            eval (StockIndexedUnifiedPRPaintThin.constant 1) v := by
          rw [ref,const_model]
          exact e
        rw [eqIfSame _ _ _ _ _ ht,ih]
        simp only [Slots,SlotType,e,true_and]
      · have ht : eval (field (StockIndexedUnifiedPRTable.priorPR h (field p i) t) c.index) v ≠
            eval (StockIndexedUnifiedPRPaintThin.constant 1) v := by
          rw [ref,const_model]
          exact e
        rw [eqIfDiff _ _ _ _ _ ht,Equations.zero]
        simp only [Slots,SlotType,e,false_and,ite_false]

theorem gates_exact {k : Nat} (h t p : PR k) (v : Fin k → M)
    (table : eval t v = rows StockSponsorSourceWordCheck.step (eval h v))
    (low : ∀ i, S (StockWordFields.nth (eval p v) i) ≤ₚ eval h v) (ls : List StockSponsorSourceWordCheck.Slot) :
    eval (gates h t p ls) v = O ↔
      at1 lenPR (eval p v) = lit ls.length ∧ Slots (eval p v) 0 ls := by
  unfold gates
  by_cases e : at1 lenPR (eval p v) = lit ls.length
  · have same : eval (one lenPR p) v = eval (StockIndexedUnifiedPRPaintThin.constant ls.length) v := by
      rw [oneE,const_model,e]
    rw [eqIfSame _ _ _ _ _ same,gateSlots_exact h t p v table low,const_model]
    by_cases s : Slots (eval p v) 0 ls
    · rw [ite_eq_left s]
      exact ⟨fun _ => ⟨e,s⟩,fun _ => rfl⟩
    · rw [ite_eq_right s]
      exact ⟨fun q => False.elim (Equations.nz _ q.symm),fun h => False.elim (s h.2)⟩
  · have ne : eval (one lenPR p) v ≠ eval (StockIndexedUnifiedPRPaintThin.constant ls.length) v := by
      rw [oneE,const_model]; exact e
    rw [eqIfDiff _ _ _ _ _ ne,Equations.zero]
    exact ⟨fun q => False.elim (Equations.nz _ q.symm),fun h => False.elim (e h.1)⟩

theorem dispatch_exact {k : Nat} (h t tag p : PR k) (v : Fin k → M)
    (table : eval t v = rows StockSponsorSourceWordCheck.step (eval h v))
    (low : ∀ i, S (StockWordFields.nth (eval p v) i) ≤ₚ eval h v) (rs : List Rule) :
    eval (dispatch h t tag p rs) v = O ↔
      match pickModel (eval tag v) rs with
      | none => False
      | some ls => at1 lenPR (eval p v) = lit ls.length ∧ Slots (eval p v) 0 ls := by
  induction rs with
  | nil =>
    rw [dispatch,pickModel,Equations.zero]
    exact ⟨fun q => Equations.nz _ q.symm,False.elim⟩
  | cons x xs ih =>
    rcases x with ⟨j,ls⟩
    rw [dispatch,pickModel]
    by_cases e : eval tag v = lit j
    · have a : eval tag v = eval (StockIndexedUnifiedPRPaintThin.constant j) v := by rw [const_model]; exact e
      rw [eqIfSame _ _ _ _ _ a,ite_eq_left e]
      exact gates_exact _ _ _ _ table low _
    · have a : eval tag v ≠ eval (StockIndexedUnifiedPRPaintThin.constant j) v := by rw [const_model]; exact e
      rw [eqIfDiff _ _ _ _ _ a,ite_eq_right e]
      exact ih

theorem read_lane (k : Kind) (w : M) :
    at1 (parsePR k) w = StockWordFields.nth (result StockSponsorSourceWordCheck.step w) k.index := by
  unfold at1 parsePR
  rw [field_model,oneE,Equations.proj]
  rfl

theorem lane_step (k : Kind) (w t : M) :
    StockWordFields.nth (at2 StockSponsorSourceWordCheck.step w t) k.index =
      at2 (checkAt (.proj 0) (.proj 1) k) w t := by
  let v := push w (push t Fin.elim0)
  change StockWordFields.nth (eval StockSponsorSourceWordCheck.step v) k.index = eval (checkAt (.proj 0) (.proj 1) k) v
  cases k <;>
    simp only [StockSponsorSourceWordCheck.step,Kind.index,List.foldr_cons,List.foldr_nil,push_model,Equations.zero,StockWordFields.nth,tailN,
      headCons,tailCons]

theorem proof_node (t p : M) :
    Parsed .proof (consN t p) ↔
      match pickModel t (clauses .proof) with
      | none => False
      | some ls => at1 lenPR p = lit ls.length ∧ Slots p 0 ls := by
  let w := consN t p
  let a := push w (push (rows StockSponsorSourceWordCheck.step w) Fin.elim0)
  have a0 : a 0 = w := rfl
  have a1 : a 1 = rows StockSponsorSourceWordCheck.step w := rfl
  unfold Parsed
  rw [read_lane,result_at,lane_step]
  change eval (checkAt (.proj 0) (.proj 1) .proof) a = O ↔ _
  unfold checkAt
  rw [chooseE,Equations.proj,a0]
  have nz : w ≠ Z := Equations.nz _
  rw [condNZ nz]
  have tt : eval (one first (one pred (.proj 0))) a = t := by
    rw [oneE,oneE,Equations.proj,a0]
    exact headCons _ _
  have pp : eval (one second (one pred (.proj 0))) a = p := by
    rw [oneE,oneE,Equations.proj,a0]
    exact tailCons _ _
  have href : eval (PR.proj 0) a = w := by rw [Equations.proj,a0]
  have rt : eval (PR.proj 1) a = rows StockSponsorSourceWordCheck.step (eval (PR.proj 0) a) := by
    rw [Equations.proj,a1,href]
  have bound (i : Nat) : S (StockWordFields.nth (eval (one second (one pred (.proj 0))) a) i) ≤ₚ eval (PR.proj 0) a := by
    rw [pp,href]
    exact nth_payload_lower _ _ _
  rw [dispatch_exact _ _ _ _ _ rt bound,tt,pp]

#print axioms proof_node

def vec : List M → M
  | [] => Z
  | a::w => consN a (vec w)

theorem exact_payload (n : Nat) (p : M) (h : at1 lenPR p = lit n) :
    ∃ xs : List M, xs.length = n ∧ vec xs = p := by
  induction n generalizing p with
  | zero =>
    have e : p = Z := StockActualTable.length_empty p |>.mp h
    exact ⟨[],rfl,e.symm⟩
  | succ n ih =>
    have nz : p ≠ Z := by
      intro e
      rw [e,StockActualTable.length_zero] at h
      exact Equations.nz _ h.symm
    rw [← StockPairRaw.cons_eta p nz,StockActualTable.length_cons] at h
    obtain ⟨rs,j,k⟩ := ih (tail p) (Equations.inj _ _ h)
    exact ⟨head p :: rs, congrArg Nat.succ j, by rw [vec,k,StockPairRaw.cons_eta p nz]⟩

omit [Model M] in
theorem pick_list (w : M) (rs : List Rule) (ls : List StockSponsorSourceWordCheck.Slot)
    (q : pickModel w rs = some ls) : ∃ i, (i,ls) ∈ rs ∧ w = lit i := by
  induction rs with
  | nil => rw [pickModel] at q; cases q
  | cons r rs ih =>
    rcases r with ⟨i,s⟩
    rw [pickModel] at q
    by_cases m : w = lit i
    · rw [ite_eq_left m] at q
      have e := Option.some.inj q
      subst s
      exact ⟨i,List.mem_cons_self ..,m⟩
    · rw [ite_eq_right m] at q
      obtain ⟨j,h,e⟩ := ih q
      exact ⟨j,List.mem_cons_of_mem _ h,e⟩

theorem cannot_zero : ¬ Parsed .proof (Z : M) := by
  unfold Parsed
  rw [read_lane,result_at,lane_step]
  unfold at2 checkAt
  rw [chooseE,Equations.proj]
  change cond Z _ _ ≠ O
  rw [condZ,Equations.zero]
  exact fun h => Equations.nz _ h.symm

/-- Genuine one-level source syntax, including exact field count,
original clause and model-valued recursive parser success on children. -/
theorem original_proof_case (w : M) (ok : Parsed .proof w) :
    ∃ tag : Nat, ∃ ls : List StockSponsorSourceWordCheck.Slot, ∃ xs : List M,
      (tag,ls) ∈ clauses .proof ∧ xs.length = ls.length ∧
      w = consN (lit tag) (vec xs) ∧ Slots (vec xs) 0 ls := by
  have nz : w ≠ Z := fun e => cannot_zero (e ▸ ok)
  have q := (proof_node (head w) (tail w)).mp ((StockPairRaw.cons_eta w nz).symm ▸ ok)
  cases c : pickModel (head w) (clauses .proof) with
  | none => rw [c] at q; exact False.elim q
  | some ls =>
    rw [c] at q
    obtain ⟨tag,mem,which⟩ := pick_list _ _ _ c
    obtain ⟨xs,size,v⟩ := exact_payload ls.length (tail w) q.1
    refine ⟨tag,ls,xs,mem,size,?_,v.symm ▸ q.2⟩
    conv => rhs; rw [← which,v]
    exact (StockPairRaw.cons_eta w nz).symm

#print axioms original_proof_case

end Aperture.PRA.StockModelSourceGrammar
