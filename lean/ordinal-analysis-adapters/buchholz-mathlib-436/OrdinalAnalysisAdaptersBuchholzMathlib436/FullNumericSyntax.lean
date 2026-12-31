import OrdinalAnalysisAdaptersBuchholzMathlib436.FullImage
import ParameterFreeReadersCoding.BuchholzLegality
set_option autoImplicit false
namespace ClassicalBuchholz.FullNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ClassicalBuchholz

abbrev Term := ParameterFreeReaders.Buchholz.Term
abbrev Raw := ParameterFreeReaders.Buchholz.Term
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)

def tag : Nat → WithTop Nat
  | 0 => ⊤
  | n+1 => n

def tagCode : WithTop Nat → Nat
  | ⊤ => 0
  | (n : Nat) => n+1

theorem tagCode_tag (n : Nat) : tagCode (tag n)=n := by cases n <;> rfl

theorem tag_tagCode (n : WithTop Nat) : tag (tagCode n)=n := by cases n <;> rfl

def tagLT (i j : Nat) : Prop := i≠0 ∧ (j=0 ∨ i<j)
instance (i j : Nat) : Decidable (tagLT i j) := inferInstanceAs (Decidable (i≠0 ∧ (j=0 ∨ i<j)))

theorem tagLT_iff (i j : Nat) : tagLT i j ↔ tag i < tag j := by
  cases i <;> cases j <;> simp [tagLT,tag]

theorem tag_injective {i j : Nat} (h : tag i=tag j) : i=j := by
  rw [←tagCode_tag i,←tagCode_tag j,h]

def liftTerm : Raw → Indexed.Term (WithTop Nat)
  | .zero => .zero
  | .cons i a t => .cons (tag i) (liftTerm a) (liftTerm t)

def lowerTerm : Indexed.Term (WithTop Nat) → Raw
  | .zero => .zero
  | .cons i a t => .cons (tagCode i) (lowerTerm a) (lowerTerm t)

theorem lift_lower (t : Indexed.Term (WithTop Nat)) : liftTerm (lowerTerm t)=t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [liftTerm,lowerTerm,tag_tagCode,ia,it]

theorem lower_lift (t : Raw) : lowerTerm (liftTerm t)=t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [liftTerm,lowerTerm,tagCode_tag,ia,it]

theorem lift_injective {a b : Raw} (h : liftTerm a=liftTerm b) : a=b := by
  rw [←lower_lift a,←lower_lift b,h]

def before (a b : Raw) : Bool := Indexed.before (liftTerm a) (liftTerm b)
def LT (a b : Raw) : Prop := Indexed.LT (liftTerm a) (liftTerm b)

theorem before_iff (a b : Raw) : before a b=true ↔ LT a b := Indexed.before_iff _ _
theorem irrefl (a : Raw) : ¬LT a a := Indexed.irrefl _

theorem before_cons (i j : Nat) (a b t u : Raw) :
    before (.cons i a t) (.cons j b u)=
      (if tagLT i j then true else if i≠j then false else
       if before a b then true else if a=b then before t u else false) := by
  have ie : tag i=tag j ↔ i=j := ⟨tag_injective,congrArg tag⟩
  have ae : liftTerm a=liftTerm b ↔ a=b := ⟨lift_injective,congrArg liftTerm⟩
  simp [before,liftTerm,Indexed.before,←tagLT_iff,ie,ae]

def G (i : Nat) : Raw → List Raw
  | .zero => []
  | .cons j a t => (if tagLT j i then [] else a::G i a) ++ G i t

theorem G_lift (i : Nat) (t : Raw) : (G i t).map liftTerm=Indexed.G (tag i) (liftTerm t) := by
  induction t with
  | zero => rfl
  | cons j a t ia it => by_cases h : tagLT j i <;> simp [G,Indexed.G,liftTerm,←tagLT_iff,h,ia,it]

def O (i : Nat) (t : Raw) : Prop := ∀ u∈G i t, LT u t

theorem O_lift (i : Nat) (t : Raw) : O i t ↔ Indexed.O (tag i) (liftTerm t) := by
  unfold O Indexed.O
  rw [←G_lift]
  constructor
  · intro h u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact h v hv
  · intro h u hu
    exact h _ (List.mem_map_of_mem hu)

def headLE (i : Nat) (a : Raw) : Raw → Prop
  | .zero => True
  | .cons j b _ => tagLT j i ∨ (j=i ∧ (LT b a ∨ b=a))

theorem headLE_lift (i : Nat) (a t : Raw) : headLE i a t ↔ Indexed.headLE (tag i) (liftTerm a) (liftTerm t) := by
  cases t with
  | zero => trivial
  | cons j b t =>
    simp [headLE,Indexed.headLE,liftTerm,←tagLT_iff,LT,
      show tag j=tag i ↔ j=i from ⟨tag_injective,congrArg tag⟩,
      show liftTerm b=liftTerm a ↔ b=a from ⟨lift_injective,congrArg liftTerm⟩]

def Legal : Raw → Prop
  | .zero => True
  | .cons i a t => Legal a ∧ Legal t ∧ O i a ∧ headLE i a t

theorem Legal_lift (t : Raw) : Legal t ↔ Indexed.Legal (liftTerm t) := by
  induction t with
  | zero => trivial
  | cons i a t ia it => simp [Legal,Indexed.Legal,liftTerm,ia,it,O_lift,headLE_lift]

def tagIf {n : Nat} (a b yes no : PR n) : PR n :=
  chooseZero a no (chooseZero b yes (ltIf a b yes no))

theorem tagIfRun {n : Nat} (a b yes no : PR n) (xs : Fin n→Nat) :
    (tagIf a b yes no).eval xs = if tagLT (a.eval xs) (b.eval xs) then yes.eval xs else no.eval xs := by
  simp only [tagIf,runChoose,runLt]
  by_cases ha : a.eval xs=0
  · simp [ha,tagLT]
  · by_cases hb : b.eval xs=0 <;> simp [ha,hb,tagLT]

#print axioms tagLT_iff
#print axioms Legal_lift
#print axioms before_cons
#print axioms tagIfRun
end ClassicalBuchholz.FullNumeric
