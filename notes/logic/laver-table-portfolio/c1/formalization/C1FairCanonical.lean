import Lean
import C1AcyclicComplete
import C1FairLimit
namespace C1FairCanonical
open C1Interpolation C1Canonical C1FairLimit
def terms : Nat → List Term
  | 0 => [.x]
  | n+1 => let t := terms n; .x :: t.flatMap (fun a => t.map (fun b => .app a b))
theorem terms_mono (n : Nat) : ∀ t ∈ terms n, t ∈ terms (n+1) := by
  induction n with
  | zero => intro t h; simp [terms] at h ⊢; exact Or.inl h
  | succ n ih =>
    intro t h
    simp only [terms,List.mem_cons,List.mem_flatMap,List.mem_map] at h ⊢
    rcases h with h | ⟨a,ha,b,hb,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,by simpa only [terms,List.mem_cons,List.mem_flatMap,List.mem_map] using ih a ha,b,by simpa only [terms,List.mem_cons,List.mem_flatMap,List.mem_map] using ih b hb,rfl⟩
theorem terms_up {n m : Nat} (h : n ≤ m) : ∀ t ∈ terms n, t ∈ terms m := by
  induction h with
  | refl => exact fun t h => h
  | step _ ih => exact fun t ht => terms_mono _ t (ih t ht)
theorem terms_cover (t : Term) : ∃ n, t ∈ terms n := by
  induction t with
  | x => exact ⟨0,by simp [terms]⟩
  | app a b ha hb =>
    obtain ⟨n,hn⟩ := ha
    obtain ⟨m,hm⟩ := hb
    refine ⟨max n m+1,?_⟩
    simp only [terms,List.mem_cons,List.mem_flatMap,List.mem_map]
    exact Or.inr ⟨a,terms_up (Nat.le_max_left ..) _ hn,b,terms_up (Nat.le_max_right ..) _ hm,rfl⟩
def enumTerm (i : Nat) : Term :=
  ((terms (obligation i).1)[(obligation i).2]?).getD .x
theorem enumTerm_surj : Function.Surjective enumTerm := by
  intro a
  obtain ⟨n,hn⟩ := terms_cover a
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨i,hi⟩ := obligation_surj n k
  refine ⟨i,?_⟩
  unfold enumTerm
  simp only [hi,hk,Option.getD_some]
def enum : Nat → FreeLD := fun n => word (enumTerm n)
theorem enum_surj : Function.Surjective enum := by
  intro a
  induction a using Quotient.inductionOn with
  | _ t =>
    obtain ⟨i,hi⟩ := enumTerm_surj t
    exact ⟨i,congrArg word hi⟩
def fairSchedule := schedule freeMul enum
def FairC := Q freeMul fairSchedule
def fairMul := qMul freeMul free_ld fairSchedule
def fairIncl := qIncl freeMul fairSchedule
theorem fairness : Fair freeMul fairSchedule := schedule_fair freeMul enum enum_surj
theorem fairC_elementary {n : Nat} (f : C1Elementarity.Formula n) (z : FairC) (g : Fin n → FairC) :
    C1Elementarity.Formula.sat fairMul (C1Elementarity.applyEnv fairMul z g) f ↔
    C1Elementarity.Formula.sat fairMul g f :=
  countable_elementary freeMul free_ld C1AcyclicComplete.free_cancellation enum enum_surj f z g
theorem fairIncl_inj (i : Nat) : Function.Injective (fairIncl i) :=
  scheduled_base_embedding freeMul C1AcyclicComplete.free_cancellation enum i
theorem fairC_countable : ∃ e : Nat → FairC, Function.Surjective e :=
  ⟨limitEnum freeMul enum,limitEnum_surj freeMul enum enum_surj⟩
#print axioms enum_surj
#print axioms fairC_elementary
#print axioms fairIncl_inj
#print axioms fairC_countable
end C1FairCanonical

