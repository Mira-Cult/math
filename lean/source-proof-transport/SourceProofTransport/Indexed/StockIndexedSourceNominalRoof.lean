import GuardedSequentEditor.Occurrence.NominalShells
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope

set_option warningAsError true
set_option autoImplicit false
namespace StockIndexedSourceNominalRoof
open Z3Source RichGentzen RichGentzen.Signed
open StockNominalShells (bracket guardsAt exBody)

theorem roofUp (a : E) (i : Nat) : (a.up i).roof=a.roof := by
  induction a generalizing i <;> simp_all [E.up,E.roof]
  split <;> rfl

theorem roofArr (a b : E) : (E.arr a b).roof=max a.roof b.roof := rfl
theorem roofDisj (a b : E) : (E.disj a b).roof=max a.roof b.roof := rfl
theorem roofIff (a b : E) : (E.iff a b).roof=max a.roof b.roof := by
  simp only [E.iff,E.roof,roofArr]
  omega

theorem roofInvariant (a : E) : a.invariant.roof=a.roof := by
  simp [E.invariant,E.up2,E.roof,roofArr,roofIff,roofUp]

theorem roofInduct (a : E) : a.induct.roof=a.roof := by
  simp [E.induct,E.roof,roofArr,roofUp]

theorem roofNumber (a : E) : a.number.roof=a.roof := by
  simp [E.number,E.roof,roofArr,roofUp,roofInvariant,roofInduct]

theorem roofEquality (s : SortTy) (a b : E) : (E.equality s a b).roof=max a.roof b.roof := by
  induction s generalizing a b with
  | nat => simp only [E.equality,E.roof,roofNumber]; omega
  | set s ih => simp [E.equality,E.roof,roofArr,roofIff,E.up2,roofUp,ih]

theorem roofGuard (s : SortTy) (a : E) : (E.guard s a).roof=a.roof := by
  cases s <;> simp [E.guard,roofEquality,roofNumber]

def FitsRoof (ν : Names) (c : Ctx) (m : Nat) : Prop :=
  ∀ s i, c.allows s=true → i<c.depth s → (ν s i).roof≤m

theorem enterPreserves (ν : Names) (c : Ctx) (m : Nat) (s : SortTy)
    (ok : FitsRoof ν c m) : FitsRoof (RichGentzen.enter ν s) (c.push s) m := by
  intro t i allowed available
  rw [Ctx.allows_push] at allowed
  rw [OpenWf.depth allowed] at available
  by_cases h : t=s
  · subst t
    cases i with
    | zero => simp [RichGentzen.enter,E.roof]
    | succ i =>
      have f : i<c.depth s := by simp [under] at available; omega
      simpa [RichGentzen.enter,roofUp] using ok s i allowed f
  · have f : i<c.depth t := by simpa [under,h] using available
    simpa [RichGentzen.enter,h,roofUp] using ok t i allowed f

theorem numPreserves {ν : Names} {c : Ctx} {m : Nat} (ok : FitsRoof ν c m)
    (a : NumTm) (w : a.wf c=true) : (RichGentzen.num ν a).roof≤m := by
  induction a with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,decide_eq_true_eq] at w
    exact ok .nat i w.1 w.2
  | zero => exact Nat.zero_le _
  | succ a ih => exact ih w
  | add a b l r | mul a b l r =>
    simp only [NumTm.wf,Bool.and_eq_true] at w
    exact Nat.max_le.mpr ⟨l w.1,r w.2⟩

theorem tmPreserves {ν : Names} {c : Ctx} {m : Nat} (ok : FitsRoof ν c m)
    (a : Tm) (w : a.wf c=true) : (RichGentzen.obj ν a).roof≤m := by
  cases a with
  | num a => exact numPreserves ok a w
  | setVar s i =>
    simp only [Tm.wf,Bool.and_eq_true,decide_eq_true_eq] at w
    exact ok (.set s) i w.1 w.2

theorem hasPreserves {ν : Names} {c : Ctx} {m : Nat} {s : SortTy}
    (ok : FitsRoof ν c m) (a : Tm) (w : a.has c s=true) : (RichGentzen.obj ν a).roof≤m :=
  tmPreserves ok a (Bool.and_eq_true_iff.mp w).1

theorem formPreserves {ν : Names} {c : Ctx} {m : Nat} (ok : FitsRoof ν c m)
    (a : Fm) (w : a.wf c=true) : (RichGentzen.form ν a).roof≤m := by
  induction a generalizing ν c with
  | bot => exact Nat.zero_le _
  | eq s a b =>
    simp only [Fm.wf,Bool.and_eq_true] at w
    simp only [RichGentzen.form,roofEquality]
    exact Nat.max_le.mpr ⟨hasPreserves ok a w.1.2,hasPreserves ok b w.2⟩
  | mem s a b =>
    simp only [Fm.wf,Bool.and_eq_true] at w
    simp only [RichGentzen.form,E.roof]
    exact Nat.max_le.mpr ⟨hasPreserves ok b w.2,hasPreserves ok a w.1.2⟩
  | neg a ih => exact ih ok w
  | imp a b l r | and a b l r | or a b l r =>
    simp only [Fm.wf,Bool.and_eq_true] at w
    simp only [RichGentzen.form,E.roof,roofArr,roofDisj]
    exact Nat.max_le.mpr ⟨l ok w.1,r ok w.2⟩
  | all s a ih | ex s a ih =>
    simp only [Fm.wf,Bool.and_eq_true] at w
    simp only [RichGentzen.form,E.ex,E.roof,roofArr,roofGuard,Nat.zero_max]
    exact ih (enterPreserves ν c m s ok) w.2

def signedRoof : Signed → Nat
  | .pos a | .neg a => a.roof

theorem boundCons (h : Signed) (C : Br) : bound (h::C)=max (signedRoof h) (bound C) := by cases h <;> rfl

theorem boundMember {h : Signed} {C : Br} (q : h∈C) : signedRoof h≤bound C := by
  induction C with
  | nil => simp at q
  | cons r d ih =>
    rw [boundCons]
    rcases List.mem_cons.mp q with rfl|tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

theorem boundAppend (A B : Br) : bound (A++B)=max (bound A) (bound B) := by
  induction A with
  | nil => simp [bound]
  | cons a A ih => rw [List.cons_append,boundCons,boundCons,ih,Nat.max_assoc]

theorem boundList {C : Br} {m : Nat} (h : ∀ r∈C, signedRoof r≤m) : bound C≤m := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons a C ih =>
    rw [boundCons]
    exact Nat.max_le.mpr ⟨h _ List.mem_cons_self,ih (fun a b=>h _ (List.mem_cons_of_mem _ b))⟩

theorem guardMember (ν : Names) (c : Ctx) (s : SortTy) (i : Nat)
    (a : c.allows s=true) (f : i<c.depth s) : .pos (E.guard s (ν s i)) ∈ guardsAt ν c := by
  unfold guardsAt
  have l : s.level<c.length := of_decide_eq_true a
  apply List.mem_flatMap.mpr
  refine ⟨s.level,List.mem_range.mpr l,?_⟩
  have e : SortTy.ofLevel s.level=s := SortTy.level_injective (SortTy.level_ofLevel _)
  rw [e]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr f,rfl⟩

theorem fitsOfGuards (ν : Names) (c : Ctx) : FitsRoof ν c (bound (guardsAt ν c)) := by
  intro s i a f
  simpa [signedRoof,roofGuard] using boundMember (guardMember ν c s i a f)

theorem bracketRoof (ν : Names) (c : Ctx) (q : Seq) (h : q.wf c=true) :
    bound (bracket ν c q)=bound (guardsAt ν c) := by
  have o := fitsOfGuards ν c
  have hh : q.ant.all (Fm.wf c)=true ∧ q.suc.all (Fm.wf c)=true :=
    Bool.and_eq_true_iff.mp h
  unfold bracket
  rw [List.append_assoc,boundAppend]
  apply Nat.max_eq_left
  apply boundList
  intro r m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
    exact formPreserves o a (List.all_eq_true.mp hh.1 a member)
  · obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
    exact formPreserves o a (List.all_eq_true.mp hh.2 a member)

theorem exRoof (ν : Names) (c : Ctx) (q : Seq) (s : SortTy) (a : Fm)
    (h : q.wf c=true) (wa : a.wf (c.push s)=true) :
    bound (neg (E.all s.level (.neg (exBody s (RichGentzen.form (RichGentzen.enter ν s) a))))
      :: bracket ν c q)=bound (guardsAt ν c) := by
  rw [boundCons,bracketRoof _ _ _ h]
  apply Nat.max_eq_right
  have fit := enterPreserves ν c _ s (fitsOfGuards ν c)
  have b := formPreserves fit a wa
  simpa [signedRoof,E.roof,exBody,StockNominalShells.G0,roofGuard] using b

#print axioms bracketRoof
#print axioms exRoof
end StockIndexedSourceNominalRoof
