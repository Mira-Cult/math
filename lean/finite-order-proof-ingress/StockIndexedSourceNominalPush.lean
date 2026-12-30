import SourceProofTransport.Indexed.StockIndexedSourceNominalRoof
import GuardedSequentEditor.Occurrence.Envelope

set_option warningAsError true
set_option autoImplicit false
namespace StockIndexedSourceNominalPush
open Z3Source RichGentzen RichGentzen.Signed
open StockIndexedSourceNominalRoof
open StockTheoryLeafEnvelope (Root Binder Cursor nominal move moveWith seek)
open StockNominalShells (guardsAt push bracket)
open Z3Source.OpenWf (checked)

theorem guardShape {ν : Names} {c : Ctx} {r : Signed} (h : r∈guardsAt ν c) :
    ∃ s i, c.allows s=true ∧ i<c.depth s ∧ r=.pos (E.guard s (ν s i)) := by
  unfold guardsAt at h
  obtain ⟨l,w,x⟩ := List.mem_flatMap.mp h
  obtain ⟨i,y,e⟩ := List.mem_map.mp x
  refine ⟨SortTy.ofLevel l,i,?_,List.mem_range.mp y,e.symm⟩
  have b := List.mem_range.mp w
  simpa [Ctx.allows,SortTy.level_ofLevel] using b

theorem pushRoof (ν : Names) (c : Ctx) (s : SortTy) (n : Nat) (allows : c.allows s=true) :
    bound (guardsAt (push ν s (.p s.level n)) (c.push s))=max (n+1) (bound (guardsAt ν c)) := by
  let old := bound (guardsAt ν c)
  let new := bound (guardsAt (push ν s (.p s.level n)) (c.push s))
  have nn : n+1≤new := by
    have b : 0 < (c.push s).depth s := by rw [OpenWf.depth allows]; simp [under]
    have m := guardMember (push ν s (.p s.level n)) (c.push s) s 0 (by rw [Ctx.allows_push]; exact allows) b
    simpa [new,signedRoof,roofGuard,push,E.roof] using boundMember m
  have before : old≤new := by
    apply boundList
    intro h e
    obtain ⟨t,i,ok,lower,rfl⟩ := guardShape e
    have b := fitsOfGuards (push ν s (.p s.level n)) (c.push s)
    have pay : (c.push s).allows t=true := by rw [Ctx.allows_push]; exact ok
    by_cases matchS : t=s
    · subst t
      have inNew : i+1<(c.push s).depth s := by
        rw [OpenWf.depth ok]
        simp [under,lower]
      simpa [signedRoof,roofGuard,push] using b s (i+1) pay inNew
    · have inNew : i<(c.push s).depth t := by
        rw [OpenWf.depth ok]
        simpa [under,matchS] using lower
      simpa [signedRoof,roofGuard,push,matchS] using b t i pay inNew
  apply Nat.le_antisymm _ (Nat.max_le.mpr ⟨nn,before⟩)
  apply boundList
  intro w h
  obtain ⟨t,i,ok,lower,rfl⟩ := guardShape h
  rw [Ctx.allows_push] at ok
  rw [OpenWf.depth ok,under] at lower
  by_cases matchS : t=s
  · subst t
    cases i with
    | zero =>
      simp only [signedRoof,roofGuard,push,ite_true,E.roof]
      exact Nat.le_max_left _ _
    | succ i =>
      have inside : i<c.depth s := by simp at lower; omega
      have ro := fitsOfGuards ν c s i ok inside
      exact Nat.le_trans (by simpa [signedRoof,roofGuard,push] using ro) (Nat.le_max_right _ _)
  · have inside : i<c.depth t := by simpa [matchS] using lower
    have ro := fitsOfGuards ν c t i ok inside
    exact Nat.le_trans (by simpa [signedRoof,roofGuard,push,matchS] using ro) (Nat.le_max_right _ _)

theorem nominalAppend (bs : List Binder) (b : Binder) :
    nominal (bs++[b])=push (nominal bs) b.sort (.p b.sort.level b.nominal) := by
  simp [nominal,List.foldl_append]

def eigenCount (p : Pf) : Nat :=
  match p with
  | .allR .. | .exL .. => 1
  | _ => 0

def scopeRoof (C : Cursor) : Nat := bound (guardsAt (nominal C.binders) C.ctx)

set_option linter.unusedSimpArgs false in
theorem binderCount {C D : Cursor} {a : Nat} (h : move C a=some D) :
    D.binders.length=C.binders.length+eigenCount C.proof := by
  rcases C with ⟨c,p,t,z,bs⟩
  cases f : infer c z <;> cases z <;> cases a with
  | zero => simp [move,moveWith,f] at h <;> subst D <;> simp [eigenCount]
  | succ a =>
    cases a <;> simp [move,moveWith] at h <;> subst D <;> simp [eigenCount]

theorem newAllRoof (c : Ctx) (s : SortTy) (a : Fm) (seq q : Seq) (p : Pf)
    (suc : infer c (.allR s a seq p)=some q) : bound (bracket (nominal []) c q)=bound (guardsAt (nominal []) c) :=
  bracketRoof _ _ _ (checked suc)

theorem exCheck {c : Ctx} {s : SortTy} {a : Fm} {seq q : Seq} {p : Pf}
    (h : infer c (.exL s a seq p)=some q) :
    c.allows s=true ∧ a.wf (c.push s)=true := by
  simp only [infer] at h
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true] at hh
    exact hh.1
  · cases h

theorem allCheck {c : Ctx} {s : SortTy} {a : Fm} {seq q : Seq} {p : Pf}
    (h : infer c (.allR s a seq p)=some q) : c.allows s=true := by
  simp only [infer] at h
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1
  · cases h

set_option linter.unusedSimpArgs false in
theorem moveRoof {C D : Cursor} {arm : Nat} (h : move C arm=some D) :
    scopeRoof D=scopeRoof C+eigenCount C.proof := by
  rcases C with ⟨c,p,t,z,bs⟩
  cases f : infer c z <;> cases z <;> cases arm with
  | zero =>
    all_goals
      simp [move,moveWith,f] at h <;> subst D
    all_goals try rfl
    all_goals
      simp only [scopeRoof,eigenCount,nominalAppend]
      first
      | rw [bracketRoof _ _ _ (checked f),pushRoof _ _ _ _ (allCheck f)]
        omega
      | have ok := exCheck f
        rw [exRoof _ _ _ _ _ (checked f) ok.2,pushRoof _ _ _ _ ok.1]
        omega
  | succ arm =>
    cases arm <;> simp [move,moveWith] at h <;> subst D <;> rfl

#print axioms pushRoof
#print axioms moveRoof
end StockIndexedSourceNominalPush
