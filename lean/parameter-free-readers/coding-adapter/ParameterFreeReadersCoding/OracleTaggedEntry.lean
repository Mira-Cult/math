import ParameterFreeReadersCoding.OracleTagRead
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (em useSequent)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taggedEntryRoster (eq oracle : Nat) (W F : Formula) (e : NTerm) : List (Nat×Formula) :=
  (0,bitSpec eq W.shiftParams (e.rename Nat.succ) (.var 0))::
    (oracleTasks 1 F).map (fun (n,C)=>(n,taskSpec eq oracle W.shiftParams C (e.rename Nat.succ) (.var 0)))

def taggedEntry (eq oracle : Nat) (W F : Formula) (e t z : NTerm) : Formula :=
  tagCases eq (taggedEntryRoster eq oracle W F e) t z

theorem taggedEntryRosterTotal (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (e : NTerm) (n : Nat) (P : Formula)
    (hp : (n,P)∈taggedEntryRoster eq oracle W F e) :
    Nonempty (StandardProof B truth [.ex P]) := by
  simp only [taggedEntryRoster,List.mem_cons,List.mem_map] at hp
  rcases hp with hp|⟨⟨i,C⟩,hc,he⟩
  · cases hp
    exact ⟨bitTotal eq hEq W e⟩
  · cases he
    exact ⟨taskTotal eq oracle W C e hEq⟩

noncomputable def taggedEntryTotal (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (e t : NTerm) :
    StandardProof B truth [tagTotalFormula eq (taggedEntryRoster eq oracle W F e) t] :=
  tagTotal eq hEq _ t (fun n P h=>Classical.choice (taggedEntryRosterTotal eq oracle hEq W F e n P h))

theorem taggedEntryRosterUnique (eq oracle : Nat) (W F : Formula) (e : NTerm) (n : Nat) (P Q : Formula)
    (hp : (n,P)∈taggedEntryRoster eq oracle W F e)
    (hq : (n,Q)∈taggedEntryRoster eq oracle W F e) : P=Q := by
  simp only [taggedEntryRoster,List.mem_cons,List.mem_map] at hp hq
  rcases hp with hp|⟨⟨i,C⟩,hc,he⟩ <;> rcases hq with hq|⟨⟨j,D⟩,hd,hf⟩
  · exact congrArg Prod.snd (hp.trans hq.symm)
  · have h:=oracleTaskRange 1 F j D hd
    have h1:=congrArg Prod.fst hp
    have h2:=congrArg Prod.fst hf
    simp at h1 h2
    omega
  · have h:=oracleTaskRange 1 F i C hc
    have h1:=congrArg Prod.fst hq
    have h2:=congrArg Prod.fst he
    simp at h1 h2
    omega
  · have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.fst hf
    simp at h1 h2
    subst i
    subst j
    have h:=oracleTaskUnique 1 F n C D hc hd
    subst D
    exact congrArg Prod.snd (he.symm.trans hf)

theorem bitEntryAt (eq : Nat) (W : Formula) (e z : NTerm) :
    (bitSpec eq W.shiftParams (e.rename Nat.succ) (.var 0)).at z=bitSpec eq W e z := by
  rw [Formula.at,bitSpecSubst,shiftCancel]
  have h:=Candidates.shiftPredAt W z
  rw [Formula.shiftParams,Candidates.shiftPredRename]
  exact congrArg (fun p=>bitSpec eq p e z) h

noncomputable def taggedBitRead (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (e t z : NTerm) :
    Derives B truth [taggedEntry eq oracle W F e t z,.arith eq [t,.num 0] true] (bitSpec eq W e z) := by
  rw [←bitEntryAt]
  exact tagRead eq hEq _ t z 0 _ List.mem_cons_self (fun Q h=>taggedEntryRosterUnique _ _ _ _ _ _ _ _ h List.mem_cons_self)

noncomputable def taggedTaskRead (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F C : Formula) (e t z : NTerm) (n : Nat) (h : (n,C)∈oracleTasks 1 F) :
    Derives B truth [taggedEntry eq oracle W F e t z,.arith eq [t,.num n] true] (taskSpec eq oracle W C e z) := by
  rw [←taskTotalAt]
  let P:=taskSpec eq oracle W.shiftParams C (e.rename Nat.succ) (.var 0)
  have hp : (n,P)∈taggedEntryRoster eq oracle W F e :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(n,C),h,rfl⟩)
  exact tagRead eq hEq _ t z n P hp (fun Q h=>taggedEntryRosterUnique _ _ _ _ _ _ _ _ h hp)

#print axioms taggedEntryTotal
#print axioms taggedTaskRead
end ParameterFreeReaders.Buchholz.ID.ND
