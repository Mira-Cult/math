import Stair28.Compare

namespace Stair28
open TMLib.Generic
open Geometry (LR)

def blocks : List Nat → List Ink
  | [] => []
  | n::ns => run X n ++ P :: blocks ns

structure Exit where
  shift : Int
  ticks : Nat
  queue : List Ink
  rest : List Ink
deriving Repr

/-- Input cursor is now RESTORE at the left of the candidate. The actual
scope is seek-right, test-right-to-left, and a borrowed G or P return.
The local clock is intentionally not the old split-ink clock. -/
def exit (c : Nat) : Nat → List Ink → List Nat → Option Exit
  | _,_,[] => none
  | k,past,d::ds =>
    if d ≤ c then
      let pre := run X (k+c) ++ past
      some ⟨-2, (d+1) + testedCost k 0 d + (2*pre.length+3),
        pre++[P], P::run X d++P::blocks ds⟩
    else
      let t := d-c-1
      let old := P::run X (k+c) ++ past
      let newPast := run X (t+1) ++ old
      (exit c 0 newPast ds).map fun e =>
        ⟨(d:Int)+1+e.shift,
          (d+1)+testedCost k (t+1) c+(2*(t+old.length)+c+4)+e.ticks,
          e.queue,e.rest⟩

theorem salvage_runs (k t : Nat) (past : List Ink) (d : Data past) :
    (run X k ++ run O t ++ past).map Salvage = run X (k+t) ++ past := by
  have hx : (run X k).map Salvage = run X k := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [run_succ,List.map_cons,show Salvage X=X by rfl] using congrArg (X :: ·) ih
  have ho : (run O t).map Salvage = run X t := by
    induction t with
    | zero => rfl
    | succ t ih => simpa only [run_succ,List.map_cons,show Salvage O=X by rfl] using congrArg (X :: ·) ih
  have hd : past.map Salvage = past := by
    induction past with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hh,tail⟩ := data_cons.mp d
      have q : Salvage x=x := by rcases hh with rfl|rfl <;> rfl
      simp only [List.map_cons,q,ih tail]
  simp only [List.map_append,hx,ho,hd,run_join]

theorem exit_some (c k : Nat) (past : List Ink) (ds : List Nat) :
    ∃ e, exit c k past (ds++[0]) = some e := by
  induction ds generalizing k past with
  | nil => simp [exit]
  | cons d ds ih =>
    by_cases h : d ≤ c
    · simp [exit,h]
    · obtain ⟨e,he⟩ := ih 0 (run X (d-c-1+1) ++ (P::run X (k+c) ++ past))
      simp only [run_succ,List.cons_append] at he
      simp [exit,h,he,List.cons_append]

/-- Full exact positive comparison through arbitrarily many native
high promotions and finally a genuine low. The rightmost sentinel is
part of the encoded input, not a timeout or synthetic empty witness. -/
theorem exit_sound (c k : Nat) (h : Int) (past bank : List Ink) (ds : List Nat) (e : Exit)
    (dp : Data past) (he : exit c k past ds = some e) :
    Data e.queue ∧ e.queue ≠ [] ∧
    Path ⟨RESTORE,h,P::run X k++run O c++past++E::bank,blocks ds⟩ (off e.ticks)
      (LAt FETCH (h+e.shift) (e.queue++bank) e.rest) := by
  induction ds generalizing k h past e with
  | nil => simp [exit] at he
  | cons d ds ih =>
    let lender := P::run X k++run O c++past++E::bank
    have seek := seek_candidate h d lender (blocks ds)
    by_cases ok : d≤c
    · let pre := run X (k+d) ++ run O (c-d) ++ past
      have z : d+(c-d)=c := by omega
      have tests := compare_batch (h+d-1) k d (c-d) 0 (past++E::bank) (P::blocks ds)
      have hh : h+(d:Int)-1-d=h-1 := by omega
      have tests' :
        Path (LAt FETCH (h+d-1) (run X d++lender) (P::blocks ds)) (off (testedCost k 0 d))
          ⟨FETCH,h-1,pre++E::bank,P::run X d++P::blocks ds⟩ := by
        simpa only [hh,z,pre,lender,Nat.add_zero,run_zero,List.nil_append,lat_cons,
          List.append_assoc,List.cons_append] using tests
      have prep : ∀ x ∈ pre, x=X∨x=P∨x=O := by
        intro x hx
        dsimp [pre] at hx
        rcases List.mem_append.mp hx with hx|hx
        · rcases List.mem_append.mp hx with hx|hx
          · exact Or.inl (run_mem hx)
          · exact Or.inr (Or.inr (run_mem hx))
        · rcases dp x hx with hh|hh
          · exact Or.inl hh
          · exact Or.inr (Or.inl hh)
      have finish := low_turn (h-1) pre bank (run X d++P::blocks ds) prep
      have hm : pre.map Salvage=run X (k+c)++past := by
        simpa only [pre,show k+d+(c-d)=k+c by omega] using salvage_runs (k+d) (c-d) past dp
      have sz : pre.length=(run X (k+c)++past).length := by
        simp only [pre,List.length_append,run_len]
        omega
      have endh : h-1-1=h+(-2) := by omega
      rw [endh,hm,sz] at finish
      have complete := (seek.append tests').append finish
      simp only [exit,ok,if_true,Option.some.injEq] at he
      subst e
      refine ⟨data_append.mpr ⟨data_append.mpr ⟨data_run_X _,dp⟩,data_cons_P data_nil⟩,
        by simp,?_⟩
      simpa only [off_sum,lender,blocks,List.append_assoc,List.cons_append,List.singleton_append,
        List.nil_append] using complete
    · let t := d-c-1
      let old := P::run X (k+c)++past
      let newPast := run X (t+1)++old
      cases hit : exit c 0 newPast ds with
      | none =>
        simp only [exit,ok,if_false,← show t=d-c-1 by rfl, ← show old=P::run X (k+c)++past by rfl,
          ← show newPast=run X (t+1)++old by rfl,hit,Option.map] at he
        cases he
      | some f =>
        have describe : e = ⟨(d:Int)+1+f.shift,
            (d+1)+testedCost k (t+1) c+(2*(t+old.length)+c+4)+f.ticks,f.queue,f.rest⟩ := by
          simpa only [exit,ok,if_false,← show t=d-c-1 by rfl,
            ← show old=P::run X (k+c)++past by rfl,← show newPast=run X (t+1)++old by rfl,
            hit,Option.map,Option.some.injEq,eq_comm] using he
        subst e
        have size : c+(t+1)=d := by dsimp [t]; omega
        have hh : h+(d:Int)-1-c=h+t := by dsimp [t]; omega
        have tests := compare_batch (h+d-1) k c 0 (t+1) (past++E::bank) (P::blocks ds)
        have tests' :
          Path (LAt FETCH (h+d-1) (run X d++lender) (P::blocks ds))
            (off (testedCost k (t+1) c))
            ⟨FETCH,h+t,(run X t++old)++E::bank,X::run X c++P::blocks ds⟩ := by
          simpa only [hh,size,old,lender,Nat.add_zero,run_zero,run_succ,List.nil_append,lat_cons,
            List.append_assoc,List.cons_append] using tests
        have dataOld : Data old := data_cons_P (data_append.mpr ⟨data_run_X _,dp⟩)
        have raise := high_turn (h+t) c (run X t++old) bank (blocks ds)
            (data_append.mpr ⟨data_run_X _,dataOld⟩)
        have hr : h+(t:Int)+c+2=h+d+1 := by dsimp [t]; omega
        rw [hr] at raise
        have origLen : (run X t++old).length=t+old.length := by simp only [List.length_append,run_len]
        rw [origLen] at raise
        have sn : Data newPast := data_append.mpr ⟨data_run_X _,dataOld⟩
        obtain ⟨df,nf,pf⟩ := ih 0 (h+d+1) newPast f sn hit
        have next :
          Path ⟨RESTORE,h+d+1,P::run O c++X::(run X t++old)++E::bank,blocks ds⟩
            (off f.ticks) (LAt FETCH (h+(d+1+f.shift)) (f.queue++bank) f.rest) := by
          simpa only [newPast,run_zero,List.nil_append,run_succ,List.cons_append,List.append_assoc,Int.add_assoc] using pf
        have raise' :
          Path ⟨FETCH,h+t,(run X t++old)++E::bank,X::run X c++P::blocks ds⟩ (off (2*(t+old.length)+c+4))
            ⟨RESTORE,h+d+1,P::run O c++X::(run X t++old)++E::bank,blocks ds⟩ := by
          simpa only [List.append_assoc,List.cons_append] using raise
        refine ⟨df,nf,?_⟩
        have all := ((seek.append tests').append raise').append next
        simpa only [blocks,lender,off_sum,List.append_assoc,List.cons_append] using all

end Stair28
