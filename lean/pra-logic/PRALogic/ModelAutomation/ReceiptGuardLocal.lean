import PRALogic.ModelAutomation.BoundedGuard
import PRALogic.ModelAutomation.IndexedCourse

/-! Exact local meaning of the actual receipt checker in every PRA
model. In particular arbitrary internal bounded-loop indices cannot
change the owner of a prior-table lookup. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.BoundedGuard
open Aperture.Bridge Aperture.Code Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.Packed.Course
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

private theorem chooseModel {k : Nat} (x y z : PR k) (v : Fin k→M) :
    eval (chooseZero x y z) v = open Classical in if eval x v=Z then eval y v else eval z v := by
  classical
  rw [chooseE]
  by_cases h:eval x v=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
private theorem ltModel {k : Nat} (a b u v : PR k) (x : Fin k→M) :
    eval (ltIf a b u v) x = open Classical in if eval a x<ₚ eval b x then eval u x else eval v x := by
  classical
  by_cases h:eval a x<ₚ eval b x
  · rw [ltIfYes _ _ _ _ _ h,ite_eq_left h]
  · rcases leOrLt (eval b x) (eval a x) with h'|h'
    · rw [ltIfNo _ _ _ _ _ h',ite_eq_right h]
    · exact False.elim (h h')

private theorem pairSecond (i n : M) : G (pairN i n)=n := sndPair i n
private theorem pairFirst (i n : M) : F (pairN i n)=i := fstPair i n

private theorem ownerPair (owner : PR 1) (i n : M) : at1 (one owner second) (pairN i n)=at1 owner n := by
  unfold at1
  rw [oneE]
  change at1 owner (G (pairN i n))=at1 owner n
  rw [pairSecond]

private theorem binderEval (f : PR 2) (i n s : M) :
    at2 (two f (pair (.proj 0) (one first (.proj 1))) (one second (.proj 1))) i (pairN n s) =
      at2 f (pairN i n) s := by
  unfold at2
  rw [twoE,pairE,oneE,oneE,Equations.proj,Equations.proj]
  change at2 f (pairN i (F (pairN n s))) (G (pairN n s))=at2 f (pairN i n) s
  rw [pairFirst,pairSecond]

/-- Each unknown input is interpreted in the given model, not an
external natural-number valuation. -/
def holdsM (P : M→Prop) (owner : PR 1) (n : M) : BoundedReceiptGuard→Prop
  | .yes => True
  | .no => False
  | .equal a b => at1 a n=at1 b n
  | .less a b => at1 a n<ₚ at1 b n
  | .prior k => at1 k n<ₚ at1 owner n ∧ P (at1 k n)
  | .both a b => holdsM P owner n a ∧ holdsM P owner n b
  | .either a b => holdsM P owner n a ∨ holdsM P owner n b
  | .all b g => ∀ i,i<ₚ at1 b n→holdsM P (one owner second) (pairN i n) g

theorem compileBitModel (g : BoundedReceiptGuard) (owner : PR 1) (n s : M) :
    at2 (g.compile owner) n s=Z ∨ at2 (g.compile owner) n s=O := by
  classical
  induction g generalizing owner n with
  | yes => exact .inr (constE ..)
  | no => exact .inl (Equations.zero _)
  | equal a b =>
    unfold compile at2;rw [eqIfE',constE,Equations.zero]
    split
    · exact .inr rfl
    · exact .inl rfl
  | less a b =>
    unfold compile at2;rw [ltModel,constE,Equations.zero]
    split
    · exact .inr rfl
    · exact .inl rfl
  | prior k =>
    unfold compile at2;rw [ltModel,chooseModel,constE,Equations.zero]
    split
    · split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inl rfl
  | both a b ia ib =>
    unfold compile at2;rw [chooseModel,Equations.zero]
    split
    · exact .inl rfl
    · exact ib owner n
  | either a b ia ib =>
    unfold compile at2;rw [chooseModel,constE]
    split
    · exact ib owner n
    · exact .inr rfl
  | all b g ih =>
    unfold compile at2;rw [twoE,oneE,pairE,Equations.proj,Equations.proj]
    exact everyBit _ _ _

def accepted (g : BoundedReceiptGuard) (n : M) : M := at1 g.accepts n

theorem acceptedBit (g : BoundedReceiptGuard) (n : M) : accepted g n=Z∨accepted g n=O := by
  unfold accepted accepts
  rw [courseExact]
  exact compileBitModel _ _ _ _

/-- Actual local guard in its own complete prior table. No assumed
termination or externally supplied acceptance predicate. -/
theorem compileLocalModel (g h : BoundedReceiptGuard) (owner : PR 1) (n : M) :
    at2 (h.compile owner) n (at1 (tablePR (g.compile (.proj 0))) (at1 owner n))=O ↔
      holdsM (fun j=>accepted g j=O) owner n h := by
  classical
  have nz : (O : M)≠Z := Equations.nz Z
  let s := fun (owner : PR 1) (n : M)=>at1 (tablePR (g.compile (.proj 0))) (at1 owner n)
  change at2 (h.compile owner) n (s owner n)=O ↔ _
  induction h generalizing owner n with
  | yes => unfold compile at2;rw [constE];exact ⟨fun _=>trivial,fun _=>rfl⟩
  | no => unfold compile at2;rw [Equations.zero];exact ⟨fun h=>False.elim (Equations.nz Z h.symm),False.elim⟩
  | equal a b =>
    unfold compile at2;rw [eqIfE',oneE,oneE,Equations.proj,constE,Equations.zero]
    change (if at1 a n=at1 b n then O else Z)=O ↔ at1 a n=at1 b n
    by_cases e:at1 a n=at1 b n
    · rw [ite_eq_left e];exact ⟨fun _=>e,fun _=>rfl⟩
    · rw [ite_eq_right e];exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>False.elim (e h)⟩
  | less a b =>
    unfold compile at2;rw [ltModel,oneE,oneE,Equations.proj,constE,Equations.zero]
    change (if at1 a n<ₚ at1 b n then O else Z)=O ↔ at1 a n<ₚ at1 b n
    by_cases e:at1 a n<ₚ at1 b n
    · rw [ite_eq_left e];exact ⟨fun _=>e,fun _=>rfl⟩
    · rw [ite_eq_right e];exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>False.elim (e h)⟩
  | prior k =>
    unfold compile at2;rw [ltModel,oneE,oneE,Equations.proj,chooseModel,constE,Equations.zero]
    change (if at1 k n<ₚ at1 owner n then if _=Z then Z else O else Z)=O ↔ _
    by_cases e:at1 k n<ₚ at1 owner n
    · rw [ite_eq_left e]
      have ev := lookupValue (.proj 1 : PR 2) (one owner (.proj 0)) (one k (.proj 0))
        (push n (push (s owner n) Fin.elim0)) (g.compile (.proj 0)) (by simp [s,pra_eval];rfl) (by simp only [oneE,Equations.proj];exact e)
      rw [ev]
      rw [oneE,Equations.proj]
      change (if accepted (M:=M) g (at1 k n)=Z then (Z:M) else O)=O ↔ at1 k n<ₚ at1 owner n ∧ accepted (M:=M) g (at1 k n)=O
      rcases acceptedBit g (at1 k n) with z|o
      · rw [z,ite_eq_left rfl];exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>h.2⟩
      · rw [o,ite_eq_right nz];exact ⟨fun _=>⟨e,rfl⟩,fun _=>rfl⟩
    · rw [ite_eq_right e]
      exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>False.elim (e h.1)⟩
  | both a b ia ib =>
    unfold compile at2;rw [chooseModel,Equations.zero]
    change (if at2 (a.compile owner) n (s owner n)=Z then Z else at2 (b.compile owner) n (s owner n))=O ↔ _
    rcases compileBitModel a owner n (s owner n) with z|o
    · rw [z,ite_eq_left rfl]
      exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>False.elim (nz (((ia owner n).mpr h.1).symm.trans z))⟩
    · rw [o,ite_eq_right nz]
      exact ⟨fun h=>⟨(ia owner n).mp o,(ib owner n).mp h⟩,fun h=>(ib owner n).mpr h.2⟩
  | either a b ia ib =>
    unfold compile at2;rw [chooseModel,constE]
    change (if at2 (a.compile owner) n (s owner n)=Z then at2 (b.compile owner) n (s owner n) else O)=O ↔ _
    rcases compileBitModel a owner n (s owner n) with z|o
    · rw [z,ite_eq_left rfl]
      exact ⟨fun h=>.inr ((ib owner n).mp h),fun h=>h.elim (fun q=>False.elim (nz (((ia owner n).mpr q).symm.trans z))) (ib owner n).mpr⟩
    · rw [o,ite_eq_right nz]
      exact ⟨fun _=>.inl ((ia owner n).mp o),fun _=>rfl⟩
  | all b h ih =>
    unfold compile at2;rw [twoE,oneE,pairE,Equations.proj,Equations.proj]
    rw [everyExactModel]
    change (∀ i,i<ₚ at1 b n→_) ↔ ∀ i,i<ₚ at1 b n→_
    apply forall_congr';intro i
    apply imp_congr_right;intro _
    rw [binderEval]
    have eq : s (one owner second) (pairN i n)=s owner n := by simp only [s,ownerPair]
    rw [←eq]
    exact ih (one owner second) (pairN i n)

theorem acceptsLocalModel (g : BoundedReceiptGuard) (n : M) : accepted g n=O ↔ holdsM (fun j=>accepted g j=O) (.proj 0) n g := by
  unfold accepted accepts
  rw [courseExact]
  have h := compileLocalModel g g (.proj 0) n
  have e : at1 (.proj (0:Fin 1)) n=n := by unfold at1;rw [Equations.proj];rfl
  rw [e] at h
  exact h

#print axioms acceptsLocalModel
end Aperture.PRA.Packed.BoundedGuard
