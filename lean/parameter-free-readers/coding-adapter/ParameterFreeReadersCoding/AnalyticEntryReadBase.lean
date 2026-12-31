import ParameterFreeReadersCoding.OracleEntrySubst
set_option autoImplicit false
set_option maxRecDepth 256
set_option maxHeartbeats 50000
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.KB Aperture.Code
open PRSource (GraphParity graphAtom graphRename)
open Candidates (Guard graphGuard useSequent)
open Candidates.ND (Derives hyp andLeft andRight existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def decodedEquality (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (p : PR 2) (q : PR 1) (f : Bool)
    (hDecode : ∀ x y,unary q (test p x y)=(if f then x else y))
    (t e k u : NTerm) :
    StandardProof B truth ((Guard.mk eq [u,if f then t else e] true).literal::
      [graphGuard p [t,e] k,graphGuard q [k] u].map Guard.falseLit) := by
  refine guardedArithmetic _ _ ?_
  intro env h
  have hk0 := (parity p (k.eval env) [t.eval env,e.eval env] rfl).mp (h _ List.mem_cons_self)
  have hu0 := (parity q (u.eval env) [k.eval env] rfl).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ep : (fun i : Fin 2=>[t.eval env,e.eval env][i.val]?.getD 0)=
      cons (t.eval env) (cons (e.eval env) Fin.elim0) := by
    funext i
    have hi : i=0 ∨ i=1:=by
      rcases i with ⟨i,hi⟩
      have h : i=0∨i=1:=by omega
      rcases h with rfl|rfl <;> simp
    rcases hi with rfl|rfl <;> rfl
  have eq' : (fun i : Fin 1=>[k.eval env][i.val]?.getD 0)=cons (k.eval env) Fin.elim0 := by
    funext i
    have hi : i=0:=by apply Fin.ext; have :=i.isLt; change i.val=0; omega
    subst i; rfl
  have hk : k.eval env=test p (t.eval env) (e.eval env) := by rw [hk0,ep];rfl
  have hu : u.eval env=unary q (k.eval env) := by rw [hu0,eq'];rfl
  change truth eq [u.eval env,(if f then t else e).eval env]=true
  apply (hEq _ _).mpr
  rw [hu,hk,hDecode]
  cases f <;> rfl

def tableTagEquality (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (t e k u : NTerm) :
    StandardProof B truth [.arith eq [u,t] true,(graphAtom tableKeyPR [t,e] k).neg,
      (graphAtom tableTagPR [k] u).neg] :=
  decodedEquality parity eq hEq tableKeyPR tableTagPR true tableTagKey t e k u

def tableEnvEquality (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (t e k v : NTerm) :
    StandardProof B truth [.arith eq [v,e] true,(graphAtom tableKeyPR [t,e] k).neg,
      (graphAtom tableEnvPR [k] v).neg] :=
  decodedEquality parity eq hEq tableKeyPR tableEnvPR false tableEnvKey t e k v

theorem taggedEntryRename (eq oracle : Nat) (W F : Formula) (e t z : NTerm) :
    (taggedEntry eq oracle W F e t z).rename Nat.succ=
      taggedEntry eq oracle W.shiftParams F (e.rename Nat.succ) (t.rename Nat.succ) (z.rename Nat.succ) := by
  rw [Formula.rename_as_subst,taggedEntrySubst]
  have h : subLift (NTerm.var ∘ Nat.succ)=NTerm.var ∘ renLift Nat.succ:=by funext i;cases i <;> rfl
  rw [h,←Formula.rename_as_subst]
  simp only [←NTerm.rename_as_subst]
  rfl


#print axioms tableTagEquality
#print axioms tableEnvEquality
end ParameterFreeReaders.Buchholz.ID.ND
