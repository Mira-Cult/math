import ParameterFreeReadersCoding.OracleReverseLiterals
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

def reverseBase (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x : NTerm) (tag : Nat) : Sequent :=
  [.row i r false,graphAtom lengthPR [r] (.num 1),keyGraph tag e k,tableCell i lt b.rel r k x,active lt x]

def ReverseValid (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (C : Formula) : Type :=
  ∀ r e k x, Derives B truth (reverseBase b r e k x tag)
    (envEvalOracle C oracle (canonicalOracle i lt b.rel r) e)

theorem reverseBaseRename (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x : NTerm) (tag : Nat) :
    (reverseBase b r e k x tag).map (Formula.rename Nat.succ)=
      reverseBase b (r.rename Nat.succ) (e.rename Nat.succ) (k.rename Nat.succ) (x.rename Nat.succ) tag := by
  simp only [reverseBase,List.map_cons,List.map_nil,Formula.rename,graphRename,tableCellRename _ _ _ b.relScope,active,keyGraph]
  rfl

theorem reverseEvalShift (b : OracleReverseBank B truth i j lt eq oracle F) (C : Formula) (r e : NTerm) :
    (envEvalOracle C oracle (canonicalOracle i lt b.rel r) e).rename Nat.succ=
      envEvalOracle C oracle (canonicalOracle i lt b.rel (r.rename Nat.succ)) (e.rename Nat.succ) := by
  rw [Formula.rename_as_subst,envEvalOracleSubst,←NTerm.rename_as_subst]
  have h : subLift (NTerm.var ∘ Nat.succ)=NTerm.var ∘ renLift Nat.succ := by funext i;cases i <;> rfl
  rw [h,←Formula.rename_as_subst]
  exact congrArg (fun W=>envEvalOracle C oracle W (e.rename Nat.succ)) (canonicalOracleShift _ _ _ b.relScope r)

noncomputable def reverseUse (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (C : Formula)
    (d : ReverseValid b tag C) (r e k x : NTerm) {Γ : Sequent}
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hx : Derives B truth Γ (tableCell i lt b.rel r k x))
    (ha : Derives B truth Γ (active lt x)) :
    Derives B truth Γ (envEvalOracle C oracle (canonicalOracle i lt b.rel r) e) := by
  apply useSequent (reverseBase b r e k x tag) (d r e k x)
  intro p hp
  by_cases he:p=.row i r false
  · subst p; exact hyp hr
  by_cases he':p=graphAtom lengthPR [r] (.num 1)
  · subst p; exact hyp hl
  by_cases he'':p=keyGraph tag e k
  · subst p; exact hK
  by_cases he''':p=tableCell i lt b.rel r k x
  · subst p; exact hx
  have h:p=active lt x:=by simpa [reverseBase,he,he',he'',he'''] using hp
  subst p; exact ha

#print axioms reverseUse
end ParameterFreeReaders.Buchholz.ID.ND
