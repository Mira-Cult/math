import ParameterFreeReadersCoding.OracleTagTotal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (em useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def tagDistinct (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (t : NTerm)
    (m n : Nat) (h : m≠n) :
    StandardProof B truth [.arith eq [t,.num m] false,.arith eq [t,.num n] false] := by
  apply guardedArithmetic [⟨eq,[t,.num n],true⟩] ⟨eq,[t,.num m],false⟩
  intro env hn
  have e:=(hEq _ _).mp (hn _ List.mem_cons_self)
  change truth eq [t.eval env,m]=false
  cases ht:truth eq [t.eval env,m] with
  | false=>rfl
  | true=>
    have e':=(hEq _ _).mp ht
    exact False.elim (h (e'.symm.trans e))

/-- For the unique matching tag the actual finite case proof exposes its
entry specification. The extraction uses no satisfaction predicate. -/
noncomputable def tagRead (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (ps : List (Nat×Formula)) (t z : NTerm) (n : Nat) (P : Formula)
    (hp : (n,P)∈ps) (hu : ∀ Q, (n,Q)∈ps→Q=P) :
    Derives B truth [tagCases eq ps t z,.arith eq [t,.num n] true] (P.at z) := by
  induction ps with
  | nil=>exact False.elim (List.not_mem_nil hp)
  | cons a ps ih=>
    rcases a with ⟨m,Q⟩
    let E:=Formula.arith eq [t,.num n] true
    let M:=Formula.arith eq [t,.num m] true
    let D:=tagCases eq ((m,Q)::ps) t z
    change Derives B truth [D,E] (P.at z)
    apply orElim (hyp List.mem_cons_self : Derives B truth [D,E] D)
    · by_cases hm:m=n
      · subst m
        have hq := hu Q List.mem_cons_self
        subst Q
        exact andRight (hyp List.mem_cons_self)
      · have dn : Derives B truth ((.conj M (Q.at z))::[D,E]) M.neg :=
          useSequent [E] (tagDistinct eq hEq t m n hm) (fun a h=>by
            have e:=List.mem_singleton.mp h; subst a
            exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        exact contradiction (andLeft (hyp List.mem_cons_self)) dn
    · by_cases hm:m=n
      · subst m
        exact contradiction (hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (andLeft (hyp List.mem_cons_self))
      · have hp' : (n,P)∈ps := by
          rcases List.mem_cons.mp hp with h|h
          · exact False.elim (hm (congrArg Prod.fst h).symm)
          · exact h
        apply useSequent [tagCases eq ps t z,E] (ih hp' (fun Q h=>hu Q (List.mem_cons_of_mem _ h)))
        intro a ha
        by_cases h:a=tagCases eq ps t z
        · subst a
          exact andRight (hyp List.mem_cons_self)
        · have hh:a=E := by simpa [h] using ha
          subst a
          exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))


#print axioms tagRead
end ParameterFreeReaders.Buchholz.ID.ND
