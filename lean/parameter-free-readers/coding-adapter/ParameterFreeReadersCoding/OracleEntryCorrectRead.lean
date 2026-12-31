import ParameterFreeReadersCoding.OracleEntryTemplate
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1024
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open Candidates (Guard graphGuard useSequent inst2)
open Candidates.ND (Derives hyp andLeft andRight orElim contradiction weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem tableKeyGuard (parity : GraphParity truth) (t e k : NTerm) (env : Nat→Nat) :
    (graphGuard tableKeyPR [t,e] k).holds truth env ↔ k.eval env=test tableKeyPR (t.eval env) (e.eval env) := by
  exact parity tableKeyPR _ _ rfl

def keyPositive (parity : GraphParity truth) (lt : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (tag : Nat) (e k : NTerm) :
    StandardProof B truth [active lt k,(keyGraph tag e k).neg] := by
  apply guardedArithmetic [graphGuard tableKeyPR [.num tag,e] k] ⟨lt,[.num 0,k],true⟩
  intro env h
  have hk := (tableKeyGuard parity (.num tag) e k env).mp (h _ List.mem_cons_self)
  apply (hLt _ _).mpr
  change 0<k.eval env
  rw [hk,tableKeyExact]
  exact Nat.zero_lt_succ _

def entryPredicateRead (parity : GraphParity truth) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (Q : Formula) (root k z e : NTerm) (tag : Nat) (ρ : Nat→NTerm) :
    Derives B truth [entryCorrect lt eq Q root k z ρ,keyGraph tag e k] (inst2 Q z k ρ) := by
  let C:=entryCorrect lt eq Q root k z ρ
  let G:=keyGraph tag e k
  let L:=Formula.conj (.arith eq [k,.num 0] true) (.arith eq [z,root] true)
  let R:=Formula.conj (active lt k) (inst2 Q z k ρ)
  have hC : Derives B truth [C,G] (.disj L R):=hyp (p:=C) List.mem_cons_self
  change Derives B truth [C,G] _
  apply orElim hC
  · have ha : Derives B truth [L,C,G] (active lt k) := by
      apply useSequent [G] (keyPositive parity lt hLt tag e k)
      intro q h; have he:=List.mem_singleton.mp h; subst q
      exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact contradiction ha
      (useSequent [.arith eq [k,.num 0] true] (activeNotZero lt eq hLt hEq k) (fun q h=>by
        have he:=List.mem_singleton.mp h; subst q
        exact andLeft (hyp List.mem_cons_self)))
  · exact andRight (hyp List.mem_cons_self)

def entryPositiveRead (parity : GraphParity truth) (lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (root k z e : NTerm) (tag : Nat) (ρ : Nat→NTerm) :
    Derives B truth [entryCorrect lt eq (analyticEntryTemplate eq oracle W F) root k z ρ,keyGraph tag e k]
      (analyticEntry eq oracle (W.subst (subLift ρ)) F k z) := by
  rw [←analyticEntryInst]
  exact entryPredicateRead parity lt eq hLt hEq _ root k z e tag ρ

def entryHeaderRead (lt eq : Nat) (Q : Formula)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (root z : NTerm) (ρ : Nat→NTerm) :
    Derives B truth [entryCorrect lt eq Q root (.num 0) z ρ] (.arith eq [z,root] true) := by
  let C:=entryCorrect lt eq Q root (.num 0) z ρ
  let L:=Formula.conj (.arith eq [.num 0,.num 0] true) (.arith eq [z,root] true)
  let R:=Formula.conj (active lt (.num 0)) (inst2 Q z (.num 0) ρ)
  have hC : Derives B truth [C] (.disj L R):=hyp (p:=C) List.mem_cons_self
  change Derives B truth [C] _
  apply orElim hC
  · exact andRight (hyp List.mem_cons_self)
  · have hn : Derives B truth [R,C] (.arith eq [.num 0,.num 0] true):=numEqProof _ hEq _ _
    exact contradiction (andLeft (hyp List.mem_cons_self))
      (useSequent [.arith eq [.num 0,.num 0] true] (activeNotZero lt eq hLt hEq (.num 0)) (fun q h=>by
        have he:=List.mem_singleton.mp h; subst q; exact hn))

#print axioms entryPositiveRead
#print axioms entryHeaderRead
end ParameterFreeReaders.Buchholz.ID.ND
