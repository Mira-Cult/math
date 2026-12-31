import ParameterFreeReadersCoding.RelativePathCode
import ParameterFreeReadersCoding.CandidateRuleComposition
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.KB Aperture.Code
open ParameterFreeReaders.PackedWords (lengthPR lengthExact)
open PRSource
open Candidates (Guard graphGuard)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- General literal finite arithmetic implication. The semantic
premise is only a quantifier-free validity check in the ordinary
arithmetic clause rule; no row assertion is involved. -/
def guardedArithmetic (gs : List Guard) (g : Guard)
    (h : ∀ env, (∀ a∈gs,a.holds truth env) → g.holds truth env) :
    StandardProof B truth (g.literal::gs.map Guard.falseLit) := by
  apply StandardProof.arithmeticClause
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · trivial
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp; trivial
  · intro env
    by_cases hs : ∀ a∈gs,a.holds truth env
    · exact ⟨g.symbol,g.args,g.sign,List.mem_cons_self,h env hs⟩
    · have hf : ∃ a∈gs,¬a.holds truth env := by
        by_cases he : ∃ a∈gs,¬a.holds truth env
        · exact he
        · exact False.elim (hs (fun a ha=>Classical.byContradiction (fun hn=>he ⟨a,ha,hn⟩)))
      obtain ⟨a,ha,hbad⟩:=hf
      refine ⟨a.symbol,a.args,!a.sign,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩),?_⟩
      unfold Guard.holds at hbad
      cases e:a.sign <;> cases f:truth a.symbol (a.args.map (NTerm.eval env)) <;> simp [e,f] at hbad ⊢

theorem pathLengthGuard (parity : GraphParity truth) (u n : NTerm) (env : Nat→Nat) :
    (graphGuard lengthPR [u] n).holds truth env ↔ n.eval env=unary lengthPR (u.eval env) := by
  exact parity lengthPR _ _ rfl

theorem pathLookupGuard (parity : GraphParity truth) (u j x : NTerm) (env : Nat→Nat) :
    (graphGuard pathLookupPR [u,j] x).holds truth env ↔ x.eval env=test pathLookupPR (u.eval env) (j.eval env) := by
  exact parity pathLookupPR _ _ rfl

theorem pathExtendGuard (parity : GraphParity truth) (u x v : NTerm) (env : Nat→Nat) :
    (graphGuard pathExtendPR [u,x] v).holds truth env ↔ v.eval env=test pathExtendPR (u.eval env) (x.eval env) := by
  exact parity pathExtendPR _ _ rfl

def pathLengthStep (parity : GraphParity truth) (u x v n : NTerm) :
    StandardProof B truth [graphAtom lengthPR [v] n.succ,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg] := by
  apply guardedArithmetic [graphGuard lengthPR [u] n,graphGuard pathExtendPR [u,x] v] (graphGuard lengthPR [v] n.succ)
  intro env h
  have hn:=(pathLengthGuard parity _ _ _).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGuard parity u x v env).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply (pathLengthGuard parity _ _ _).mpr
  rw [hv,pathExtendLength,←hn,NTerm.succ,NTerm.eval_add]

def pathLookupStepOld (parity : GraphParity truth) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (u x v n j y : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [u,j] y,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [v,j] y).neg,.arith lt [j,n] false] := by
  apply guardedArithmetic [graphGuard lengthPR [u] n,graphGuard pathExtendPR [u,x] v,graphGuard pathLookupPR [v,j] y,
    ⟨lt,[j,n],true⟩] (graphGuard pathLookupPR [u,j] y)
  intro env h
  have hn:=(pathLengthGuard parity _ _ _).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGuard parity u x v env).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hy:=(pathLookupGuard parity v j y env).mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hj : j.eval env<n.eval env := (hLt _ _).mp (h ⟨lt,[j,n],true⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [hy,hv,pathExtendOldLookup _ _ _ (by rwa [←hn])]

def pathLookupStepLast (parity : GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (u x v n y : NTerm) :
    StandardProof B truth [.arith eq [y,x] true,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [v,n] y).neg] := by
  apply guardedArithmetic [graphGuard lengthPR [u] n,graphGuard pathExtendPR [u,x] v,graphGuard pathLookupPR [v,n] y] ⟨eq,[y,x],true⟩
  intro env h
  have hn:=(pathLengthGuard parity _ _ _).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGuard parity u x v env).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hy:=(pathLookupGuard parity v n y env).mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  change truth eq [y.eval env,x.eval env]=true
  apply (hEq _ _).mpr
  rw [hy,hv,hn,pathExtendLastLookup]

def pathSingletonLength (parity : GraphParity truth) (r s : NTerm) :
    StandardProof B truth [graphAtom lengthPR [s] (.num 1),(graphAtom pathSingletonPR [r] s).neg] := by
  apply guardedArithmetic [graphGuard pathSingletonPR [r] s] (graphGuard lengthPR [s] (.num 1))
  intro env h
  have ht := h (graphGuard pathSingletonPR [r] s) List.mem_cons_self
  change truth (graphSymbol pathSingletonPR) [s.eval env,r.eval env]=true at ht
  have hs : s.eval env=unary pathSingletonPR (r.eval env) := (parity pathSingletonPR _ _ rfl).mp ht
  apply (pathLengthGuard parity _ _ _).mpr
  rw [hs,pathSingletonExact,lengthExact]; rfl

def pathSingletonLookup (parity : GraphParity truth) (r s : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [s,.num 0] r,(graphAtom pathSingletonPR [r] s).neg] := by
  apply guardedArithmetic [graphGuard pathSingletonPR [r] s] (graphGuard pathLookupPR [s,.num 0] r)
  intro env h
  have ht := h (graphGuard pathSingletonPR [r] s) List.mem_cons_self
  change truth (graphSymbol pathSingletonPR) [s.eval env,r.eval env]=true at ht
  have hs : s.eval env=unary pathSingletonPR (r.eval env) := (parity pathSingletonPR _ _ rfl).mp ht
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [hs,pathSingletonExact,pathLookupExact]; rfl

#print axioms guardedArithmetic
#print axioms pathLengthStep
#print axioms pathLookupStepOld
#print axioms pathLookupStepLast
end ParameterFreeReaders.Buchholz.ID.ND
