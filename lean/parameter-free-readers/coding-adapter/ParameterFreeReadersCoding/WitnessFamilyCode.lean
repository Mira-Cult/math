import ParameterFreeReadersCoding.PositiveWitnessLocal
import ParameterFreeReadersCoding.CandidateRuleComposition
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open PRSource (graphAtom graphSymbol)
variable {B : Bank}

/-- Binary arithmetic family template: element is slot zero, family
index is slot one, all remaining variables are ordinary parameters. -/
def inst2 (Q : Formula) (x v : NTerm) (ρ : Nat→NTerm) : Formula :=
  Q.subst (fun | 0=>x | 1=>v | i+2=>ρ i)

def read2 (Q : Formula) (x v : NTerm) : Formula := inst2 Q x v NTerm.var

theorem inst2_subst (Q : Formula) (x v : NTerm) (ρ σ : Nat→NTerm) :
    (inst2 Q x v ρ).subst σ=inst2 Q (x.subst σ) (v.subst σ) (fun i=>(ρ i).subst σ) := by
  rw [inst2,Formula.subst_comp,inst2]
  congr 1
  funext i; cases i with
  | zero=>rfl
  | succ i=>cases i <;> rfl

theorem inst2_rename (Q : Formula) (x v : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (inst2 Q x v ρ).rename r=inst2 Q (x.rename r) (v.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,inst2_subst,NTerm.rename_as_subst,NTerm.rename_as_subst]
  rfl

/-- Pack a binary family into one unary set formula. This is ordinary
pair coding of the family index and its element; it is not a formula
satisfaction predicate. -/
def packFamily (Q : Formula) : Formula :=
  .ex (.ex (.conj (graphAtom pairIndexPR [.var 1,.var 0] (.var 2)) (inst2 Q (.var 0) (.var 1) (env 3))))

theorem readFamily (Q : Formula) (z : NTerm) :
    read (packFamily Q) z=.ex (.ex (.conj
      (graphAtom pairIndexPR [.var 1,.var 0] ((z.rename Nat.succ).rename Nat.succ))
      (inst2 Q (.var 0) (.var 1) (env 2)))) := by
  unfold read packFamily inst
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,inst2_subst]
  congr 4
  funext j
  simp only [env,NTerm.subst]
  rw [show 3+j=j+1+1+1 by omega,show 2+j=j+1+1 by omega]
  rfl

theorem readSlice (W : Formula) (tag x : NTerm) :
    read (slice W tag) x=.ex (.conj
      (graphAtom pairIndexPR [tag.rename Nat.succ,x.rename Nat.succ] (.var 0))
      (inst W (.var 0) (env 1))) := by
  unfold read slice inst
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,Formula.subst_comp,renameShiftSub]
  let σ : Nat→NTerm := fun | 0=>x | j+1=>.var j
  have hTag : (tag.rename Nat.succ).subst σ=tag := by
    rw [NTerm.rename_subst]
    exact NTerm.subst_var tag
  have hEnv : (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift σ))=
    (fun | 0=>NTerm.var 0 | j+1=>env 1 j) := by
    funext n; cases n with
    | zero=>rfl
    | succ n=>simp only [env,NTerm.subst]; rw [show 2+n=n+1+1 by omega,show 1+n=n+1 by omega];rfl
  change Formula.ex (.conj (graphAtom pairIndexPR [((tag.rename Nat.succ).subst σ).rename Nat.succ,x.rename Nat.succ] (.var 0))
    (W.subst (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift σ)))) = _
  rw [hTag,hEnv]
  rfl

theorem pairGraphParity (history : PR 2) (p : PR 3) (v x z : NTerm) (e : Nat→Nat) :
    runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e]=true ↔
      z.eval e=Aperture.Batch.encode (v.eval e) (x.eval e) := by
  rw [runtimeParity history p pairIndexPR _ _ rfl,pairIndexPR,runPair]; rfl

/-- Actual finite ordinary proof transporting arbitrary binary family
formulae when two literal pairing graph facts identify both inputs. -/
def pairFamilyTransport (history : PR 2) (p : PR 3) (Q : Formula) (x v x' v' z : NTerm) :
    StandardProof B (runtimeTruth history p) [(read2 Q x' v').neg,read2 Q x v,
      (graphAtom pairIndexPR [v,x] z).neg,(graphAtom pairIndexPR [v',x'] z).neg] := by
  let Γ := [(graphAtom pairIndexPR [v,x] z).neg,(graphAtom pairIndexPR [v',x'] z).neg]
  let f : Nat→NTerm := fun | 0=>x' | 1=>v' | n+2=>.var n
  let g : Nat→NTerm := fun | 0=>x | 1=>v | n+2=>.var n
  change StandardProof B (runtimeTruth history p) ((Q.subst f).neg::Q.subst g::Γ)
  apply StandardProof.transport _ _ (by intro q hq; simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl <;> trivial)
  intro e hs i
  have h1 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e]≠false :=
    hs (graphAtom pairIndexPR [v,x] z).neg (by simp [Γ])
  have h2 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v'.eval e,x'.eval e]≠false :=
    hs (graphAtom pairIndexPR [v',x'] z).neg (by simp [Γ])
  have t1 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e]=true := by
    cases h:runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e] <;> simp_all
  have t2 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v'.eval e,x'.eval e]=true := by
    cases h:runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v'.eval e,x'.eval e] <;> simp_all
  have hpair := ((pairGraphParity history p v x z e).mp t1).symm.trans ((pairGraphParity history p v' x' z e).mp t2)
  have he := congrArg Aperture.Batch.decode hpair
  rw [Aperture.Batch.decoded,Aperture.Batch.decoded] at he
  cases i with
  | zero=>exact (congrArg Prod.snd he).symm
  | succ i=>cases i with
    | zero=>exact (congrArg Prod.fst he).symm
    | succ i=>rfl

/-- Actual finite ordinary proof transporting arbitrary binary family
formulae when two literal pairing graph facts identify both inputs. -/
def pairFamilyTransportInst (history : PR 2) (p : PR 3) (Q : Formula) (x v x' v' z : NTerm) (ρ : Nat→NTerm) :
    StandardProof B (runtimeTruth history p) [(inst2 Q x' v' ρ).neg,inst2 Q x v ρ,
      (graphAtom pairIndexPR [v,x] z).neg,(graphAtom pairIndexPR [v',x'] z).neg] := by
  let Γ := [(graphAtom pairIndexPR [v,x] z).neg,(graphAtom pairIndexPR [v',x'] z).neg]
  let f : Nat→NTerm := fun | 0=>x' | 1=>v' | n+2=>ρ n
  let g : Nat→NTerm := fun | 0=>x | 1=>v | n+2=>ρ n
  change StandardProof B (runtimeTruth history p) ((Q.subst f).neg::Q.subst g::Γ)
  apply StandardProof.transport _ _ (by intro q hq; simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl <;> trivial)
  intro e hs i
  have h1 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e]≠false :=
    hs (graphAtom pairIndexPR [v,x] z).neg (by simp [Γ])
  have h2 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v'.eval e,x'.eval e]≠false :=
    hs (graphAtom pairIndexPR [v',x'] z).neg (by simp [Γ])
  have t1 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e]=true := by
    cases h:runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v.eval e,x.eval e] <;> simp_all
  have t2 : runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v'.eval e,x'.eval e]=true := by
    cases h:runtimeTruth history p (graphSymbol pairIndexPR) [z.eval e,v'.eval e,x'.eval e] <;> simp_all
  have hpair := ((pairGraphParity history p v x z e).mp t1).symm.trans ((pairGraphParity history p v' x' z e).mp t2)
  have he := congrArg Aperture.Batch.decode hpair
  rw [Aperture.Batch.decoded,Aperture.Batch.decoded] at he
  cases i with
  | zero=>exact (congrArg Prod.snd he).symm
  | succ i=>cases i with
    | zero=>exact (congrArg Prod.fst he).symm
    | succ i=>rfl

#print axioms pairFamilyTransport
end ParameterFreeReaders.Buchholz.ID.Candidates
