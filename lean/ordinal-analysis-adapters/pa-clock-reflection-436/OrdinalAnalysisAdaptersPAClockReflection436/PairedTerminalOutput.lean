import OrdinalAnalysisAdaptersPAClockReflection436.PairedMateExecution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR formSubPR
/-- Substitution leaves the outer logical tag unchanged, including
literal equality and strict-inequality tags. -/
theorem mateTags (d:MateData M)(h:d.Valid):F d.pos=F d.neg:=by
  let a:=F (G d.body);let b:=G (G d.body)
  have eq:pairN (F d.body) (G d.body)=d.body:=decodePair _
  have ep:pairN a b=G d.body:=decodePair _
  by_cases h0:F d.body=Z
  · have ed:d.body=pairN (lit 0) (pairN a b):=by rw [ep,show (lit 0:M)=Z from rfl,←h0,eq]
    unfold MateData.pos MateData.neg substN;rw [ed,subAtom 0 _ _ _ (.inl rfl),subAtom 0 _ _ _ (.inl rfl),fstPair,fstPair]
  by_cases h1:F d.body=O
  · have ed:d.body=pairN (lit 1) (pairN a b):=by rw [ep,show (lit 1:M)=O from rfl,←h1,eq]
    unfold MateData.pos MateData.neg substN;rw [ed,subAtom 1 _ _ _ (.inr rfl),subAtom 1 _ _ _ (.inr rfl),fstPair,fstPair]
  by_cases h3:F d.body=lit 3
  · have ed:d.body=impN a b:=by unfold impN;rw [ep,←h3,eq]
    obtain ⟨p,n⟩:=mateImp d a b ed;rw [p,n,impN,impN,fstPair,fstPair]
  by_cases h4:F d.body=lit 4
  · have ed:d.body=negN (G d.body):=by unfold negN;rw [←h4,eq]
    obtain ⟨p,n⟩:=mateNeg d _ ed;rw [p,n,negN,negN,fstPair,fstPair]
  by_cases h5:F d.body=lit 5
  · have ed:d.body=allN a b:=by unfold allN;rw [ep,←h5,eq]
    obtain ⟨p,n⟩:=mateAll d a b ed;rw [p,n,allN,allN,fstPair,fstPair]
  have bad:=formOther (F d.body) (G d.body) h0 h1 h3 h4 h5
  rw [eq] at bad;exact False.elim (h.1 bad)

/-- A literal terminal certificate carrying exactly a signed original
arithmetic atom and its actual retained side sequent. -/
def terminalAtom (z e:M):Prop:=member (F z) (G z)∧(F (G (F z))=Z∨F (G (F z))=O)∧
    ((F (F z)=Z∧atomTruth (G (F z)) e)∨(F (F z)=O∧¬atomTruth (G (F z)) e))

def pairedProofOutput (q w e:PR k):PR k:=
  let p:=.comp runPairedPR (Fin.cases (one pairedCountPR q) (Fin.cases q (fun _=>w)))
  let s:=one second p
  Aperture.Code.pair (two pairTrueLiteralPR s e) (one seqP s)

theorem pairedProofOutputRead (q w e:PR k)(v:Fin k→M):
    let p:=runPaired (pairedCount (eval q v)) (eval q v) (eval w v)
    eval (pairedProofOutput q w e) v=pairN (pairTrueLiteral (G p) (eval e v)) (seqM (G p)):=by
  unfold pairedProofOutput
  simp only [pairE,twoE,oneE,gE]
  let u:PR k:=.comp runPairedPR (Fin.cases (one pairedCountPR q) (Fin.cases q (fun _=>w)))
  have er:eval u v=runPaired (pairedCount (eval q v)) (eval q v) (eval w v):=by
    unfold u runPaired at3 pairedCount pairedCountPR pairCount
    rw [Equations.comp]
    congr 1
    funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) j) j
    · rw [Fin.cases_zero,oneE];unfold at1;rw [oneE];rfl
    all_goals rfl
  rw [er];rfl

/-- One actual PR output program for every bounded paired proof run.
It prints a real signed arithmetic atom, not merely a semantically
true raw formula. -/
theorem pairedProofOutputValid (q w e:PR k)(v:Fin k→M)(h:pairedValid (eval q v)):
    terminalAtom (eval (pairedProofOutput q w e) v) (eval e v):=by
  rw [pairedProofOutputRead]
  let p:=runPaired (pairedCount (eval q v)) (eval q v) (eval w v)
  have hv:pairedValid p:=runPairedValid _ _ _ h
  let d:=mateDecode (F p)
  have hd:d.Realizes (G p):=(mateRealizesExact _ _).mp hv
  have hz:F (pairRule (G p) Z)=Z:=pairedBoundedStop _ _ h
  obtain ⟨_,shape,mem,sign⟩:=mateTerminal d (G p) Z (eval e v) hd hz
  have same:F (plusM (G p))=F (minusM (G p)):=by rw [hd.2.1,hd.2.2.1];exact mateTags d hd.1
  unfold terminalAtom
  rw [fstPair,sndPair]
  refine ⟨mem,?_⟩
  rcases sign with ⟨s,t⟩|⟨s,t⟩
  · rw [s,rawPos,fstPair,sndPair];exact ⟨shape,.inl ⟨rfl,t⟩⟩
  · rw [s,rawNeg,fstPair,sndPair];exact ⟨same ▸ shape,.inr ⟨rfl,t⟩⟩
#print axioms mateTags
#print axioms pairedProofOutputValid
end PALogic.Spec.PA.Signed.PairedIdentity
