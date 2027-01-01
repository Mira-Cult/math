import OrdinalAnalysisAdaptersPAClockReflection436.StackSplitTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def dataAppendCheck : PR 2 :=
  let p:=PR.proj (0:Fin 2)
  let t:=one first (.proj 1)
  let n:=one second (.proj 1)
  let d:=two dataPR t n
  eqIf (two dataPR (two appendPR p t) n)
    (pair (one first d) (two appendPR p (one second d))) (constant 1) .zero
theorem dataAppendCheckExact (p t n:M):
    at2 dataAppendCheck p (pairN t n)=O ↔
      dataM (appendM p t) n=pairN (succM t n) (appendM p (fundM t n)) := by
  unfold dataAppendCheck at2
  simp only [eqIfE',twoE,oneE,Equations.proj,constE,Equations.zero,fE,gE,pairE]
  change (if dataM (appendM p (F (pairN t n))) (G (pairN t n))=
    pairN (succM (F (pairN t n)) (G (pairN t n)))
      (appendM p (fundM (F (pairN t n)) (G (pairN t n)))) then O else Z)=O ↔ _
  rw [fstPair,sndPair]
  split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
theorem dataAppend (p t n:M)(ht:t≠Z):
    dataM (appendM p t) n=pairN (succM t n) (appendM p (fundM t n)) := by
  apply (dataAppendCheckExact p t n).mp
  apply strongBool
  intro q ih
  apply (dataAppendCheckExact q t n).mpr
  rcases splitWord q with z|⟨e,r,eq⟩
  · rw [z,appendZero,appendZero,succM,fundM]
    exact (decodePair _).symm
  · rw [eq,appendCons,dataCons,ite_eq_right]
    · have sub: dataM (appendM r t) n=pairN (succM t n) (appendM r (fundM t n)):=
        (dataAppendCheckExact r t n).mp (ih r (eq ▸ consGrows e r))
      rw [succM,fundM,sub,fstPair,sndPair,appendCons]
    · by_cases rz:r=Z
      · rw [rz,appendZero];exact ht
      · exact appendNonempty _ _ rz

theorem fundAppend (p t n:M)(ht:t≠Z):
    fundM (appendM p t) n=appendM p (fundM t n) := by
  unfold fundM
  rw [dataAppend p t n ht,sndPair];rfl
theorem succAppend (p t n:M)(ht:t≠Z):
    succM (appendM p t) n=succM t n := by
  unfold succM
  rw [dataAppend p t n ht,fstPair];rfl

/-- Literal numerical identity: the reverse-stack CNF takes exactly one
ordinary Hardy fundamental-sequence step at the current value. -/
theorem hardyRankStep (s:M)(hs:F s≠Z):
    rankM (at1 movePR s)=fundM (rankM s) (G s) := by
  obtain ⟨a,r,eq⟩:=(splitWord (F s)).resolve_left hs
  have es:s=pairN (consN a r) (G s):=by rw [←eq];exact (decodePair s).symm
  rw [es,rankPair,reverseCons,sndPair,fundAppend _ (consN a Z) _ (show consN a Z≠Z from Equations.nz _),fundCons]
  rw [ite_eq_left rfl,moveConsModel]
  by_cases az:a=Z
  · rw [ite_eq_left az,ite_eq_left az,rankPair,appendRightZero]
  · rw [ite_eq_right az,ite_eq_right az]
    by_cases he:succM a (G s)=Z
    · rw [ite_eq_left he,ite_eq_left he,rankPair,reverseCons]
    · rw [ite_eq_right he,ite_eq_right he,rankPair,reverseCopies]

/-- The numerical parameter increments precisely in the successor case
of the ordinary CNF rank, and is unchanged otherwise. -/
theorem hardyValueStep (s:M)(hs:F s≠Z):
    G (at1 movePR s)=if succM (rankM s) (G s)=Z then G s else S (G s) := by
  obtain ⟨a,r,eq⟩:=(splitWord (F s)).resolve_left hs
  have es:s=pairN (consN a r) (G s):=by rw [←eq];exact (decodePair s).symm
  rw [es,rankPair,reverseCons,sndPair,succAppend _ (consN a Z) _ (show consN a Z≠Z from Equations.nz _)]
  rw [moveConsModel]
  change _=(if F (dataM (consN a Z) (G s))=Z then _ else _)
  rw [dataCons,ite_eq_left rfl]
  by_cases az:a=Z
  · rw [ite_eq_left az,ite_eq_left az,fstPair,ite_eq_right (show (O:M)≠Z from Equations.nz _),sndPair]
  · rw [ite_eq_right az,ite_eq_right az,fstPair,ite_eq_left rfl,sndPair]
#print axioms dataAppend
#print axioms hardyRankStep
#print axioms hardyValueStep
end Aperture.PRA.LiteralDiagonal.Model
