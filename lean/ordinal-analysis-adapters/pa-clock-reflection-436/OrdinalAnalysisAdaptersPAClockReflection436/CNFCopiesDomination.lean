import OrdinalAnalysisAdaptersPAClockReflection436.CNFNormModel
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
theorem lessOpposite (a b:M)(ne:a≠b)(h:lessM a b=Z):lessM b a=O := by
  have q:=pairOrderM a b
  rw [PairOrder,ite_eq_right ne] at q
  rcases q with q|q
  · rw [h] at q;exact False.elim (Equations.nz _ q.1.symm)
  · exact q.2
theorem copiesAdd (i j a r:M):copiesM (i⊕ₚj) a r=copiesM j a (copiesM i a r) := by
  apply Model.induction (fun j=>copiesM (i⊕ₚj) a r=copiesM j a (copiesM i a r)) (by unfold copiesM;pra_matrix)
  · rw [addZ,copiesZero]
  · intro k ih;rw [addS,copiesSucc,copiesSucc,ih]
theorem appendCopiesSelf (i j a:M):appendM (copiesM i a Z) (copiesM j a Z)=copiesM (j⊕ₚi) a Z := by
  rw [appendCopies,appendZero,copiesAdd]
theorem copiesWeakMono (i j a:M)(h:i≤ₚj):
    copiesM i a Z=copiesM j a Z∨lessM (copiesM i a Z) (copiesM j a Z)=O := by
  have e:i⊕ₚ(j⊖ₚi)=j:=invSub _ _ h
  have s:appendM (copiesM i a Z) (copiesM (j⊖ₚi) a Z)=copiesM j a Z:=by rw [appendCopiesSelf,addComm,e]
  rcases casesZS (j⊖ₚi) with z|⟨u,z⟩
  · rw [z,copiesZero,appendRightZero] at s;exact .inl s
  · apply Or.inr
    rw [←s]
    nth_rewrite 1 [←appendRightZero (copiesM i a Z)]
    apply appendLess
    rw [z,copiesSucc]
    exact lessZeroLeft _ (Equations.nz _)

def copiesSelfCheck : PR 2 :=
  let b:=PR.proj (0:Fin 2)
  let c:=one first (one normDataPR b)
  chooseZero b (constant 1)
    (eqIf (one validCode b) (constant 1) (two rawLess b (three copiesPR (inc c) (hd b) .zero)) (constant 1))
theorem copiesSelfCheckExact (b n:M):at2 copiesSelfCheck b n=O ↔
    (b≠Z→validM b=O→lessM b (copiesM (S (runCoeffM b)) (head b) Z)=O) := by
  unfold copiesSelfCheck at2
  simp only [chooseE,eqIfE',constE,Equations.proj,oneE,twoE,threeE,incE,fE,headE,Equations.zero]
  change cond b O (if validM b=O then lessM b (copiesM (S (runCoeffM b)) (head b) Z) else O)=O ↔ _
  by_cases z:b=Z
  · rw [z,condZ];simp
  · rw [condNZ z]
    by_cases v:validM b=O
    · rw [ite_eq_left v];exact ⟨fun h _ _=>h,fun h=>h z v⟩
    · rw [ite_eq_right v];exact ⟨fun _ _ q=>False.elim (v q),fun _=>rfl⟩
theorem copiesSelfDomination (b:M)(nz:b≠Z)(vb:validM b=O):
    lessM b (copiesM (S (runCoeffM b)) (head b) Z)=O := by
  have all:∀ b:M,at2 copiesSelfCheck b Z=O := by
    apply strongBool
    intro b ih
    apply (copiesSelfCheckExact _ _).mpr
    intro nz vb
    obtain ⟨e,r,eq⟩:=(splitWord b).resolve_left nz
    rw [eq] at vb
    obtain ⟨ve,vr,ho⟩:=validParts _ _ vb
    rw [eq,runCoeffCons,headCons,coeffCons]
    by_cases rz:r=Z
    · rw [ite_eq_left rz,show (O:M)=S Z from rfl,copiesSucc,copiesSucc,copiesZero,lessCons,ite_eq_left rfl,rz]
      exact lessZeroLeft _ (Equations.nz _)
    · rw [ite_eq_right rz]
      by_cases he:e=head r
      · rw [ite_eq_left he,copiesSucc,lessCons,ite_eq_left rfl,he]
        exact (copiesSelfCheckExact _ _).mp (ih r (eq ▸ consGrows e r)) rz vr
      · rw [ite_eq_right he,show (O:M)=S Z from rfl,copiesSucc,copiesSucc,copiesZero,lessCons,ite_eq_left rfl]
        have lt:lessM (head r) e=O:=lessOpposite _ _ he (ho.resolve_left rz)
        rw [consParts r rz]
        apply headLower
        exact lt
  exact (copiesSelfCheckExact _ _).mp (all b) nz vb
theorem copiesBound (b e n:M)(vb:validM b=O)(hb:runCoeffM b≤ₚn)
    (h:b=Z∨lessM (head b) e=O∨head b=e):
    lessM b (copiesM (S n) e Z)=O := by
  rcases h with z|h
  · rw [z,copiesSucc];exact lessZeroLeft _ (Equations.nz _)
  · by_cases z:b=Z
    · rw [z,copiesSucc];exact lessZeroLeft _ (Equations.nz _)
    · rcases h with lt|eq
      · rw [copiesSucc,consParts b z];exact headLower _ _ _ _ lt
      · rw [←eq]
        have a:=copiesSelfDomination b z vb
        rcases copiesWeakMono (S (runCoeffM b)) (S n) (head b) (leSucc hb) with q|q
        · rwa [q] at a
        · exact lessTrans _ _ _ a q
#print axioms copiesSelfDomination
#print axioms copiesBound
end Aperture.PRA.LiteralDiagonal.Model
