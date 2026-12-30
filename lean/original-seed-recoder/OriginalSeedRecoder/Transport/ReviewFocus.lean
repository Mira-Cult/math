import OriginalSeedRecoder.Transport.ReviewLists

/-! Insertion and removal use the same bounded traversal. On arbitrary
    data the number of visits is bounded by min(index, length), including
    the too-short case. Reconcile that bound with the actual input budget. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (less small large leOrLt lessE)

def mLen (i j : M) := less i j i j
theorem mLE (i j : M) : mLen i j ≤ₚ i := by
  unfold mLen;rcases leOrLt j i with h|h
  · rw [large h];exact h
  · rw [small h];exact leR _
theorem mZ (j : M) : mLen Z j = Z := by
  unfold mLen;rcases leOrLt j Z with h|h
  · rw [large h];rcases ltOrEq h with k|k
    · exact False.elim (noSuccZ _ k)
    · exact k
  · rw [small h]
theorem mR (i : M) : mLen i Z = Z := large (leZ _) _ _
theorem mS (i j : M) : mLen (S i) (S j) = S (mLen i j) := by
  unfold mLen;rcases leOrLt j i with h|h
  · rw [large h,large (leSucc h)]
  · rw [small h,small (leSucc h)]

def focusProfile : Profile := ⟨chooseZero arg .zero (constant 1),one pred arg,.zero⟩
def focusRank : E :=
  let i := left (right arg)
  let n := via Rows.widthCode (right (right arg))
  ltIf i n i n
def fs : Schema := ⟨focusMachine,focusRank,focusProfile⟩
def job (m i l : M) := pairN m (pairN i l)
def base (m l : M) := cond m (tail l) (consN (P m) l)

theorem fMode (x : M) : focusProfile.mode x = cond x Z O := by
  simp only [Profile.mode,focusProfile,at1,pra_eval];rfl
theorem fLeft (x : M) : focusProfile.L x = P x := by
  simp only [Profile.L,focusProfile,at1,pra_eval];rfl
theorem fSafe : focusProfile.Safe M := by
  intro i h
  have k : i ≠ Z := fun e => h (by rw [fMode,e,condZ])
  rw [fLeft,show focusProfile.R i = Z from Equations.zero _,addZ,pos k]
  exact leR _

theorem fSyntax (m i l : M) : fs.syntaxN (job m i l) = mLen i (Rows.width l) := by
  simp only [Schema.syntaxN,fs,focusRank,job,at1,lessE,pra_eval];rfl
theorem fStart (m i l : M) :
    at1 fs.w.enter (job m i l) =
    cond i (ret (base m l))
      (cond l (ret Z) (req (job m (P i) (tail l)) (head l))) := by
  simp only [fs,focusMachine,job,at1,pra_eval,base];rfl
theorem fEnd (x l : M) : at1 fs.w.back (pairN x l) = ret (consN x l) := by
  simp only [fs,focusMachine,at1,pra_eval]

theorem fValid : fs.Valid M := by
  refine ⟨fSafe,?_⟩
  intro v
  obtain ⟨m,i,l,rfl⟩ : ∃ m i l, v = job m i l :=
    ⟨F v,F (G v),G (G v),by rw [job,pair_decode,pair_decode]⟩
  simp only [Schema.Local,fSyntax,show fs.geometry = focusProfile from rfl,
    fMode,fLeft,fStart]
  by_cases e : i = Z
  · rw [e,mZ,condZ,condZ];exact .inl ⟨rfl,_,rfl⟩
  obtain ⟨j,rfl⟩ : ∃ j, i = S j := ⟨P i,(pos e).symm⟩
  rcases splitCons l with e|⟨x,r,e⟩
  · rw [e,Rows.widthNil,mR,condZ,condS,condZ];exact .inl ⟨rfl,_,rfl⟩
  · rw [e,Rows.widthCons,mS,condS,condS,headCons,tailCons,predS,predS]
    rw [condNZ (show consN x r ≠ Z from Equations.nz _)]
    exact .inr ⟨Equations.nz _,_,_,rfl,fSyntax ..,.inl ⟨by first | rfl | exact True.intro,
      fun _ => ⟨_,fEnd ..⟩⟩⟩

theorem fOutput (m i l : M) : fs.output (job m i l) = updateM m i l := by
  have t := fs.every fValid (job m i l) Z
  have b := t.1
  rw [fSyntax] at b
  exact (complete t.2 (leTrans b (quadMono (mLE i (Rows.width l))))).symm

theorem updateZ (m l : M) : updateM m Z l = base m l := by
  rw [←fOutput]
  apply Schema.output0
  rw [fStart,condZ]

theorem updateNil (m i : M) : updateM m (S i) Z = Z := by
  rw [←fOutput]
  apply Schema.output0
  rw [fStart,condS,condZ]

theorem updateS (m i x l : M) :
    updateM m (S i) (consN x l) = consN x (updateM m i l) := by
  rw [←fOutput]
  refine Schema.output1 _ fValid (j:=job m i l) (k:=x) ?_ ?_ ?_ ?_
  · rw [fSyntax,Rows.widthCons,mS,show fs.geometry = focusProfile from rfl,fMode,condS]
  · rw [fStart,condS,condNZ (show consN x l ≠ Z from Equations.nz _),headCons,tailCons,predS]
  · rw [fSyntax,fSyntax,Rows.widthCons,mS,show fs.geometry = focusProfile from rfl,fLeft,predS]
  · rw [fOutput,fEnd]

#print axioms updateZ
#print axioms updateS
#print axioms updateNil
end Aperture.PRA.Finite.Checker
