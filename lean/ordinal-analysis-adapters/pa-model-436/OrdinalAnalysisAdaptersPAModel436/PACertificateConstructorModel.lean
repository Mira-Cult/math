import OrdinalAnalysisAdaptersPAModel436.PASyntaxConstructorModel

/-! Literal accepted proof constructor operations. These build the
original PA numeric certificate ABI, including proof height; acceptance
is proved in all PRA models, not by a standard soundness argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}
attribute [local irreducible] formHeightPR termHeightPR formValidPR termValidPR

def VProof (p f : M) : Prop := at2 checkedPR p f=S Z

private theorem allBitsIff {k : Nat} (g : List (PR k)) (v : Fin k→M) :
    Aperture.PRA.eval (allBits g) v=S Z ↔ ∀ a∈g,Aperture.PRA.eval a v≠Z := by
  induction g with
  | nil => rw [allBits,constE];simp; rfl
  | cons a g ih =>
    rw [allBits,chooseE]
    by_cases ha : Aperture.PRA.eval a v=Z
    · rw [ha,condZ,Equations.zero]
      simp [ha,Ne.symm (Equations.nz (Z:M))]
    · rw [condNZ ha,ih]
      simp [ha]

private theorem eqBitIff (a b : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (eqBit a b) v≠Z ↔ Aperture.PRA.eval a v=Aperture.PRA.eval b v := by
  rw [eqBit,eqIfE',constE,Equations.zero]
  change (if Aperture.PRA.eval a v=Aperture.PRA.eval b v then S Z else Z)≠Z ↔ _
  split <;> simp_all [Equations.nz]

private theorem formValidBit (f : M) : at1 formValidPR f=Z ∨ at1 formValidPR f=S Z := by
  rw [formValidPR]
  unfold at1
  simp only [chooseE,oneE,Equations.proj,fE,gE,eqIfE',constE,Equations.zero]
  change cond (at1 formHeightPR (G f)) Z (if F f=at1 formHeightPR (G f) then S Z else Z)=Z ∨ cond (at1 formHeightPR (G f)) Z (if F f=at1 formHeightPR (G f) then S Z else Z)=S Z
  by_cases h : at1 formHeightPR (G f)=Z
  · rw [h,condZ];exact .inl rfl
  · rw [condNZ h];split
    · exact .inr rfl
    · exact .inl rfl

theorem proofRead {p f : M} (h : VProof p f) :
    F p≠Z ∧ at1 rows (G p)=pairN (F p) (G f) ∧ VForm f := by
  let v := vec p f
  have h' : Aperture.PRA.eval checkedPR v=S Z := h
  unfold checkedPR at h'
  rw [allBitsIff] at h'
  have h1 := h' _ (List.mem_cons_self)
  -- Expose the four exact guard entries with no shadow proof index.
  have hh : F (at1 rows (G p))≠Z := by
    simp only [htModel,oneE,rawModel,Equations.proj] at h1
    exact h1
  have hh' : F (at1 rows (G p))=F p := by
    have e := h' (eqBit (ht (one rows (raw (.proj 0)))) (ht (.proj 0))) (by simp)
    rw [eqBitIff,htModel,oneE,rawModel,htModel,Equations.proj] at e
    exact e
  have hq : G (at1 rows (G p))=G f := by
    have e := h' (eqBit (raw (one rows (raw (.proj 0)))) (raw (.proj 1))) (by simp)
    rw [eqBitIff,rawModel,oneE,rawModel,rawModel,Equations.proj] at e
    rw [Equations.proj] at e
    exact e
  have valid : VForm f := by
    have e := h' (formOK (.proj 1)) (by simp)
    rw [formOKModel,Equations.proj] at e
    change at1 formValidPR f≠Z at e
    rcases formValidBit f with bad|good
    · exact False.elim (e bad)
    · exact good
  exact ⟨hh' ▸ hh,by rw [← hh',← hq,decodePair],valid⟩

def proofWord : List (PR k) → PR k
  | [] => .zero
  | a::l => inc (Aperture.Code.pair a (proofWord l))

theorem proofWordEval (w : List (PR k)) (v : Fin k→M) : Aperture.PRA.eval (proofWord w) v=word (w.map (fun p=>Aperture.PRA.eval p v)) := by
  induction w with
  | nil => exact Equations.zero _
  | cons a w ih => simp only [proofWord,incE,pairE,ih,List.map,word,consN]

def proofNode (tag : Nat) (w : List (PR k)) (height : PR k) := Aperture.Code.pair height (tagged tag (proofWord w))

theorem proofNodeEval (tag : Nat) (w : List (PR k)) (height : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (proofNode tag w height) v=pairN (Aperture.PRA.eval height v) (parentCode tag (w.map (fun p=>Aperture.PRA.eval p v))) := by
  rw [proofNode,pairE,taggedModel,proofWordEval,parentCode]

def genProof (x q c : PR k) := proofNode 1 [x,q,raw c] (inc (ht c))
def mpProof (p q c d : PR k) := proofNode 0 [p,q,raw c,raw d] (inc (maxPR (ht c) (ht d)))

theorem genProofValid (x q c : PR k) (v : Fin k→M) (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval q v)) :
    VProof (Aperture.PRA.eval (genProof x q c) v) (Aperture.PRA.eval (mkAll x q) v) := by
  obtain ⟨hn,hr,hq⟩ := proofRead hc
  have hv := validAll x q v hq
  unfold genProof
  rw [proofNodeEval,incE,htModel]
  simp only [List.map,rawModel]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · rw [genRow _ _ _ _ hq hn hr]
    rw [mkAll,canonFE,all,binModel,rawModel,sndPair]
  · exact hv

theorem mpProofValid (p q c d : PR k) (v : Fin k→M)
    (hc : VProof (Aperture.PRA.eval c v) (Aperture.PRA.eval (mkImp p q) v))
    (hd : VProof (Aperture.PRA.eval d v) (Aperture.PRA.eval p v))
    (hq : VForm (Aperture.PRA.eval q v)) :
    VProof (Aperture.PRA.eval (mpProof p q c d) v) (Aperture.PRA.eval q v) := by
  obtain ⟨hn,hr,_⟩ := proofRead hc
  obtain ⟨hk,hs,hp⟩ := proofRead hd
  rw [mkImp,canonFE,imp,binModel,rawModel,rawModel,sndPair] at hr
  unfold mpProof
  rw [proofNodeEval,incE,maxModel,htModel,htModel]
  simp only [List.map,rawModel]
  unfold VProof
  apply acceptRow
  · exact Equations.nz _
  · exact mpRow _ _ _ _ _ _ hp hq hn hk hr hs
  · exact hq

#print axioms genProofValid
#print axioms mpProofValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
