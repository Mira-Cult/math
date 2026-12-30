import NativeOneAskMacro
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem askPathShallow (qu tf cf : PR 1) (q w : X)
    (ha : tagN q = lit 5) (hf : idShape (l q))
    (h : ck (nativeInterface (macroPR qu sourceRelPR) tf cf) w q ≠ Z) :
    width w ≤ₚ S Z := by
  rcases Exec.leOrLt (width w) (S Z) with e|e
  · exact e
  exfalso
  let I := nativeInterface (macroPR qu sourceRelPR) tf cf
  have h0 : Z <ₚ width w := leTrans (leStep _) e
  have e0 : ckAt I Z w q = S q := by simp [ckAt,ckRun,runZ,sndPair]
  obtain ⟨_,_,_,_,_,_,hp⟩ := nativePathGuard qu sourceRelPR tf cf w q Z h0 h
  change ckAt I (S Z) w q = at3 (macroPR qu sourceRelPR) (P (ckAt I Z w q)) _ _ at hp
  rw [e0,predS] at hp
  have hlive := ckPrefixLive I w q (S Z) h0 h
  rw [hp] at hlive
  have hshape := macroAskOutput qu q _ _ ha hf hlive
  have hshape' : postAskShape (P (ckAt I (S Z) w q)) := by rwa [hp]
  have hraw := ckPrefixRawStep I w q (S Z) e h
  have hnext := ckPrefixLive I w q (S (S Z)) e h
  rw [hraw] at hnext
  exact hnext (postAskNoMacro qu tf cf _ _ _ hshape')

theorem widthOne (w : X) (h : width w ≤ₚ S Z) :
    w = Z ∨ ∃ a, w = consN a Z := by
  rcases Specialize.split w with e|⟨a,t,e⟩
  · exact .inl e
  · rw [e,widthCons] at h
    have hz := lePred h
    have eq : width t = Z := by simpa [LEq,subZ] using hz
    have ht := widthEnd t
    rw [eq,dropZ] at ht
    exact .inr ⟨a,e.trans (congrArg (consN a) ht)⟩

theorem scanStop (a b k : X) (hk : k ≠ Z) :
    at1 scanStepPR (scanStateM a b k) = scanStateM a b k := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,condNZ hk]

theorem scanEmpty (b : X) :
    at1 scanStepPR (scanStateM Z b Z) = scanStateM Z b (S (S Z)) := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,condZ]

theorem scanSingles (a b : X) :
    at1 scanStepPR (scanStateM (consN a Z) (consN b Z) Z) =
      Exec.less (F a) (F b) (scanStateM (consN a Z) (consN b Z) O)
        (Exec.less (F b) (F a) (scanStateM (consN a Z) (consN b Z) (S (S Z))) (scanStateM Z Z Z)) := by
  unfold at1 scanStepPR scanStateM
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  change cond (consN a Z) _ _ = _
  unfold consN
  rw [condS,condS]
  have h₁ : head (S (pairN a (Z:X))) = a := headCons _ _
  have h₂ : head (S (pairN b (Z:X))) = b := headCons _ _
  have h₃ : tail (S (pairN a (Z:X))) = Z := tailCons _ _
  have h₄ : tail (S (pairN b (Z:X))) = Z := tailCons _ _
  simp only [Exec.lessE,oneE,Equations.proj,pairE,incE,Equations.zero,fE,gE,headE,tailE,Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair]
  rw [h₁,h₂,h₃,h₄]
  rfl

theorem compareScan (a b : X) : at2 indexComparePR a b = O ↔
    Aperture.PRA.G (Aperture.PRA.G (run scanStepPR (S a) (scanStateM a b Z))) = O := by
  unfold at2 indexComparePR
  classical
  rw [eqIfModel]
  simp only [oneE,twoE,Equations.proj,pairE,incE,Equations.zero,gE,iterE]
  change (if Aperture.PRA.G (Aperture.PRA.G (run scanStepPR (S a) (scanStateM a b Z))) = O then O else Z) = O ↔ _
  split <;> simp_all [O]
  exact (Equations.nz _).symm

theorem indexEmpty (b : X) : at2 indexComparePR Z b ≠ O := by
  intro h
  have he := (compareScan Z b).mp h
  rw [runS,runZ,scanEmpty,scanStateM,sndPair,sndPair] at he
  exact Equations.nz _ (Equations.inj _ _ he)

theorem indexSingles (a b : X) (h : at2 indexComparePR (consN a Z) (consN b Z) = O) :
     F a <ₚ F b := by
  have he := (compareScan _ _).mp h
  rcases Exec.leOrLt (F b) (F a) with e|e
  · exfalso
    have firstRun : run scanStepPR (S Z) (scanStateM (consN a Z) (consN b Z) Z) =
      Exec.less (F b) (F a) (scanStateM (consN a Z) (consN b Z) (S (S Z))) (scanStateM Z Z Z) := by
      rw [runS,runZ,scanSingles,Exec.large e]
    rcases Exec.leOrLt (F a) (F b) with e'|e'
    · rw [Exec.large e'] at firstRun
      have secondRun : run scanStepPR (S (S Z)) (scanStateM (consN a Z) (consN b Z) Z) =
        scanStateM Z Z (S (S Z)) := by rw [runS,firstRun,scanEmpty]
      have bound : S (S Z) ≤ₚ S (consN a Z) := by
        apply leSucc
        exact leSucc (leZ _)
      have final := pad secondRun (scanStop _ _ _ (Equations.nz _)) bound
      rw [final,scanStateM,sndPair,sndPair] at he
      exact Equations.nz _ (Equations.inj _ _ he)
    · rw [Exec.small e'] at firstRun
      have final := pad firstRun (scanStop _ _ _ (Equations.nz _)) (leSucc (leZ (consN a Z)))
      rw [final,scanStateM,sndPair,sndPair] at he
      exact Equations.nz _ (Equations.inj _ _ he)
  · exact e

#print axioms askPathShallow
#print axioms indexSingles
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def rawN (a : X) := a ⊖ₚ S (S Z)
def validM (I : Interface) (q : Nat) (a : X) := at1 (validCodePR I q) a
theorem validModel (I : Interface) (q : Nat) (a : X) :
    validM I q a =
      Exec.less a (S (S Z)) O (cond (ck I (rawN a) (lit q)) Z O) := by
  unfold validM at1 validCodePR rawN
  rw [Exec.lessE]
  simp only [Equations.proj,Equations.zero,constModel,chooseE,twoE,subE]
  rfl

theorem rawSmallIfValid (qu tf cf : PR 1) (q : Nat) (a : X)
    (ha : tagN (lit q : X) = lit 5) (hf : idShape (l (lit q : X)))
    (hv : validM (nativeInterface (macroPR qu sourceRelPR) tf cf) q a ≠ Z)
    (hs : S (S Z) ≤ₚ a) :
    rawN a = Z ∨ ∃ u, rawN a = consN u Z := by
  rw [validModel,Exec.large hs] at hv
  have hc : ck (nativeInterface (macroPR qu sourceRelPR) tf cf) (rawN a) (lit q) ≠ Z := by
    intro e; rw [e,condZ] at hv; exact hv rfl
  exact widthOne _ (askPathShallow qu tf cf _ _ ha hf hc)

def askPhasePR (I : Interface) (q : Nat) : PR 1 :=
  chooseZero (validCodePR I q) .zero
    (ltIf (.proj 0) (constantPR 2) (constantPR 1)
      (chooseZero (sub (.proj 0) (constantPR 2)) (constantPR 3) (constantPR 2)))
def askKeyPR (I : Interface) (q : Nat) : PR 1 :=
  eqIf (askPhasePR I q) (constantPR 2)
     (one first (hd (sub (.proj 0) (constantPR 2)))) (.proj 0)
def phaseN (I : Interface) (q : Nat) (a : X) := at1 (askPhasePR I q) a
def keyN (I : Interface) (q : Nat) (a : X) := at1 (askKeyPR I q) a

theorem phaseModel (I : Interface) (q : Nat) (a : X) :
    phaseN I q a = cond (validM I q a) Z
      (Exec.less a (S (S Z)) O (cond (rawN a) (lit 3) (lit 2))) := by
  unfold phaseN validM rawN askPhasePR at1
  simp only [chooseE,Equations.zero,constModel,Exec.lessE,Equations.proj,subE]
  rfl

theorem keyTwo (I : Interface) (q : Nat) (a : X) (h : phaseN I q a = lit 2) :
    keyN I q a = F (head (rawN a)) := by
  unfold keyN at1 askKeyPR
  rw [eqIfSame]
  · simp only [oneE,pra_eval,Equations.proj,Aperture.PRA.push,Fin.cases_zero,constModel]
    rfl
  · rw [constModel]
    exact h

theorem keyOther (I : Interface) (q : Nat) (a : X) (h : phaseN I q a ≠ lit 2) :
    keyN I q a = a := by
  unfold keyN at1 askKeyPR
  rw [eqIfDiff]
  · exact Equations.proj _ _
  · rw [constModel]
    exact h

theorem phaseZero (I : Interface) (q : Nat) (a : X) (h : validM I q a = Z) :
    phaseN I q a = lit 0 := by rw [phaseModel,h,condZ]; rfl

theorem phaseLow (I : Interface) (q : Nat) (a : X) (h : validM I q a ≠ Z)
    (ha : a <ₚ S (S Z)) : phaseN I q a = lit 1 := by
  rw [phaseModel,condNZ h,Exec.small ha]; rfl

theorem phaseEmpty (I : Interface) (q : Nat) (a : X) (h : validM I q a ≠ Z)
    (ha : S (S Z) ≤ₚ a) (hz : rawN a = Z) : phaseN I q a = lit 3 := by
  rw [phaseModel,condNZ h,Exec.large ha,hz,condZ]

theorem phaseSingle (I : Interface) (q : Nat) (a : X) (h : validM I q a ≠ Z)
    (ha : S (S Z) ≤ₚ a) (hz : rawN a ≠ Z) : phaseN I q a = lit 2 := by
  rw [phaseModel,condNZ h,Exec.large ha,condNZ hz]

theorem ltLit (a b : Nat) (h : a < b) : (lit a : X) <ₚ lit b := by
  change S (lit a : X) ≤ₚ lit b
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    cases a with
    | zero => exact leSucc (leZ _)
    | succ a => exact leSucc (ih a (by omega))

theorem neqLit {a b : Nat} (h : a ≠ b) : (lit a : X) ≠ lit b := fun e => h (litInj e)

theorem askBefore (qu tf cf : PR 1) (q : Nat) (a b : X)
    (ha : tagN (lit q : X) = lit 5) (hf : idShape (l (lit q : X)))
    (h : at2 (beforeCodePR (nativeInterface (macroPR qu sourceRelPR) tf cf) q) a b = O) :
    let I := nativeInterface (macroPR qu sourceRelPR) tf cf
    phaseN I q a <ₚ phaseN I q b ∨
      phaseN I q a = phaseN I q b ∧ keyN I q a <ₚ keyN I q b := by
  classical
  dsimp only
  let I := nativeInterface (macroPR qu sourceRelPR) tf cf
  change at2 (beforeCodePR I q) a b = O at h
  unfold at2 beforeCodePR at h
  simp only [chooseE,oneE,Exec.lessE,twoE,constModel,subE,Equations.proj,Equations.zero] at h
  change cond (validM I q a) (cond (validM I q b) (Exec.less a b O Z) O)
    (cond (validM I q b) Z (Exec.less a (S (S Z)) (Exec.less a b O Z)
      (Exec.less b (S (S Z)) Z (at2 indexComparePR (rawN a) (rawN b))))) = O at h
  change phaseN I q a <ₚ phaseN I q b ∨
      phaseN I q a = phaseN I q b ∧ keyN I q a <ₚ keyN I q b
  by_cases hva : validM I q a = Z <;> by_cases hvb : validM I q b = Z
  · rw [hva,hvb,condZ,condZ] at h
    have hpa := phaseZero I q a hva
    have hpb := phaseZero I q b hvb
    rw [keyOther I q a (by rw [hpa]; exact neqLit (by decide)),
        keyOther I q b (by rw [hpb]; exact neqLit (by decide))]
    rw [hpa,hpb]
    rcases Exec.leOrLt b a with e|e
    · rw [Exec.large e] at h; exact False.elim (Equations.nz _ h.symm)
    · exact .inr ⟨rfl,e⟩
  · left
    rw [phaseZero I q a hva]
    rcases Exec.leOrLt (S (S Z)) b with hb|hb
    · by_cases e : rawN b = Z
      · rw [phaseEmpty I q b hvb hb e]; exact ltLit 0 3 (by decide)
      · rw [phaseSingle I q b hvb hb e]; exact ltLit 0 2 (by decide)
    · rw [phaseLow I q b hvb hb]; exact ltLit 0 1 (by decide)
  · rw [condNZ hva,hvb,condZ] at h
    exact False.elim (Equations.nz _ h.symm)
  · rw [condNZ hva,condNZ hvb] at h
    rcases Exec.leOrLt (S (S Z)) a with hla|hla
    · rw [Exec.large hla] at h
      rcases Exec.leOrLt (S (S Z)) b with hlb|hlb
      · rw [Exec.large hlb] at h
        rcases rawSmallIfValid qu tf cf q a ha hf hva hla with hza|⟨u,hu⟩
        · rw [hza] at h
          exact False.elim (indexEmpty _ h)
        · have hna : rawN a ≠ Z := by rw [hu]; exact Equations.nz _
          have pa := phaseSingle I q a hva hla hna
          rcases rawSmallIfValid qu tf cf q b ha hf hvb hlb with hzb|⟨v,hv⟩
          · left; rw [pa,phaseEmpty I q b hvb hlb hzb]; exact ltLit 2 3 (by decide)
          · have hnb : rawN b ≠ Z := by rw [hv]; exact Equations.nz _
            have pb := phaseSingle I q b hvb hlb hnb
            rw [hu,hv] at h
            have hl := indexSingles _ _ h
            right
            refine ⟨pa.trans pb.symm,?_⟩
            rw [keyTwo I q a pa,keyTwo I q b pb,hu,hv,headCons,headCons]
            exact hl
      · rw [Exec.small hlb] at h
        exact False.elim (Equations.nz _ h.symm)
    · rw [Exec.small hla] at h
      have pa := phaseLow I q a hva hla
      rcases Exec.leOrLt b a with e|hl
      · rw [Exec.large e] at h; exact False.elim (Equations.nz _ h.symm)
      · rcases Exec.leOrLt (S (S Z)) b with hb|hb
        · left
          rw [pa]
          by_cases e : rawN b = Z
          · rw [phaseEmpty I q b hvb hb e]; exact ltLit 1 3 (by decide)
          · rw [phaseSingle I q b hvb hb e]; exact ltLit 1 2 (by decide)
        · have pb := phaseLow I q b hvb hb
          right
          refine ⟨pa.trans pb.symm,?_⟩
          rw [keyOther I q a (by rw [pa]; exact neqLit (by decide)),
              keyOther I q b (by rw [pb]; exact neqLit (by decide))]
          exact hl
#print axioms askBefore
end NativeLongAsk.FinitePlan.Numeric
