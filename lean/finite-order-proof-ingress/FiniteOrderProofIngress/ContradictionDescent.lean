import StockSponsorPRARecodeAccepted
import OriginalSeedRecoder.Transport.NativeComplete

/-! Exact literal contradiction reduction in the rootless two-header
clock order. This is the proof-first version of the published stage-first
`wide01` program, not an alternative implementation of the order. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace StockSponsor.PRA.Recode
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code
open Aperture.Graded Aperture.Graded.PrimitiveDescent Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.PRA.Finite.Expr.Native
open StockSponsorOriginalRawProof (provesPR)
open DescentReview.Native (falseSeq)
open Aperture.PRA.Joint (yes readYes)

/-- The original proof alone computes the grade, recoded syntax, and
contradiction closure before compilation. -/
def literalLaunchPR : PR 1 := one DescentReview.Raw.run01 inputPR
/-- Variable zero is the original proof, variable one is the stage. -/
def literalMarkPR : PR 2 := two allGrades (.proj 1) (one literalLaunchPR (.proj 0))
def literalHistoryPR : PR 1 := one second (one pred (one second (.proj 0)))
def literalWidthPR : PR 1 := one Aperture.Code.first literalLaunchPR

section Model
variable {M : Type} [Ops M] [Model M]

theorem launchAt (p : M) : at1 literalLaunchPR p = at1 DescentReview.Raw.run01 (at1 inputPR p) := oneE ..
theorem markAt (p n : M) : at2 literalMarkPR p n = at2 allGrades n (at1 literalLaunchPR p) := by
  unfold at2 literalMarkPR
  rw [twoE,oneE,Equations.proj,Equations.proj];rfl

theorem literalMarkExact (p n : M) : at2 literalMarkPR p n = at2 DescentReview.Raw.wide01 n (at1 inputPR p) := by
  rw [markAt,launchAt,DescentReview.Raw.wide01,composed]

theorem literalChainSeat (p n : M) :
    at2 literalMarkPR p n = seat (F (G (at1 literalLaunchPR p))) (F (at1 literalLaunchPR p))
      (History.word reverseDigits (at1 literalLaunchPR p) n) := by
  rw [markAt,allAt]

theorem historyAt (g d w : M) : at1 literalHistoryPR (seat g d w) = w := by
  unfold at1 literalHistoryPR
  simp only [oneE,Equations.proj,gE,predE,arg0,seat,consN,sndPair,predS]

theorem literalHistoryAt (p n : M) :
    at1 literalHistoryPR (at2 literalMarkPR p n) = History.word reverseDigits (at1 literalLaunchPR p) n := by
  rw [literalChainSeat,historyAt]

theorem originalWord (p n i : M) (ok : at1 provesPR p = O) :
    PathAt (at1 gradePR p) DescentReview.Raw.local01 DescentReview.Raw.wide01 (at1 inputPR p) n i := by
  have admitted := closeFromStock (at1 inputPR p) (nativeAccept p ok)
  have v := packedPath checkedLegal (at1 DescentReview.Raw.close (at1 inputPR p)) n i admitted
  rw [show F (at1 DescentReview.Raw.close (at1 inputPR p)) = at1 gradePR p by rw [Aperture.PRA.Finite.Checker.Adapter.closeAt,fstPair,inputAt,fstPair]] at v
  simp only [PathAt,localChain,wideChain,DescentReview.Raw.local01,DescentReview.Raw.wide01,
    DescentReview.Raw.run01,composed,viaAt] at v ⊢
  exact v

theorem literalMarkValid (p n : M) (ok : at1 provesPR p = O) :
    at1 Wide.literalValid (at2 literalMarkPR p n) = O := by
  rw [literalMarkExact]; exact (originalWord p n Z ok).1

/-- The numerical grade register is correct even before admission. -/
theorem literalLaunchGrade (p : M) : F (G (at1 literalLaunchPR p)) = at1 gradePR p := by
  rw [launchAt,DescentReview.Raw.run01,Aperture.PRA.Finite.Expr.Native.viaAt]
  generalize h : at1 DescentReview.Raw.close (at1 inputPR p) = x
  have b : F x = at1 gradePR p := by
    rw [←h,Aperture.PRA.Finite.Checker.Adapter.closeAt,fstPair,inputAt,fstPair]
  unfold at1 Walk.buildCode Walk.stamp
  rw [pairE,pairE,sndPair,fstPair]
  unfold Aperture.Code.left Walk.arg
  rw [oneE,Equations.proj]
  exact b

theorem literalGrade (p n : M) : F (at2 literalMarkPR p n) = at1 gradePR p := by
  rw [literalChainSeat,seat,fstPair,literalLaunchGrade]

theorem literalWidth (p n : M) : F (Aperture.PRA.P (G (at2 literalMarkPR p n))) = at1 literalWidthPR p := by
  rw [literalChainSeat,seat,sndPair,consN,predS,fstPair]
  unfold at1 literalWidthPR
  rw [oneE,fE]

theorem literalDescentModel (p n : M) (ok : at1 provesPR p = O) :
    at2 Wide.literal (at2 literalMarkPR p (S n)) (at2 literalMarkPR p n) = O := by
  have step (i : M) : at1 Wide.literalValid (seat (F (G (at1 literalLaunchPR p))) (F (at1 literalLaunchPR p)) (History.word reverseDigits (at1 literalLaunchPR p) i)) = O := by
    rw [←literalChainSeat];exact literalMarkValid p i ok
  rw [literalChainSeat,literalChainSeat]
  exact compareGood (step (S n)) (step n) (History.earlier (privateTrace (at1 literalLaunchPR p)) _ _ n)

/-- Exact positional history length, including nonstandard stages. -/
theorem literalLength (p n : M) : Rows.width (at1 literalHistoryPR (at2 literalMarkPR p n)) = n := by
  rw [literalHistoryAt];exact History.wordWidth (privateTrace _) n

theorem literalPrefix (p n i : M) (hi : i <ₚ n) :
    Rows.slot i (at1 literalHistoryPR (at2 literalMarkPR p n)) =
    Rows.slot i (at1 literalHistoryPR (at2 literalMarkPR p (S n))) := by
  rw [literalHistoryAt,literalHistoryAt]
  exact (History.wordSlot (privateTrace _) hi).trans
    (History.wordSlot (privateTrace _) (leTrans hi (leStep n))).symm

theorem literalLastDigit (p n : M) :
    Rows.drop n (at1 literalHistoryPR (at2 literalMarkPR p (S n))) =
    consN (History.event reverseDigits (at1 literalLaunchPR p) n) Z := by
  rw [literalHistoryAt,History.dropWord (privateTrace _) (leStep n),
    History.suffStep (privateTrace _) (leR _),History.suffN]

end Model

/-- The main theorem's exact two-variable object formula. -/
def contradictionMatrix : Fm :=
  let p := Tm.var 0
  let n := Tm.var 1
  let a := Tm.two literalMarkPR p n
  let b := Tm.two literalMarkPR p n.succ
  .imp (yes (.one provesPR p)) (.conj (yes (.one Wide.literalValid a)) (yes (.two Wide.literal b a)))

theorem literalContradictionDescent : Derives plain [] contradictionMatrix := by
  apply complete
  intro M o m a ν u
  simp only [contradictionMatrix,Fm.holds,Fm.holdsConj,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.val]
  intro ok
  exact ⟨literalMarkValid _ _ ok,literalDescentModel _ _ ok⟩

/-- The exact grade and width registers of the same physical mark. -/
def locationMatrix : Fm :=
  let p := Tm.var 0
  let n := Tm.var 1
  let a := Tm.two literalMarkPR p n
  .imp (yes (.one provesPR p)) (.conj
    (.eq (.one Aperture.Code.first a) (.one gradePR p))
    (.eq (.one Aperture.Code.first (.one pred (.one second a))) (.one literalWidthPR p)))

theorem literalLocation : Derives plain [] locationMatrix := by
  apply complete
  intro M o m a ν u
  simp only [locationMatrix,Fm.holds,Fm.holdsConj,readYes,Tm.valOne,Tm.valTwo,Tm.val]
  intro ok
  refine ⟨?_,?_⟩
  · rw [fE];exact literalGrade _ _
  · rw [fE,predE,gE];exact literalWidth _ _

/-- The numerical last digit is the actual next emitted digit. -/
def literalDigitPR : PR 2 := hd (two reverseDigits (inc (.proj 1)) (one literalLaunchPR (.proj 0)))

theorem digitAt {M : Type} [Ops M] [Model M] (p n : M) :
    at2 literalDigitPR p n = History.event reverseDigits (at1 literalLaunchPR p) n := by
  unfold at2 literalDigitPR History.event
  simp only [headE,twoE,incE,oneE,Equations.proj]
  rfl

/-- The first two variables are proof and stage; variable two is an
arbitrary earlier digit index. Both words pass the unchanged public
recognizer. The next history has one extra digit and its dropped suffix
is exactly the emitted singleton. -/
def extensionMatrix : Fm :=
  let p := Tm.var 0
  let n := Tm.var 1
  let i := Tm.var 2
  let a := Tm.two literalMarkPR p n
  let b := Tm.two literalMarkPR p n.succ
  let x := Tm.one literalHistoryPR a
  let y := Tm.one literalHistoryPR b
  let slot (w : Tm) := Tm.one (hd (.proj 0)) (.two (iterate tails) i w)
  .imp (yes (.one provesPR p)) <| .conj (yes (.one Wide.literalValid a)) <|
    .conj (yes (.one Wide.literalValid b)) <|
    .conj (.eq (.one Rows.widthCode x) n) <|
    .conj (.eq (.one Rows.widthCode y) n.succ) <|
    .conj (.eq (.two (iterate tails) n y) (.two (inc (pair (.proj 0) (.proj 1))) (.two literalDigitPR p n) .zero))
      (.imp (.eq (.two (Aperture.Code.sub (.proj 0) (.proj 1)) i.succ n) .zero) (.eq (slot x) (slot y)))

theorem literalExtension : Derives plain [] extensionMatrix := by
  apply complete
  intro M o m a ν u
  simp only [extensionMatrix,Fm.holds,Fm.holdsConj,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,Joint.readHd,Joint.readLt]
  intro ok
  refine ⟨literalMarkValid _ _ ok,literalMarkValid _ _ ok,literalLength _ _,literalLength _ _,?_,?_⟩
  · change Rows.drop _ _ = _
    rw [literalLastDigit,digitAt]
    unfold at2 consN
    rw [incE,pairE,Equations.proj,Equations.proj]
    rfl
  · exact literalPrefix _ _ _

/-- The separate native fixed-grade formula, with its original distinct
accepted-checker and literal Bare comparator. -/
def nativeContradictionMatrix (g : Nat) : Fm :=
  let q := DescentReview.Q.accepts (constant g) Walk.arg falseSeq
  let f := compose DescentReview.Raw.local01 (Aperture.PRA.Finite.Checker.Adapter.entryAt (constant g))
  let a := Tm.two f (.var 1) (.var 0)
  let b := Tm.two f (Tm.var 1).succ (.var 0)
  .imp (yes (.one q (.var 0))) (.conj (yes (.one (Wide.legalCode g) a.succ)) (yes (.two (Aperture.Levels.Widths.bare g) b a)))

theorem nativeLiteralContradiction (g : Nat) : Derives plain [] (nativeContradictionMatrix g) := by
  apply complete
  intro M o m a ν u
  obtain ⟨step,path,_⟩ := atGrade01 g
  have hs := sound step a ν u
  have hp := sound path a ν u
  simp only [levelGoal01,bareMatrix,levelValid01,barePath,prefixMatrix,nativeContradictionMatrix,Fm.holds,Fm.holdsConj,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,Joint.readHd,Joint.readLt] at hs hp ⊢
  intro ok
  exact ⟨(hp ok).1,hs ok⟩

/-- The native proof keeps its specified grade. The width and digit
stream come from its own exact stage-first seed, not from the original
proof recoder (which has a larger minimum scope). -/
def nativeSeedPR (g : Nat) : PR 1 := one DescentReview.Raw.run01
  (Aperture.PRA.Finite.Checker.Adapter.entryAt (constant g))
def nativeStagePR (g : Nat) : PR 2 := compose DescentReview.Raw.local01
  (Aperture.PRA.Finite.Checker.Adapter.entryAt (constant g))
def nativeDigitPR (g : Nat) : PR 2 := hd (two reverseDigits (inc (.proj 1)) (one (nativeSeedPR g) (.proj 0)))

section NativeModel
variable {M : Type} [Ops M] [Model M]

theorem nativeStageAt (g : Nat) (p n : M) :
    at2 (nativeStagePR g) n p = pairN (F (at1 (nativeSeedPR g) p))
      (History.word reverseDigits (at1 (nativeSeedPR g) p) n) := by
  unfold nativeStagePR DescentReview.Raw.local01
  rw [composed,composed]
  have h : at1 (nativeSeedPR g) p = at1 DescentReview.Raw.run01 (at1 (Aperture.PRA.Finite.Checker.Adapter.entryAt (constant g)) p) := oneE ..
  rw [←h,fixedAt]

theorem nativeDigitAt (g : Nat) (p n : M) : at2 (nativeDigitPR g) p n =
    History.event reverseDigits (at1 (nativeSeedPR g) p) n := by
  unfold at2 nativeDigitPR History.event
  simp only [headE,twoE,incE,oneE,Equations.proj]
  rfl

theorem nativeWidthAt (g : Nat) (p n : M) : Rows.width (G (at2 (nativeStagePR g) n p)) = n := by
  rw [nativeStageAt,sndPair];exact History.wordWidth (privateTrace _) n

theorem nativePrefixAt (g : Nat) (p n i : M) (hi : i <ₚ n) :
    Rows.slot i (G (at2 (nativeStagePR g) n p)) = Rows.slot i (G (at2 (nativeStagePR g) (S n) p)) := by
  rw [nativeStageAt,nativeStageAt,sndPair,sndPair]
  exact (History.wordSlot (privateTrace _) hi).trans
    (History.wordSlot (privateTrace _) (leTrans hi (leStep n))).symm

theorem nativeLastAt (g : Nat) (p n : M) :
    Rows.drop n (G (at2 (nativeStagePR g) (S n) p)) =
    consN (at2 (nativeDigitPR g) p n) Z := by
  rw [nativeStageAt,sndPair,nativeDigitAt,History.dropWord (privateTrace _) (leStep n),
    History.suffStep (privateTrace _) (leR _),History.suffN]
end NativeModel

/-- Native fixed-grade extension with the original local word format.
The stage program uses (stage,proof), whereas the emitted digit program
uses (proof,stage). The legality test takes the successor of the packed
local word, exactly as in `Native.barePath`. -/
def nativeExtensionMatrix (g : Nat) : Fm :=
  let p := Tm.var 0
  let n := Tm.var 1
  let i := Tm.var 2
  let q := DescentReview.Q.accepts (constant g) Walk.arg falseSeq
  let f := nativeStagePR g
  let a := Tm.two f n p
  let b := Tm.two f n.succ p
  let x := Tm.one second a
  let y := Tm.one second b
  let slot (w : Tm) := Tm.one (hd (.proj 0)) (.two (iterate tails) i w)
  .imp (yes (.one q p)) <| .conj (yes (.one (Wide.legalCode g) a.succ)) <|
    .conj (yes (.one (Wide.legalCode g) b.succ)) <|
    .conj (.eq (.one Aperture.Code.first a) (.one Aperture.Code.first b)) <|
    .conj (.eq (.one Rows.widthCode x) n) <|
    .conj (.eq (.one Rows.widthCode y) n.succ) <|
    .conj (.eq (.two (iterate tails) n y) (.two (inc (pair (.proj 0) (.proj 1))) (.two (nativeDigitPR g) p n) .zero))
      (.imp (.eq (.two (Aperture.Code.sub (.proj 0) (.proj 1)) i.succ n) .zero) (.eq (slot x) (slot y)))

theorem nativeLiteralExtension (g : Nat) : Derives plain [] (nativeExtensionMatrix g) := by
  apply complete
  intro M o m a ν u
  have h := (atGrade01 g).valid
  have hp := sound h a ν u
  let ρ : Nat→M := Aperture.PRA.Object.extend (ν 0) (Aperture.PRA.Object.extend (S (ν 1)) (fun _=> Z))
  have hq := sound h a ρ (by intro f hf;cases hf)
  simp only [levelValid01,barePath,prefixMatrix,Fm.holds,Fm.holdsConj,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,Joint.readHd,Joint.readLt] at hp hq
  simp only [nativeExtensionMatrix,Fm.holds,Fm.holdsConj,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,Joint.readHd,Joint.readLt]
  intro ok
  have hpc := hp ok
  have hqc := hq (by exact ok)
  refine ⟨hpc.1,hqc.1,?_,?_,?_,?_,?_⟩
  · rw [fE,fE,nativeStageAt,nativeStageAt,fstPair,fstPair]
  · rw [gE];exact nativeWidthAt g _ _
  · rw [gE];exact nativeWidthAt g _ _
  · rw [gE]
    change Rows.drop _ _ = _
    rw [nativeLastAt]
    unfold at2 consN
    rw [incE,pairE,Equations.proj,Equations.proj]
    rfl
  · intro hi
    rw [gE,gE]
    exact nativePrefixAt g _ _ _ hi

#print axioms nativeLiteralExtension

#print axioms literalContradictionDescent
#print axioms literalMarkExact
#print axioms literalChainSeat
#print axioms literalLocation
#print axioms literalExtension
#print axioms nativeLiteralContradiction
end StockSponsor.PRA.Recode
