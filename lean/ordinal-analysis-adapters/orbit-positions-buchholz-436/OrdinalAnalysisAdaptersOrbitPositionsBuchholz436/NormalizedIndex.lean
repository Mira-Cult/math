import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.GeneralIndexPresentation
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code
open ClassicalBuchholz.GeneralNumeric
open scoped Classical
def swapCode : Nat→Nat := unary prependSwap

theorem swap_code_involutive : Function.Involutive swapCode := prependSwapInvolutive

def swapIndex (I : Index) : Index where
  valid n:=I.valid (swapCode n)
  before a b:=I.before (swapCode a) (swapCode b)
  bottom:=swapCode I.bottom
  top:=swapCode I.top

def swapEncoding {I : Index} (e : Encoding I) : Encoding (swapIndex I) where
  encode n:=e.encode (swapCode n)
  decode k:=(e.decode k).map swapCode
  exactInverse n hn:=by
    change I.valid (swapCode n)=true at hn
    rw [e.exactInverse _ hn,Option.map_some,swap_code_involutive]
  syntactic n hn:=e.syntactic _ hn
  exactOrder a b ha hb:=e.exactOrder _ _ ha hb

def swapCoherent {I : Index} (C : CoherentTags I) : CoherentTags (swapIndex I) where
  kind:=fun n=>shiftCase swapCode (C.kind (swapCode n))
  bottomValid:=by change I.valid (swapCode (swapCode I.bottom))=true; rw [swap_code_involutive]; exact C.bottomValid
  bottomZero:=by change shiftCase swapCode (C.kind (swapCode (swapCode I.bottom)))=.zero
                 rw [swap_code_involutive,C.bottomZero]; rfl
  zeroExact:=by
    intro n hn h
    change I.valid (swapCode n)=true at hn
    change shiftCase swapCode (C.kind (swapCode n))=.zero at h
    cases e : C.kind (swapCode n) with
    | zero =>
      have he := C.zeroExact _ hn e
      exact (swap_code_involutive n).symm.trans (congrArg swapCode he)
    | succ j=>simp [e,shiftCase] at h
    | limit f=>simp [e,shiftCase] at h
  min:=by
    intro n hn
    change I.valid (swapCode n)=true at hn
    rcases C.min _ hn with h|h
    · exact Or.inl ((swap_code_involutive n).symm.trans (congrArg swapCode h))
    · right;change I.before (swapCode (swapCode I.bottom)) (swapCode n)=true
      rwa [swap_code_involutive]
  succValid:=by
    intro n j hn h
    change I.valid (swapCode n)=true at hn
    change shiftCase swapCode (C.kind (swapCode n))=.succ j at h
    cases e : C.kind (swapCode n) with
    | zero=>simp [e,shiftCase] at h
    | limit f=>simp [e,shiftCase] at h
    | succ j' =>
      simp only [e,shiftCase] at h
      cases h
      have hx:=C.succValid _ _ hn e
      change I.valid (swapCode (swapCode j'))=true ∧
        I.before (swapCode (swapCode j')) (swapCode n)=true
      rwa [swap_code_involutive]
  limitValid:=by
    intro n f hn h k
    change I.valid (swapCode n)=true at hn
    change shiftCase swapCode (C.kind (swapCode n))=.limit f at h
    cases e : C.kind (swapCode n) with
    | zero=>simp [e,shiftCase] at h
    | succ j=>simp [e,shiftCase] at h
    | limit f' =>
      simp only [e,shiftCase] at h
      cases h
      have hx:=C.limitValid _ _ hn e k
      change I.valid (swapCode (swapCode (f' k)))=true ∧
        I.before (swapCode (swapCode (f' k))) (swapCode n)=true
      rwa [swap_code_involutive]
  limitCover:=by
    intro n f hn h j hj hlt
    change I.valid (swapCode n)=true at hn
    change I.valid (swapCode j)=true at hj
    change I.before (swapCode j) (swapCode n)=true at hlt
    change shiftCase swapCode (C.kind (swapCode n))=.limit f at h
    cases e : C.kind (swapCode n) with
    | zero=>simp [e,shiftCase] at h
    | succ j=>simp [e,shiftCase] at h
    | limit f' =>
      simp only [e,shiftCase] at h
      cases h
      obtain ⟨k,hk⟩ := C.limitCover _ _ hn e _ hj hlt
      exact ⟨k,by change I.before (swapCode j) (swapCode (swapCode (f' k)))=true; rwa [swap_code_involutive]⟩

theorem swapGreatest {I : Index} (G : GreatestTag I) : GreatestTag (swapIndex I) where
  valid:=by change I.valid (swapCode (swapCode I.top))=true; rw [swap_code_involutive]; exact G.valid
  max:=by
    intro n hn
    change I.valid (swapCode n)=true at hn
    rcases G.max _ hn with h|h
    · exact Or.inl ((swap_code_involutive n).symm.trans (congrArg swapCode h))
    · right;change I.before (swapCode n) (swapCode (swapCode I.top))=true
      rwa [swap_code_involutive]

theorem prependTopRawCmpEval (cmp : PR 2) (a b : Nat) :
    test (prependTopRawCmp cmp) a b=test (prependRawCmp cmp) (swapCode a) (swapCode b) := by
  unfold test prependTopRawCmp swapCode
  simp only [runTwo,runOne]
  rfl

def prependNormalizedPresentation {I : Index} (e : Encoding I) (P : PRIndexPresentation I) :
    PRIndexPresentation (swapIndex (prependIndex I)) :=
  paddedPresentation (swapEncoding (sumEncoding oneEncoding e)) (prependTopRawCmp P.cmp)
    (prependTopValid P.valid I.bottom)
    (fun n=>by
      rw [prependTopValidEval]
      exact (prependPresentation e P).validExact (swapCode n))
    (fun a b ha hb=>by
      rw [prependTopRawCmpEval]
      have he:= (prependPresentation e P).compareExact (swapCode a) (swapCode b) ha hb
      change test (prependCmp P.cmp P.valid I.bottom) (swapCode a) (swapCode b)=1 ↔ _
        at he
      have h1:= (prependPresentation e P).validExact (swapCode a)|>.mpr ha
      have h2:= (prependPresentation e P).validExact (swapCode b)|>.mpr hb
      change unary (prependValid P.valid I.bottom) (swapCode a)=1 at h1
      change unary (prependValid P.valid I.bottom) (swapCode b)=1 at h2
      unfold prependCmp at he
      rw [padEval,ite_eq_left h1,ite_eq_left h2] at he
      exact he)

#print axioms prependNormalizedPresentation
#print axioms swapCoherent
end NativeLongAsk.OrderSemantic.OrbitPosition
