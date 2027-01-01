import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaSource
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionCode
/-! Positive conjunction preserves the numeric Sigma witness interface
despite the original negative encoding. Apply the conjunction witness
to a canonical challenge carrying both component refuters; its reply
yields both numeric receipts. Conversely each pair of valid receipts
supplies constant raw component witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

abbrev andNeg (p q : Form) := Form.imp p (.neg q)
abbrev andResp (p q : Form) := (shape p).witness++(shape q).witness
abbrev andArg (p q : Form) := (shape (andNeg p q)).witness

def andSigmaArg {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) : Pack Γ (andArg p q) :=
  let W:=(shape p).witness
  let C:=(shape q).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let s : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let xs:=Pack.split W (Pack.args (W++C) Γ)
  -- p→¬q's output uses q's refuter; its counter uses p's refuter.
  (Pack.abstract W Γ (b.challenge.rename r)).append
    (Pack.abstract (W++C) Γ (Pack.call W (shape p).counter (a.challenge.rename s) xs.1))

def andTestCode : PR 2 := chooseZero (.proj 0) (.proj 1) (inc .zero)

def andSigmaTest {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) : Term Γ FTy :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let k : Term (.nat::Γ) .nat:=.var .here
  .lam (bin andTestCode (.app (a.test.rename r) (unary Aperture.Code.first k))
    (.app (b.test.rename r) (unary Aperture.Code.second k)))

def andSigmaExtract {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) :
    Term Γ (arrows (shape (Form.and p q)).witness .nat) :=
  let W:=(shape (Form.and p q)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let rs:=Pack.call (andArg p q) (andResp p q) (Pack.args W Γ) ((andSigmaArg a b).rename r)
  let xy:=Pack.split (shape p).witness rs
  Term.abstract W Γ (bin (pair (.proj 0) (.proj 1))
    (Pack.callOne (shape p).witness (a.extract.rename r) xy.1)
    (Pack.callOne (shape q).witness (b.extract.rename r) xy.2))

def andSigmaCounter {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) :
    Pack Γ ((shape (Form.and p q)).counter.map (arrows (shape (Form.and p q)).witness)) :=
  let W:=(shape (Form.and p q)).witness
  Pack.abstract W Γ ((andSigmaArg a b).rename (liftRen W Γ))

def andSigmaSynth {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) :
    Pack Γ ((shape (Form.and p q)).witness.map (arrows [.nat])) :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let k : Term (.nat::Γ) .nat:=.var .here
  let av:=Pack.call [.nat] (shape p).witness (a.synth.rename r) (Pack.one (unary Aperture.Code.first k))
  let bv:=Pack.call [.nat] (shape q).witness (b.synth.rename r) (Pack.one (unary Aperture.Code.second k))
  Pack.abstract [.nat] Γ (Pack.abstract (andArg p q) (.nat::Γ)
    ((av.append bv).rename (liftRen (andArg p q) (.nat::Γ))))

def SigmaBridge.and {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) : SigmaBridge Γ (Form.and p q) :=
  ⟨andSigmaTest a b,andSigmaExtract a b,andSigmaCounter a b,andSigmaSynth a b⟩

theorem andSigmaTestExact {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) (f : Nat→Nat) (ρ : DEnv Γ)
    (k : Nat) : (a.and b).test.den f ρ k=0 ↔
      a.test.den f ρ (decode k).1=0 ∧ b.test.den f ρ (decode k).2=0 := by
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let δ : DEnv (.nat::Γ):=extendD ρ k
  let kt : Term (.nat::Γ) .nat:=.var .here
  change (bin andTestCode (.app (a.test.rename r) (unary Aperture.Code.first kt))
    (.app (b.test.rename r) (unary Aperture.Code.second kt))).den f δ=0↔_
  rw [bin_den]
  change test andTestCode ((a.test.rename r).den f δ ((unary Aperture.Code.first kt).den f δ))
    ((b.test.rename r).den f δ ((unary Aperture.Code.second kt).den f δ))=0↔_
  rw [Term.rename_den r a.test f ρ δ (fun {_} _=>rfl),Term.rename_den r b.test f ρ δ (fun {_} _=>rfl),
    unary_den,unary_den,runFirst,runSecond]
  unfold andTestCode
  change (chooseZero (.proj 0) (.proj 1) (inc .zero) : PR 2).eval
    (cons (a.test.den f ρ (decode k).1) (cons (b.test.den f ρ (decode k).2) Fin.elim0))=0↔_
  rw [runChoose]
  change (if a.test.den f ρ (decode k).1=0 then b.test.den f ρ (decode k).2 else 1)=0↔_
  split <;> simp_all

#print axioms andSigmaTestExact
end Ground.Elementary.Functional
