import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionCore
/-! Literal scalar recursion for the normalized Sigma1 witness course.
The step's arbitrary higher-type witness function is applied, but the
only recursive accumulator is the Cantor-coded natural witness. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def rowAt {Γ p} (d : SigmaBridge (.nat::Γ) p) (i : Term Γ .nat) : SigmaBridge Γ p :=
  d.subst (Sub.single i)

theorem rowAtExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (i : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    ((rowAt d i).test.den f ρ=d.test.den f (extendD ρ (i.den f ρ))) ∧
    ((rowAt d i).extract.den f ρ=d.extract.den f (extendD ρ (i.den f ρ))) ∧
    ((rowAt d i).challenge.den f ρ=d.challenge.den f (extendD ρ (i.den f ρ))) ∧
    ((rowAt d i).synth.den f ρ=d.synth.den f (extendD ρ (i.den f ρ))) :=
  d.subst_exact _ _ _ _ (fun {_} j=>Sub.single_den i f ρ j)

def synthAt {Γ p} (d : SigmaBridge (.nat::Γ) p) (i z : Term Γ .nat) : Pack Γ (shape p).witness :=
  Pack.call [.nat] (shape p).witness (rowAt d i).synth (Pack.one z)
def extractAt {Γ p} (d : SigmaBridge (.nat::Γ) p) (i : Term Γ .nat) (w : Pack Γ (shape p).witness) :
    Term Γ .nat :=
  Pack.callOne (shape p).witness (rowAt d i).extract w
def challengeAt {Γ p} (d : SigmaBridge (.nat::Γ) p) (i : Term Γ .nat) (w : Pack Γ (shape p).witness) :
    Pack Γ (shape p).counter :=
  Pack.call (shape p).witness (shape p).counter (rowAt d i).challenge w
def stepAt {Γ p} (s : Pack Γ (indStepShape p).witness) (i : Term Γ .nat) :
    Pack Γ (shape (.imp p p)).witness :=
  Pack.call [.nat] (implShape (shape p) (shape p)).witness s (Pack.one i)

theorem synthAtExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (i z : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (synthAt d i z).den f ρ=d.synthValue f (extendD ρ (i.den f ρ)) (z.den f ρ) := by
  unfold synthAt SigmaBridge.synthValue
  rw [Pack.den_call,(rowAtExact d i f ρ).2.2.2]
  rfl

theorem extractAtExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (i : Term Γ .nat)
    (w : Pack Γ (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (extractAt d i w).den f ρ=d.answer f (extendD ρ (i.den f ρ)) (w.den f ρ) := by
  unfold extractAt SigmaBridge.answer
  rw [Pack.den_callOne,(rowAtExact d i f ρ).2.1]

theorem challengeAtExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (i : Term Γ .nat)
    (w : Pack Γ (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (challengeAt d i w).den f ρ=d.counter f (extendD ρ (i.den f ρ)) (w.den f ρ) := by
  unfold challengeAt SigmaBridge.counter
  rw [Pack.den_call,(rowAtExact d i f ρ).2.2.1]

theorem stepAtExact {Γ p} (s : Pack Γ (indStepShape p).witness) (i : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (stepAt s i).den f ρ=stepAtV (s.den f ρ) (i.den f ρ) := by
  exact Pack.den_call [.nat] (implShape (shape p) (shape p)).witness f ρ s (Pack.one i)

def codeStep {Γ p} (d : SigmaBridge (.nat::Γ) p) (s : Pack Γ (indStepShape p).witness) :
    Term Γ (.arr .nat (.arr .nat .nat)) :=
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} i=>.there (.there i)
  let i : Term (.nat::.nat::Γ) .nat:=.var .here
  let z : Term (.nat::.nat::Γ) .nat:=.var (.there .here)
  let row:=d.rename r.under
  let sw:=s.rename r
  .lam (.lam (extractAt row (.app .succ i)
    (impOut (stepAt sw i) (synthAt row i z))))

def courseCode {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) (n : Term Γ .nat) : Term Γ .nat :=
  .recN n (extractAt d .zero b) (codeStep d s)

theorem codeStepExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (s : Pack Γ (indStepShape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (i z : Nat) :
    (codeStep d s).den f ρ z i=courseStep d (s.den f ρ) f ρ i z := by
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} j=>.there (.there j)
  let δ : DEnv (.nat::.nat::Γ):=extendD (extendD ρ z) i
  let it : Term (.nat::.nat::Γ) .nat:=.var .here
  let zt : Term (.nat::.nat::Γ) .nat:=.var (.there .here)
  let row:=d.rename r.under
  let sw:=s.rename r
  change (extractAt row (.app .succ it) (impOut (stepAt sw it) (synthAt row it zt))).den f δ=_
  rw [extractAtExact,impOutExact,stepAtExact,synthAtExact]
  have eqs : sw.den f δ=s.den f ρ:=Pack.rename_den r s f ρ δ (fun {_} _=>rfl)
  have eq1:=d.rename_exact r.under f (extendD ρ i) (extendD δ i) (by intro A j; cases j <;> rfl)
  have eq2:=d.rename_exact r.under f (extendD ρ (i+1)) (extendD δ (i+1)) (by intro A j; cases j <;> rfl)
  change row.answer f (extendD δ (i+1))
    (impOutV (stepAtV (sw.den f δ) i) (row.synthValue f (extendD δ i) z))=_
  unfold SigmaBridge.answer SigmaBridge.synthValue row
  rw [eqs,eq1.2.2.2,eq2.2.1]
  rfl

theorem courseCodeExact {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness)
    (n : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (courseCode d s b n).den f ρ=course d (s.den f ρ) (b.den f ρ) f ρ (n.den f ρ) := by
  unfold courseCode course
  change Nat.rec (motive:=fun _=>Nat) ((extractAt d .zero b).den f ρ) (fun i z=>(codeStep d s).den f ρ z i) (n.den f ρ)=_
  rw [extractAtExact]
  have eq : (fun i z=>(codeStep d s).den f ρ z i)=courseStep d (s.den f ρ) f ρ := by
    funext i z
    exact codeStepExact d s f ρ i z
  rw [eq]
  rfl

def checkCode {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) : Term Γ FTy :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let d':=d.rename r.under
  let i : Term (.nat::Γ) .nat:=.var .here
  .lam (.app (rowAt d' i).test (courseCode d' (s.rename r) (b.rename r) i))

theorem checkCodeExact {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (i : Nat) :
    (checkCode d s b).den f ρ i=courseCheck d (s.den f ρ) (b.den f ρ) f ρ i := by
  let r : Ren Γ (.nat::Γ):=fun {_} j=>.there j
  let δ : DEnv (.nat::Γ):=extendD ρ i
  let it : Term (.nat::Γ) .nat:=.var .here
  change (rowAt (d.rename r.under) it).test.den f δ
    ((courseCode (d.rename r.under) (s.rename r) (b.rename r) it).den f δ)=_
  rw [courseCodeExact,(rowAtExact _ _ _ _).1,Pack.rename_den r s f ρ δ (fun {_} _=>rfl),
    Pack.rename_den r b f ρ δ (fun {_} _=>rfl)]
  have eq:=d.rename_exact r.under f (extendD ρ i) (extendD δ i) (by intro A j; cases j <;> rfl)
  change (d.rename r.under).test.den f (extendD δ i)
    (course (d.rename r.under) (s.den f ρ) (b.den f ρ) f δ i)=_
  rw [eq.1]
  have courseEq : ∀ n,course (d.rename r.under) (s.den f ρ) (b.den f ρ) f δ n =
      course d (s.den f ρ) (b.den f ρ) f ρ n := by
    intro n
    induction n with
    | zero=>
      simp only [course,SigmaBridge.answer]
      have z:=d.rename_exact r.under f (extendD ρ (0:Nat)) (extendD δ (0:Nat)) (by intro A j; cases j <;> rfl)
      rw [z.2.1]
      rfl
    | succ n ih=>
      change courseStep (d.rename r.under) (s.den f ρ) f δ n
        (course (d.rename r.under) (s.den f ρ) (b.den f ρ) f δ n) =
          courseStep d (s.den f ρ) f ρ n (course d (s.den f ρ) (b.den f ρ) f ρ n)
      rw [ih]
      unfold courseStep SigmaBridge.answer SigmaBridge.synthValue
      have a:=d.rename_exact r.under f (extendD ρ n) (extendD δ n) (by intro A j; cases j <;> rfl)
      have b:=d.rename_exact r.under f (extendD ρ (n+1)) (extendD δ (n+1)) (by intro A j; cases j <;> rfl)
      rw [a.2.2.2,b.2.1]
  rw [courseEq]
  rfl

#print axioms courseCode
#print axioms courseCodeExact
#print axioms checkCodeExact
end Ground.Elementary.Functional
