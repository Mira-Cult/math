import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionCode
/-! The induction witness and step-challenge terms corresponding
exactly to the numerical course theorem. The challenge searches only
the first n+1 course positions and chooses the predecessor of the
first failed one. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Code

theorem courseRename {Γ Δ p} (d : SigmaBridge (.nat::Γ) p) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i)
    (s : Values (indStepShape p).witness) (b : Values (shape p).witness) (n : Nat) :
    course (d.rename r.under) s b f δ n=course d s b f ρ n := by
  have par : ∀ i : Nat, ∀ {T} (j : Var (.nat::Γ) T),
      (extendD (A:=.nat) δ i) (r.under j)=(extendD (A:=.nat) ρ i) j := by
    intro i T j
    cases j with
    | here=>rfl
    | there j=>exact eq j
  induction n with
  | zero=>
    change (d.rename r.under).answer f (extendD δ 0) b=d.answer f (extendD ρ 0) b
    unfold SigmaBridge.answer
    rw [(d.rename_exact r.under f (extendD ρ 0) (extendD δ 0) (par 0)).2.1]
  | succ n ih=>
    change courseStep (d.rename r.under) s f δ n (course (d.rename r.under) s b f δ n)=
      courseStep d s f ρ n (course d s b f ρ n)
    rw [ih]
    unfold courseStep SigmaBridge.answer SigmaBridge.synthValue
    rw [(d.rename_exact r.under f (extendD ρ n) (extendD δ n) (par n)).2.2.2,
      (d.rename_exact r.under f (extendD ρ (n+1)) (extendD δ (n+1)) (par (n+1))).2.1]

def goalOut {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) :
    Pack Γ (indGoalShape p).witness :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let i : Term (.nat::Γ) .nat:=.var .here
  let d':=d.rename r.under
  Pack.abstract [.nat] Γ (synthAt d' i (courseCode d' (s.rename r) (b.rename r) i))

theorem goalOutExact {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) :
    Values.call [.nat] (shape p).witness ((goalOut d s b).den f ρ) (.cons n .nil)=
      d.synthValue f (extendD ρ n) (course d (s.den f ρ) (b.den f ρ) f ρ n) := by
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let it : Term (.nat::Γ) .nat:=.var .here
  let d':=d.rename r.under
  let δ : DEnv (.nat::Γ):=extendD ρ n
  change Values.call [.nat] (shape p).witness
    ((Pack.abstract [.nat] Γ (synthAt d' it (courseCode d' (s.rename r) (b.rename r) it))).den f ρ) (.cons n .nil)=_
  have h:=Pack.abstract_den [.nat] Γ (synthAt d' it (courseCode d' (s.rename r) (b.rename r) it)) f ρ (.cons n .nil)
  rw [h]
  change (synthAt d' it (courseCode d' (s.rename r) (b.rename r) it)).den f δ=_
  rw [synthAtExact,courseCodeExact,Pack.rename_den r s f ρ δ (fun {_} _=>rfl),
    Pack.rename_den r b f ρ δ (fun {_} _=>rfl)]
  change d'.synthValue f (extendD δ n) (course d' (s.den f ρ) (b.den f ρ) f δ n)=_
  unfold SigmaBridge.synthValue d'
  rw [courseRename d r f ρ δ (fun {_} _=>rfl)]
  have e:=d.rename_exact r.under f (extendD ρ n) (extendD δ n) (by intro A i; cases i <;> rfl)
  rw [e.2.2.2]

def previousCode {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) (n : Term Γ .nat) : Term Γ .nat :=
  unary Aperture.Code.pred (failedIndex (.app .succ n) (checkCode d s b))

theorem previousCodeExact {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) (n : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (previousCode d s b n).den f ρ=previousIndex (courseCheck d (s.den f ρ) (b.den f ρ) f ρ) (n.den f ρ) := by
  unfold previousCode failedIndex previousIndex
  rw [unary_den,runPred,unary_den,runPred,scanExact]
  have eq : (checkCode d s b).den f ρ=courseCheck d (s.den f ρ) (b.den f ρ) f ρ :=
    funext (checkCodeExact d s b f ρ)
  rw [eq]
  rfl

def stepRequest {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) (n : Term Γ .nat) :
    Pack Γ (indStepShape p).counter :=
  let i:=previousCode d s b n
  let w:=synthAt d i (courseCode d s b i)
  let v:=impOut (stepAt s i) w
  .cons i (w.append (challengeAt d (.app .succ i) v))

theorem stepRequestExact {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (s : Pack Γ (indStepShape p).witness) (b : Pack Γ (shape p).witness) (n : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (stepRequest d s b n).den f ρ=stepRequestValue d (s.den f ρ) (b.den f ρ) f ρ (n.den f ρ) := by
  let i:=previousCode d s b n
  let w:=synthAt d i (courseCode d s b i)
  let v:=impOut (stepAt s i) w
  let y:=challengeAt d (.app .succ i) v
  change Values.cons (i.den f ρ) ((w.append y).den f ρ)=_
  have ea:=Pack.den_append f ρ w y
  apply Eq.trans (congrArg (Values.cons (i.den f ρ)) ea)
  unfold y v w i
  unfold stepRequestValue
  rw [challengeAtExact,impOutExact,stepAtExact,synthAtExact,courseCodeExact,previousCodeExact]
  simp only [Term.den,previousCodeExact]
  rfl

#print axioms goalOutExact
#print axioms stepRequestExact
end Ground.Elementary.Functional
