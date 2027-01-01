import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaBridge
/-! Negative existential normalization. The raw continuation witness
is applied to a canonical challenge: at each proposed number, use
the already compiled counterfunctional for the child. A surviving
answer therefore yields an actual numeric witness. Conversely a
valid numeric witness is installed as a constant response. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

@[reducible] def exResponse (p : Form) : List Ty := .nat::(shape p).witness
@[reducible] def exChallenge (p : Form) : List Ty :=
  ((shape p).counter.map (arrows (shape p).witness)).map (arrows [.nat])
@[reducible] def exWitness (p : Form) : List Ty := (exResponse p).map (arrows (exChallenge p))

def exF {Γ p} (d : SigmaBridge (.nat::Γ) p) : Pack Γ (exChallenge p) :=
  Pack.abstract [.nat] Γ d.challenge

def exTest {Γ p} (d : SigmaBridge (.nat::Γ) p) : Term Γ FTy :=
  .lam (
    let n:=unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)
    let m:=unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)
    let r : Ren (.nat::Γ) (.nat::.nat::Γ):=Ren.under (fun {_} i=>.there i)
    let row:=(d.rename r).subst (Sub.single n)
    .app row.test m)

def exExtract {Γ p} (d : SigmaBridge (.nat::Γ) p) : Term Γ (arrows (exWitness p) .nat) :=
  let W:=exWitness p
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let res:=Pack.call (exChallenge p) (exResponse p) (Pack.args W Γ) ((exF d).rename r)
  let n:=headPack res
  let w:=tailPack res
  let row:=(d.rename r.under).subst (Sub.single n)
  Term.abstract W Γ (bin (pair (.proj 0) (.proj 1)) n (Pack.callOne (shape p).witness row.extract w))

def exCounter {Γ p} (d : SigmaBridge (.nat::Γ) p) :
    Pack Γ ((exChallenge p).map (arrows (exWitness p))) :=
  Pack.abstract (exWitness p) Γ ((exF d).rename (liftRen (exWitness p) Γ))

def exSynth {Γ p} (d : SigmaBridge (.nat::Γ) p) : Pack Γ ((exWitness p).map (arrows [.nat])) :=
  let n:=unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)
  let m:=unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)
  let r : Ren (.nat::Γ) (.nat::.nat::Γ):=Ren.under (fun {_} i=>.there i)
  let row:=(d.rename r).subst (Sub.single n)
  let wit:=Pack.call [.nat] (shape p).witness row.synth (Pack.one m)
  let res : Pack (.nat::Γ) (exResponse p):=.cons n wit
  Pack.abstract [.nat] Γ (Pack.abstract (exChallenge p) (.nat::Γ)
    (res.rename (liftRen (exChallenge p) (.nat::Γ))))

def SigmaBridge.ex {Γ p} (x : Nat) (d : SigmaBridge (.nat::Γ) p) : SigmaBridge Γ (Form.ex0 x p) :=
  ⟨exTest d,exExtract d,exCounter d,exSynth d⟩

/-- The source's negative encoding of existence does not initially
have a numerical witness. This equation retains its actual continuation
shape, and exposes the child witness only after applying the supplied
counterfunctional. -/
theorem exMatrix {p : Form} (e : DEnvS) (x : Nat)
    (w : Values (exWitness p)) (c : Values (exChallenge p)) :
    holds e (Form.ex0 x p) w c ↔
      let res:=Values.call (exChallenge p) (exResponse p) w c
      let n:=headVal res
      let v:=tailVal res
      ¬¬holds (e.withNum x n) p v
        (Values.call (shape p).witness (shape p).counter
          (Values.call [.nat] (negShape (shape p)).witness c (.cons n .nil)) v) := by
  change (¬holds e (.all0 x (.neg p)) c (Values.call (exChallenge p) (exResponse p) w c))↔_
  -- The existential's raw counter is the type-one family of child tests.
  generalize eq : Values.call (exChallenge p) (exResponse p) w c=res
  cases res
  rfl

theorem exFExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) :
    Values.call [.nat] ((shape p).counter.map (arrows (shape p).witness)) ((exF d).den f ρ) (.cons n .nil)=
      d.challenge.den f (extendD ρ n) :=
  Pack.abstract_den [.nat] Γ d.challenge f ρ (.cons n .nil)

theorem exCounterExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (x : Nat) (f : Nat→Nat) (ρ : DEnv Γ)
    (w : Values (exWitness p)) :
    (d.ex x).counter f ρ w=(exF d).den f ρ := by
  change Values.call (exWitness p) (exChallenge p)
    ((Pack.abstract (exWitness p) Γ ((exF d).rename (liftRen (exWitness p) Γ))).den f ρ) w=_
  rw [Pack.abstract_den,Pack.rename_den _ _ f ρ (bindEnv (exWitness p) ρ w)
    (fun {_} i=>liftRen_den (exWitness p) Γ ρ w i)]

theorem exTestExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (f : Nat→Nat) (ρ : DEnv Γ) (z : Nat) :
    (exTest d).den f ρ z=d.test.den f (extendD ρ (decode z).1) (decode z).2 := by
  let n:=unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)
  let m:=unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)
  let r : Ren (.nat::Γ) (.nat::.nat::Γ):=Ren.under (fun {_} i=>.there i)
  let row:=(d.rename r).subst (Sub.single n)
  let δ : DEnv (.nat::Γ):=extendD ρ z
  have ne : n.den f δ=(decode z).1:=by
    unfold n
    rw [unary_den,runFirst]
    rfl
  have me : m.den f δ=(decode z).2:=by
    unfold m
    rw [unary_den,runSecond]
    rfl
  have a:=(d.rename r).subst_exact (Sub.single n) f (extendD δ (n.den f δ)) δ (fun {_} i=>Sub.single_den n f δ i)
  have b:=d.rename_exact r f (extendD ρ (n.den f δ)) (extendD δ (n.den f δ))
    (by intro A i; cases i <;> rfl)
  change row.test.den f δ (m.den f δ)=_
  change ((d.rename r).subst (Sub.single n)).test.den f δ (m.den f δ)=_
  rw [a.1,b.1,ne,me]

theorem exExtractExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (x : Nat)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (exWitness p)) :
    (d.ex x).answer f ρ w =
      let res:=Values.call (exChallenge p) (exResponse p) w ((exF d).den f ρ)
      let n:=headVal res
      encode n (d.answer f (extendD ρ n) (tailVal res)) := by
  let W:=exWitness p
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ w
  let res:=Pack.call (exChallenge p) (exResponse p) (Pack.args W Γ) ((exF d).rename r)
  let n:=headPack res
  let v:=tailPack res
  let row:=(d.rename r.under).subst (Sub.single n)
  change Values.callOne W ((Term.abstract W Γ
    (bin (pair (.proj 0) (.proj 1)) n (Pack.callOne (shape p).witness row.extract v))).den f ρ) w=_
  rw [Term.abstract_den,bin_den]
  change test (pair (.proj 0) (.proj 1)) (n.den f δ) ((Pack.callOne (shape p).witness row.extract v).den f δ)=_
  have re : res.den f δ=Values.call (exChallenge p) (exResponse p) w ((exF d).den f ρ):=by
    unfold res
    rw [Pack.den_call,Pack.args_den,Pack.rename_den r (exF d) f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i)]
  have ne:=(headPackExact res f δ).trans (congrArg headVal re)
  have ve:=(tailPackExact res f δ).trans (congrArg tailVal re)
  have a:=(d.rename r.under).subst_exact (Sub.single n) f (extendD δ (n.den f δ)) δ (fun {_} i=>Sub.single_den n f δ i)
  have b:=d.rename_exact r.under f (extendD ρ (n.den f δ)) (extendD δ (n.den f δ))
    (by intro A i; cases i with | here=>rfl | there j=>exact liftRen_den W Γ ρ w j)
  rw [Pack.den_callOne]
  change test (pair (.proj 0) (.proj 1)) (n.den f δ)
    (Values.callOne (shape p).witness (((d.rename r.under).subst (Sub.single n)).extract.den f δ) (v.den f δ))=_
  rw [a.2.1,b.2.1,ne,ve]
  change (pair (.proj 0) (.proj 1) : PR 2).eval (cons _ (cons _ Fin.elim0))=_
  rw [runPair]
  rfl

#print axioms SigmaBridge.ex
#print axioms exMatrix
#print axioms exExtractExact
end Ground.Elementary.Functional
