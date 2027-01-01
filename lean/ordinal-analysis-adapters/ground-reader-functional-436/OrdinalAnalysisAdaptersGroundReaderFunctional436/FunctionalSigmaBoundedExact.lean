import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaBoundedAll
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.KB

theorem bAllTestExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm)
    (f : Nat→Nat) (ρ : DEnv Γ) (k : Nat) :
    (d.bAll N x t).test.den f ρ k=0↔
      ∀ i<N.den f ρ,d.test.den f (extendD ρ i) (tableLookup k (N.den f ρ) i)=0 := by
  let r : Ren Γ (.nat::Γ):=fun {_} j=>.there j
  let δ : DEnv (.nat::Γ):=extendD ρ k
  let n:=N.rename r
  let dr:=d.rename r.under
  let g:=bAllCheck dr n (.var .here)
  change (scan n g).den f δ=0↔_
  rw [scanExact,scanZero]
  have en:=Term.rename_den r N f ρ δ (fun {_} _=>rfl)
  have eg : ∀ i, g.den f δ i=d.test.den f (extendD ρ i) (tableLookup k (N.den f ρ) i) := by
    intro i
    unfold g dr
    rw [bAllCheckExact]
    change (d.rename r.under).test.den f (extendD δ i) (tableLookup k (n.den f δ) i)=_
    rw [en,(d.rename_exact r.under f (extendD ρ i) (extendD δ i) (by intro A j; cases j <;> rfl)).1]
  rw [en]
  constructor <;> intro h i hi
  · rw [←eg]; exact h i hi
  · rw [eg]; exact h i hi

theorem bAllExtractExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (shape (bAllForm x t p)).witness) :
    (d.bAll N x t).answer f ρ w=pack (revTable (fun i=>d.answer f (extendD ρ i) (bAllRowV x t w i)) (N.den f ρ)) := by
  let W:=(shape (bAllForm x t p)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ w
  change Values.callOne W ((Term.abstract W Γ (tableCode (N.rename r) (bAllAnswers (d.rename r.under) x t (Pack.args W Γ)))).den f ρ) w=_
  rw [Term.abstract_den,tableCodeExact,Term.rename_den r N f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i)]
  have eq : (bAllAnswers (d.rename r.under) x t (Pack.args W Γ)).den f δ=
     fun i=>d.answer f (extendD ρ i) (bAllRowV x t w i) := by
    funext i
    rw [bAllAnswersExact,Pack.args_den]
    unfold SigmaBridge.answer
    rw [(d.rename_exact r.under f (extendD ρ i) (extendD δ i)
      (by intro A j; cases j with | here=>rfl | there j=>exact liftRen_den W Γ ρ w j)).2.1]
  rw [eq]

theorem bAllCounterExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (shape (bAllForm x t p)).witness) :
    let g:=fun i=>d.answer f (extendD ρ i) (bAllRowV x t w i)
    let k:=pack (revTable g (N.den f ρ))
    let i:=scanVal (fun i=>d.test.den f (extendD ρ i) (tableLookup k (N.den f ρ) i)) (N.den f ρ)-1
    (d.bAll N x t).counter f ρ w=.cons (A:=.nat) i (d.counter f (extendD ρ i) (bAllRowV x t w i)) := by
  let W:=(shape (bAllForm x t p)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ w
  let dr:=d.rename r.under
  let n:=N.rename r
  let s:=Pack.args W Γ
  let k:=tableCode n (bAllAnswers dr x t s)
  let i:=failedIndex n (bAllCheck dr n k)
  change Values.call W (shape (bAllForm x t p)).counter ((Pack.abstract W Γ (bAllRejectAt dr n x t s)).den f ρ) w=_
  rw [Pack.abstract_den]
  change Values.cons (A:=.nat) (i.den f δ) ((challengeAt dr i (bAllRow x t s i)).den f δ)=_
  have en:n.den f δ=N.den f ρ:=Term.rename_den r N f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i)
  have eg : (bAllAnswers dr x t s).den f δ=fun i=>d.answer f (extendD ρ i) (bAllRowV x t w i) := by
    funext i
    unfold dr s
    rw [bAllAnswersExact,Pack.args_den]
    unfold SigmaBridge.answer
    rw [(d.rename_exact r.under f (extendD ρ i) (extendD δ i)
      (by intro A j; cases j with | here=>rfl | there j=>exact liftRen_den W Γ ρ w j)).2.1]
  have ek : k.den f δ=pack (revTable (fun i=>d.answer f (extendD ρ i) (bAllRowV x t w i)) (N.den f ρ)):=by
    unfold k; rw [tableCodeExact,en,eg]
  have ec : (bAllCheck dr n k).den f δ=
      fun i=>d.test.den f (extendD ρ i) (tableLookup (k.den f δ) (N.den f ρ) i) := by
    funext i
    unfold dr
    rw [bAllCheckExact,en,(d.rename_exact r.under f (extendD ρ i) (extendD δ i)
      (by intro A j; cases j with | here=>rfl | there j=>exact liftRen_den W Γ ρ w j)).1]
  have ei : i.den f δ=scanVal (fun j=>d.test.den f (extendD ρ j)
      (tableLookup (k.den f δ) (N.den f ρ) j)) (N.den f ρ)-1 := by
    unfold i failedIndex
    rw [unary_den,Aperture.Code.runPred,scanExact,en,ec]
  rw [challengeAtExact,bAllRowExact,Pack.args_den]
  unfold dr SigmaBridge.counter
  rw [(d.rename_exact r.under f (extendD ρ (i.den f δ)) (extendD δ (i.den f δ))
    (by intro A j; cases j with | here=>rfl | there j=>exact liftRen_den W Γ ρ w j)).2.2.1,ei,ek]
  rfl

theorem bAllSynthExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (N : Term Γ .nat) (x : Nat) (t : NumTerm)
    (f : Nat→Nat) (ρ : DEnv Γ) (k i : Nat) :
    bAllRowV x t ((d.bAll N x t).synthValue f ρ k) i=
      d.synthValue f (extendD ρ i) (tableLookup k (N.den f ρ) i) := by
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} j=>.there (.there j)
  let δ : DEnv (.nat::.nat::Γ):=extendD (extendD ρ k) i
  let it : Term (.nat::.nat::Γ) .nat:=.var .here
  let kt : Term (.nat::.nat::Γ) .nat:=.var (.there .here)
  let w:=synthAt (d.rename r.under) it (lookupCode kt (N.rename r) it)
  unfold bAllRowV SigmaBridge.synthValue SigmaBridge.bAll bAllSynth
  erw [Pack.abstract_den,Pack.abstract_den]
  unfold impOutV
  erw [Pack.den_append,Values.split_append,Pack.abstract_den]
  change w.den f δ=_
  unfold w
  rw [synthAtExact,lookupCodeExact,Term.rename_den r N f ρ δ (fun {_} _=>rfl)]
  change (d.rename r.under).synthValue f (extendD δ i) (tableLookup k (N.den f ρ) i)=_
  unfold SigmaBridge.synthValue
  rw [(d.rename_exact r.under f (extendD ρ i) (extendD δ i) (by intro A j; cases j <;> rfl)).2.2.2]

#print axioms bAllCounterExact
#print axioms bAllSynthExact
end Ground.Elementary.Functional
