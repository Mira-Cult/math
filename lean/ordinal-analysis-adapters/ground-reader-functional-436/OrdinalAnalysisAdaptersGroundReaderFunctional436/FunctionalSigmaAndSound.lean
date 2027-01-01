import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaAnd
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

theorem andSigmaArgExact {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q)
    (f : Nat→Nat) (ρ : DEnv Γ) (u : Values (shape p).witness) (v : Values (shape q).witness) :
    impOutV (p:=p) (q:=.neg q) ((andSigmaArg a b).den f ρ) u=b.challenge.den f ρ ∧
    impChallengeV (p:=p) (q:=.neg q) ((andSigmaArg a b).den f ρ) u v=a.counter f ρ u := by
  let W:=(shape p).witness
  let C:=(shape q).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let s : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let δ : DEnv (bindCtx (W++C) Γ):=bindEnv (W++C) ρ (u.append v)
  refine ⟨?_,?_⟩
  · unfold impOutV andSigmaArg
    erw [Pack.den_append,Values.split_append,Pack.abstract_den,Pack.rename_den r b.challenge f ρ
      (bindEnv W ρ u) (fun {_} i=>liftRen_den W Γ ρ u i)]
  · unfold impChallengeV andSigmaArg
    erw [Pack.den_append,Values.split_append,Pack.abstract_den,Pack.den_call]
    have h:=Pack.den_split W f δ (Pack.args (W++C) Γ)
    erw [Pack.args_den,Values.split_append] at h
    have hu : (Pack.split W (Pack.args (W++C) Γ)).1.den f δ=u:=congrArg Prod.fst h
    erw [Pack.rename_den s a.challenge f ρ δ (fun {_} i=>liftRen_den (W++C) Γ ρ (u.append v) i),hu]
    rfl

theorem andSigmaCounterExact {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (shape (Form.and p q)).witness) :
    (a.and b).counter f ρ w=(andSigmaArg a b).den f ρ := by
  let W:=(shape (Form.and p q)).witness
  change Values.call W (andArg p q) ((Pack.abstract W Γ
    ((andSigmaArg a b).rename (liftRen W Γ))).den f ρ) w=_
  rw [Pack.abstract_den,Pack.rename_den _ _ f ρ (bindEnv W ρ w) (fun {_} i=>liftRen_den W Γ ρ w i)]

theorem andSigmaExtractExact {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (shape (Form.and p q)).witness) :
    (a.and b).answer f ρ w=
      let z:=Values.call (andArg p q) (andResp p q) w ((andSigmaArg a b).den f ρ)
      let xy:=Values.split (shape p).witness z
      encode (a.answer f ρ xy.1) (b.answer f ρ xy.2) := by
  let W:=(shape (Form.and p q)).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ w
  let rs:=Pack.call (andArg p q) (andResp p q) (Pack.args W Γ) ((andSigmaArg a b).rename r)
  let xy:=Pack.split (shape p).witness rs
  change Values.callOne W ((andSigmaExtract a b).den f ρ) w=_
  unfold andSigmaExtract
  rw [Term.abstract_den,bin_den,Pack.den_callOne,Pack.den_callOne]
  have er : rs.den f δ=Values.call (andArg p q) (andResp p q) w ((andSigmaArg a b).den f ρ):=by
    unfold rs
    erw [Pack.den_call,Pack.args_den,Pack.rename_den r (andSigmaArg a b) f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i)]
  have sr:=Pack.den_split (shape p).witness f δ rs
  rw [er] at sr
  have xu : xy.1.den f δ=(Values.split (shape p).witness (Values.call (andArg p q) (andResp p q) w ((andSigmaArg a b).den f ρ))).1:=congrArg Prod.fst sr
  have xv : xy.2.den f δ=(Values.split (shape p).witness (Values.call (andArg p q) (andResp p q) w ((andSigmaArg a b).den f ρ))).2:=congrArg Prod.snd sr
  rw [Term.rename_den r a.extract f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i),
    Term.rename_den r b.extract f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i),xu,xv]
  change (pair (.proj 0) (.proj 1) : PR 2).eval (cons _ (cons _ Fin.elim0))=_
  rw [runPair]
  rfl

theorem andSigmaSynthExact {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q)
    (f : Nat→Nat) (ρ : DEnv Γ) (k : Nat) (c : Values (andArg p q)) :
    Values.call (andArg p q) (andResp p q) ((a.and b).synthValue f ρ k) c=
      (a.synthValue f ρ (decode k).1).append (b.synthValue f ρ (decode k).2) := by
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let kt : Term (.nat::Γ) .nat:=.var .here
  let δ : DEnv (.nat::Γ):=extendD ρ k
  let av:=Pack.call [.nat] (shape p).witness (a.synth.rename r) (Pack.one (unary Aperture.Code.first kt))
  let bv:=Pack.call [.nat] (shape q).witness (b.synth.rename r) (Pack.one (unary Aperture.Code.second kt))
  change Values.call (andArg p q) (andResp p q)
    (Values.call [.nat] (shape (Form.and p q)).witness
      ((Pack.abstract [.nat] Γ (Pack.abstract (andArg p q) (.nat::Γ)
       ((av.append bv).rename (liftRen (andArg p q) (.nat::Γ))))).den f ρ) (.cons k .nil)) c=_
  erw [Pack.abstract_den,Pack.abstract_den]
  erw [Pack.rename_den _ _ f δ (bindEnv (andArg p q) δ c) (fun {_} i=>liftRen_den (andArg p q) (.nat::Γ) δ c i)]
  unfold av bv SigmaBridge.synthValue
  rw [Pack.den_append,Pack.den_call,Pack.den_call,
    Pack.rename_den r a.synth f ρ δ (fun {_} _=>rfl),Pack.rename_den r b.synth f ρ δ (fun {_} _=>rfl)]
  change (Values.call [.nat] (shape p).witness (a.synth.den f ρ)
    (.cons (A:=.nat) ((unary Aperture.Code.first kt).den f δ) .nil)).append
    (Values.call [.nat] (shape q).witness (b.synth.den f ρ)
      (.cons (A:=.nat) ((unary Aperture.Code.second kt).den f δ) .nil))=_
  rw [unary_den,unary_den,runFirst,runSecond]
  rfl

theorem SigmaBridge.and_valid {Γ p q} (a : SigmaBridge Γ p) (b : SigmaBridge Γ q) (e : Env Γ)
    (ha : a.Valid e) (hb : b.Valid e) : (a.and b).Valid e := by
  constructor
  · intro f ρ
    change (∃ k,(a.and b).test.den f ρ k=0)↔¬(truth (e.den f ρ) p→¬truth (e.den f ρ) q)
    constructor
    · rintro ⟨k,hk⟩ bad
      have h:=(andSigmaTestExact a b f ρ k).mp hk
      exact bad ((ha.truthExact f ρ).mp ⟨_,h.1⟩) ((hb.truthExact f ρ).mp ⟨_,h.2⟩)
    · intro h
      have hp : truth (e.den f ρ) p:=Classical.byContradiction (fun n=>h (fun p=>False.elim (n p)))
      have hq : truth (e.den f ρ) q:=Classical.byContradiction (fun n=>h (fun _=>n))
      obtain ⟨m,hm⟩:=(ha.truthExact f ρ).mpr hp
      obtain ⟨n,hn⟩:=(hb.truthExact f ρ).mpr hq
      exact ⟨encode m n,(andSigmaTestExact a b f ρ _).mpr (by rw [decoded]; exact ⟨hm,hn⟩)⟩
  · intro f ρ w hw
    rw [andSigmaCounterExact] at hw
    let c:=(andSigmaArg a b).den f ρ
    let y:=Values.call (andArg p q) (andResp p q) w c
    let xy:=Values.split (shape p).witness y
    have sy : y=xy.1.append xy.2:=(Values.append_split (shape p).witness y).symm
    have bad : ¬holds (e.den f ρ) (andNeg p q) c (xy.1.append xy.2):=by
      erw [←sy]
      exact hw
    have imp:=(stepImpMatrix (holds (e.den f ρ) p) (holds (e.den f ρ) (.neg q)) c xy.1 xy.2)
    have ar:=andSigmaArgExact a b f ρ xy.1 xy.2
    have bad' : ¬(holds (e.den f ρ) p xy.1 (a.counter f ρ xy.1)→
      ¬holds (e.den f ρ) q xy.2 (b.counter f ρ xy.2)) := by
      have h:=not_congr imp |>.mp bad
      change ¬(holds (e.den f ρ) p xy.1 (impChallengeV c xy.1 xy.2)→
        ¬holds (e.den f ρ) q xy.2 (Values.call (shape q).witness (shape q).counter (impOutV c xy.1) xy.2)) at h
      unfold c at h
      rw [ar.1,ar.2] at h
      exact h
    have hp:holds (e.den f ρ) p xy.1 (a.counter f ρ xy.1):=Classical.byContradiction (fun n=>bad' (fun h=>False.elim (n h)))
    have hq:holds (e.den f ρ) q xy.2 (b.counter f ρ xy.2):=Classical.byContradiction (fun n=>bad' (fun _=>n))
    apply (andSigmaTestExact a b f ρ _).mpr
    rw [andSigmaExtractExact]
    change a.test.den f ρ (decode (encode (a.answer f ρ xy.1) (b.answer f ρ xy.2))).1=0 ∧
      b.test.den f ρ (decode (encode (a.answer f ρ xy.1) (b.answer f ρ xy.2))).2=0
    rw [decoded]
    exact ⟨ha.extractCorrect f ρ _ hp,hb.extractCorrect f ρ _ hq⟩
  · intro f ρ k c hk
    have h:=(andSigmaTestExact a b f ρ k).mp hk
    change ¬holds (e.den f ρ) (andNeg p q) c
      (Values.call (andArg p q) (andResp p q) ((a.and b).synthValue f ρ k) c)
    erw [andSigmaSynthExact]
    let u:=a.synthValue f ρ (decode k).1
    let v:=b.synthValue f ρ (decode k).2
    intro hbad
    have h':=(stepImpMatrix (holds (e.den f ρ) p) (holds (e.den f ρ) (.neg q)) c u v).mp hbad
    have hp:=ha.synthCorrect f ρ _ (impChallengeV c u v) h.1
    have hq:=hb.synthCorrect f ρ _ (Values.call (shape q).witness (shape q).counter (impOutV c u) v) h.2
    exact (h' hp) hq

#print axioms SigmaBridge.and_valid
end Ground.Elementary.Functional
