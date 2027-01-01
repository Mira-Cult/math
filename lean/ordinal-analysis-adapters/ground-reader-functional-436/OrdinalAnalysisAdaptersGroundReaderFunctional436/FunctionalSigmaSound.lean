import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaExists
/-! Exact equivalence between a prenex existential's raw functional
matrix and its ordinary coded numerical witness. Both directions
produce elementary term data from the literal source syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Code Aperture.Batch

theorem exSynthExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (x : Nat)
    (f : Nat→Nat) (ρ : DEnv Γ) (z : Nat) (F : Values (exChallenge p)) :
    Values.call (exChallenge p) (exResponse p) ((d.ex x).synthValue f ρ z) F=
      .cons (decode z).1 (d.synthValue f (extendD ρ (decode z).1) (decode z).2) := by
  let n:=unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)
  let m:=unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)
  let r : Ren (.nat::Γ) (.nat::.nat::Γ):=Ren.under (fun {_} i=>.there i)
  let row:=(d.rename r).subst (Sub.single n)
  let wit:=Pack.call [.nat] (shape p).witness row.synth (Pack.one m)
  let res : Pack (.nat::Γ) (exResponse p):=.cons n wit
  let δ : DEnv (.nat::Γ):=extendD ρ z
  let S:=exChallenge p
  let s : Ren (.nat::Γ) (bindCtx S (.nat::Γ)):=liftRen S (.nat::Γ)
  let result:=Pack.abstract S (.nat::Γ) (res.rename s)
  change Values.call S (exResponse p)
    (Values.call [.nat] (exWitness p) ((Pack.abstract [.nat] Γ result).den f ρ) (.cons z .nil)) F=_
  have e1:=Pack.abstract_den [.nat] Γ result f ρ (.cons z .nil)
  rw [e1]
  change Values.call S (exResponse p) (result.den f δ) F=_
  unfold result
  rw [Pack.abstract_den,Pack.rename_den s res f δ (bindEnv S δ F)
    (fun {_} i=>liftRen_den S (.nat::Γ) δ F i)]
  change Values.cons (n.den f δ) (wit.den f δ)=_
  have ne : n.den f δ=(decode z).1:=by
    unfold n
    rw [unary_den,runFirst]
    rfl
  have me : m.den f δ=(decode z).2:=by
    unfold m
    rw [unary_den,runSecond]
    rfl
  unfold wit
  rw [Pack.den_call]
  change Values.cons (n.den f δ)
    (Values.call [.nat] (shape p).witness (row.synth.den f δ) (.cons (m.den f δ) .nil))=_
  have a:=(d.rename r).subst_exact (Sub.single n) f (extendD δ (n.den f δ)) δ (fun {_} i=>Sub.single_den n f δ i)
  have b:=d.rename_exact r f (extendD ρ (n.den f δ)) (extendD δ (n.den f δ))
    (by intro A i; cases i <;> rfl)
  unfold row
  rw [a.2.2.2,b.2.2.2,ne,me]
  rfl

theorem SigmaBridge.ex_valid {Γ p} (d : SigmaBridge (.nat::Γ) p) (e : Env Γ) (x : Nat)
    (h : d.Valid (body0 e x)) : (d.ex x).Valid e := by
  constructor
  · intro f ρ
    change (∃ n,(exTest d).den f ρ n=0)↔¬∀ n,¬truth ((e.den f ρ).withNum x n) p
    constructor
    · rintro ⟨z,hz⟩ no
      rw [exTestExact] at hz
      have k:=(h.truthExact f (extendD ρ (decode z).1)).mp ⟨(decode z).2,hz⟩
      rw [body0Exact] at k
      exact no _ k
    · intro v
      obtain ⟨n,hn⟩:=Classical.not_forall.mp v
      have k : truth ((e.den f ρ).withNum x n) p:=Classical.byContradiction hn
      rw [←body0Exact e x n f ρ] at k
      obtain ⟨z,hz⟩:=(h.truthExact f (extendD ρ n)).mpr k
      refine ⟨encode n z,?_⟩
      rw [exTestExact,decoded]
      exact hz
  · intro f ρ w hraw
    change Values (exWitness p) at w
    rw [exCounterExact] at hraw
    let F:=(exF d).den f ρ
    let res:=Values.call (exChallenge p) (exResponse p) w F
    let n:=headVal res
    let v:=tailVal res
    have hm:=(exMatrix (e.den f ρ) x w F).mp hraw
    change ¬¬holds ((e.den f ρ).withNum x n) p v
      (Values.call (shape p).witness (shape p).counter
        (Values.call [.nat] ((shape p).counter.map (arrows (shape p).witness)) F (.cons n .nil)) v) at hm
    unfold F at hm
    rw [exFExact] at hm
    have k:=Classical.byContradiction hm
    change holds ((e.den f ρ).withNum x n) p v (d.counter f (extendD ρ n) v) at k
    rw [←body0Exact e x n f ρ] at k
    have q:=h.extractCorrect f (extendD ρ n) v k
    change (exTest d).den f ρ ((d.ex x).answer f ρ w)=0
    rw [exExtractExact]
    change (exTest d).den f ρ (encode n (d.answer f (extendD ρ n) v))=0
    rw [exTestExact,decoded]
    exact q
  · intro f ρ z c ht
    change (exTest d).den f ρ z=0 at ht
    rw [exTestExact] at ht
    apply (exMatrix (e.den f ρ) x ((d.ex x).synthValue f ρ z) c).mpr
    have H:=exSynthExact d x f ρ z c
    apply Eq.mpr (congrArg (fun res : Values (exResponse p)=>
      let n:=headVal res
      let v:=tailVal res
      ¬¬holds ((e.den f ρ).withNum x n) p v
        (Values.call (shape p).witness (shape p).counter
          (Values.call [.nat] (negShape (shape p)).witness c (.cons n .nil)) v)) H)
    change ¬¬holds ((e.den f ρ).withNum x (decode z).1) p
      (d.synthValue f (extendD ρ (decode z).1) (decode z).2)
      (Values.call (shape p).witness (shape p).counter
        (Values.call [.nat] ((shape p).counter.map (arrows (shape p).witness)) c
          (.cons (decode z).1 .nil))
        (d.synthValue f (extendD ρ (decode z).1) (decode z).2))
    intro no
    apply no
    rw [←body0Exact e x (decode z).1 f ρ]
    exact h.synthCorrect f (extendD ρ (decode z).1) (decode z).2 _ ht

#print axioms exSynthExact
#print axioms SigmaBridge.ex_valid
end Ground.Elementary.Functional
