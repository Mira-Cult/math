import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPiAll
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

theorem piRefuteExact {Γ p} (d : PiBridge (.nat::Γ) p) (x : Nat) (f : Nat→Nat) (ρ : DEnv Γ)
    (k : Nat) (s : Values (shape (.all0 x p)).witness) :
    (d.all0 x).counter f ρ k s =
      .cons (A:=(Ty.nat)) (decode k).1
        (d.counter f (extendD ρ (decode k).1) (decode k).2
          (Values.call [.nat] (shape p).witness s (.cons (decode k).1 .nil))) := by
  let V:=(shape p).witness.map (arrows [.nat])
  let W:=.nat::V
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ (.cons k s)
  let args:=Pack.args W Γ
  let kt:=headPack args
  let st:=tailPack args
  let n:=unary Aperture.Code.first kt
  let m:=unary Aperture.Code.second kt
  let row:=(d.rename r.under).subst (Sub.single n)
  let w:=Pack.call [.nat] (shape p).witness st (Pack.one n)
  let cc:=Pack.call (.nat::(shape p).witness) (shape p).counter row.refute (.cons m w)
  change Values.call W (.nat::(shape p).counter) ((Pack.abstract W Γ (.cons n cc)).den f ρ) (.cons k s)=_
  rw [Pack.abstract_den]
  have ke : kt.den f δ=k := (headPackExact args f δ).trans (congrArg headVal (Pack.args_den W Γ f ρ (.cons k s)))
  have se : st.den f δ=s := (tailPackExact args f δ).trans (congrArg tailVal (Pack.args_den W Γ f ρ (.cons k s)))
  have ne : n.den f δ=(decode k).1:=by unfold n; rw [unary_den,runFirst,ke]
  have me : m.den f δ=(decode k).2:=by unfold m; rw [unary_den,runSecond,ke]
  have we : w.den f δ=Values.call [.nat] (shape p).witness s (.cons (decode k).1 .nil):=by
    unfold w
    rw [Pack.den_call,se]
    change Values.call [.nat] (shape p).witness s (.cons (n.den f δ) .nil)=_
    rw [ne]
  have a:=(d.rename r.under).subst_exact (Sub.single n) f (extendD δ (n.den f δ)) δ (fun {_} i=>Sub.single_den n f δ i)
  have b:=d.rename_exact r.under f (extendD ρ (n.den f δ)) (extendD δ (n.den f δ))
    (by intro A i; cases i with | here=>rfl | there j=>exact liftRen_den W Γ ρ (.cons k s) j)
  change Values.cons (A:=.nat) (n.den f δ) (cc.den f δ)=_
  unfold cc
  rw [Pack.den_call]
  change Values.cons (A:=.nat) (n.den f δ)
    (Values.call (.nat::(shape p).witness) (shape p).counter (row.refute.den f δ) (.cons (m.den f δ) (w.den f δ)))=_
  unfold row
  rw [a.2.2.2,b.2.2.2,ne,me,we]
  rfl

theorem PiBridge.all0_valid {Γ p} (d : PiBridge (.nat::Γ) p) (e : Env Γ) (x : Nat)
    (h : d.Valid (body0 e x)) : (d.all0 x).Valid e := by
  constructor
  · intro f ρ
    constructor
    · rintro ⟨k,hk⟩ hall
      have hk' : (piTest d).den f ρ k=0:=hk
      rw [piTestExact] at hk'
      have nh:=(h.truthExact f (extendD ρ (decode k).1)).mp ⟨(decode k).2,hk'⟩
      rw [body0Exact] at nh
      exact nh (hall (decode k).1)
    · intro hn
      obtain ⟨n,nn⟩ : ∃ n,¬truth ((e.den f ρ).withNum x n) p := Classical.not_forall.mp hn
      have n':¬truth ((body0 e x).den f (extendD (A:=.nat) ρ n)) p:=by rwa [body0Exact]
      obtain ⟨m,hm⟩:=(h.truthExact f (extendD ρ n)).mpr n'
      refine ⟨encode n m,?_⟩
      change (piTest d).den f ρ (encode n m)=0
      rw [piTestExact,decoded]
      exact hm
  · intro f ρ c hc
    cases c with
    | cons n c=>
      change ¬holds ((e.den f ρ).withNum x n) p
        (Values.call [.nat] (shape p).witness ((Pack.abstract [.nat] Γ d.canonical).den f ρ) (.cons n .nil)) c at hc
      erw [Pack.abstract_den,←body0Exact e x n f ρ] at hc
      have ht:=h.extractCorrect f (extendD ρ n) c hc
      change (piTest d).den f ρ ((d.all0 x).answer f ρ (.cons n c))=0
      rw [piExtractExact,piTestExact,decoded]
      exact ht
  · intro f ρ k w hk
    change (piTest d).den f ρ k=0 at hk
    rw [piTestExact] at hk
    have hf:=h.refuteCorrect f (extendD ρ (decode k).1) (decode k).2
      (Values.call [.nat] (shape p).witness w (.cons (decode k).1 .nil)) hk
    rw [body0Exact] at hf
    rw [piRefuteExact]
    exact hf

def piBridge : (p : Form)→(Γ : List Ty)→Env Γ→RCA0.PiOne p→PiBridge Γ p
  | .all0 x q,Γ,e,h=>
    if hb:RCA0.boundedCheck (.all0 x q)=true then PiBridge.ofDecision (boundedDecision (.all0 x q) Γ e ((RCA0.boundedExact _).mp hb))
    else (piBridge q (.nat::Γ) (body0 e x) (h.resolve_left (fun hp=>hb ((RCA0.boundedExact _).mpr hp)))).all0 x
  | .eq t u,Γ,e,h => PiBridge.ofDecision (boundedDecision (.eq t u) Γ e h)
  | .lt t u,Γ,e,h => PiBridge.ofDecision (boundedDecision (.lt t u) Γ e h)
  | .mem t X,Γ,e,h => PiBridge.ofDecision (boundedDecision (.mem t X) Γ e h)
  | .imp p q,Γ,e,h => PiBridge.ofDecision (boundedDecision (.imp p q) Γ e h)
  | .neg p,Γ,e,h => PiBridge.ofDecision (boundedDecision (.neg p) Γ e h)
  | .all1 X p,Γ,e,h => PiBridge.ofDecision (boundedDecision (.all1 X p) Γ e h)

theorem piBridge_valid (p : Form) (Γ : List Ty) (e : Env Γ) (h : RCA0.PiOne p) :
    (piBridge p Γ e h).Valid e := by
  fun_induction piBridge p Γ e h
  all_goals first
    | exact PiBridge.all0_valid _ _ _ (by assumption)
    | exact PiBridge.ofDecision_valid _ _ (boundedDecision_valid _ _ _ _)

#print axioms piRefuteExact
#print axioms piBridge
#print axioms piBridge_valid
end Ground.Elementary.Functional
