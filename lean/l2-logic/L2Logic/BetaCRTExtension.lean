import L2Logic.BetaCRTInduction

/-! Exact extension consequence of the finite CRT invariant: the new
beta code has the specified last value and agrees with every previous
beta value. This is an object derivation in the original calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def extensionBody (F : CRTData) (A : Term) : L2.Form :=
  .and (betaL2 A F.C F.n F.w)
    (.all0 F.iName (.imp (.lt (.var F.iName) F.n)
      (.all0 F.rName (.imp (betaL2 F.b F.c (.var F.iName) (.var F.rName))
        (betaL2 A F.C (.var F.iName) (.var F.rName))))))

theorem extensionAtEnd {F : CRTData} (ready : F.Ready) {A : Term} (ha : F.Clean A)
    (pref : D T Γ (F.prefixState A (.succ F.n))) :
    D T Γ (betaL2 A F.C F.n F.w) := by
  have hn:=ready.2.2.2.1
  have row := rowAt ready ha (cleanSucc hn) (indexOfClean hn) pref (liftPA (lt_succ_self F.n))
  apply withRow ready ha (indexOfClean hn) row []
  intro r _ hr
  let E:=F.bodyRow A F.n (.var r)
  let Δ:=Γ++[E]
  let H:=under T Δ
  have body : D T Δ E:=hyp (by simp [Δ])
  have res : D T Δ (F.residueAt F.n (.var r)):=H.mp (H.and_left _ _) body
  have new : D T Δ (betaL2 A F.C F.n (.var r)):=H.mp (H.and_right _ _) body
  let p:=L2.Form.and (.lt F.n F.n) (betaL2 F.b F.c F.n (.var r))
  let q:=L2.Form.and (.eq F.n F.n) (.eq (.var r) F.w)
  let goal:=betaL2 A F.C F.n F.w
  have bad : D T Δ (.imp p goal) := by
    apply introImp
    let E2:=Δ++[p]
    let J:=under T E2
    have d : D T E2 p:=hyp (by simp [E2])
    exact J.mp (J.mp (J.ex_falso _ _) (notLtSelf F.n)) (J.mp (J.and_left _ _) d)
  have good : D T Δ (.imp q goal) := by
    apply introImp
    let E2:=Δ++[q]
    let J:=under T E2
    have d : D T E2 q:=hyp (by simp [E2])
    exact betaRewrite (no11 hr) (no11 ready.2.2.2.2.1)
      (J.mp (J.and_right _ _) d) (weaken new (fun f hf=>List.mem_append_left _ hf))
  exact H.mp (H.or_elim bad good) res

theorem extensionPreserves {F : CRTData} (ready : F.Ready) {A : Term} (ha : F.Clean A)
    (fresh : F.ContextClean Γ) (pref : D T Γ (F.prefixState A (.succ F.n))) :
    D T Γ (.all0 F.iName (.imp (.lt (.var F.iName) F.n)
      (.all0 F.rName (.imp (betaL2 F.b F.c (.var F.iName) (.var F.rName))
        (betaL2 A F.C (.var F.iName) (.var F.rName)))))) := by
  let i:=Term.var F.iName
  let r:=Term.var F.rName
  let hi:=indexSelf F
  have h11i:=index11 ready hi
  have h11r : 11∉r.vars := by
    have e : 11≠F.rName:=by have :=ready.1; unfold rName; omega
    simp [r,Term.vars,e]
  have hn:=ready.2.2.2.1
  apply gen0
  · apply introImp
    let le:=L2.Form.lt i F.n
    let Δ:=Γ++[le]
    apply gen0
    · apply introImp
      let old:=betaL2 F.b F.c i r
      let E:=Δ++[old]
      have hl : D T E le:=hyp (by simp [E,Δ])
      have pf := weaken (Δ:=E) pref (fun f h=>List.mem_append_left _ (List.mem_append_left _ h))
      have row:=rowAt ready ha (cleanSucc hn) hi pf (ltSuccRight hl)
      apply withRow ready ha hi row []
      intro s _ hs
      let E2:=E++[F.bodyRow A i (.var s)]
      let H:=under T E2
      have d : D T E2 (F.bodyRow A i (.var s)):=hyp (by simp [E2])
      have res : D T E2 (F.residueAt i (.var s)):=H.mp (H.and_left _ _) d
      have new : D T E2 (betaL2 A F.C i (.var s)):=H.mp (H.and_right _ _) d
      let p:=L2.Form.and le (betaL2 F.b F.c i (.var s))
      let q:=L2.Form.and (.eq i F.n) (.eq (.var s) F.w)
      let goal:=betaL2 A F.C i r
      have good : D T E2 (.imp p goal) := by
        apply introImp
        let Φ:=E2++[p]
        let J:=under T Φ
        have d : D T Φ p:=hyp (by simp [Φ])
        have oldS : D T Φ (betaL2 F.b F.c i (.var s)):=J.mp (J.and_right _ _) d
        have oldR : D T Φ old:=hyp (by simp [Φ,E2,E])
        have eq := J.mp (J.mp (lift (betaUnique F.b F.c i (.var s) r
          (no11 ready.2.1) (no11 ready.2.2.1) h11i (no11 hs) h11r)) oldS) oldR
        exact betaRewrite (no11 hs) h11r eq (weaken new (fun f h=>List.mem_append_left _ h))
      have bad : D T E2 (.imp q goal) := by
        apply introImp
        let Φ:=E2++[q]
        let J:=under T Φ
        have d : D T Φ q:=hyp (by simp [Φ])
        have eq : D T Φ (.eq i F.n):=J.mp (J.and_left _ _) d
        have l : D T Φ le:=hyp (by simp [Φ,E2,E,Δ])
        have absurd : D T Φ (.lt F.n F.n):=mp (ltRwLeft F.n eq) l
        exact J.mp (J.mp (J.ex_falso _ _) (notLtSelf F.n)) absurd
      exact H.mp (H.or_elim good bad) res
    · intro f hf
      rcases List.mem_append.mp hf with hf'|hf'
      · exact fresh f hf' _ (by simp [names])
      · have eq : f=le:=by simpa using hf'
        subst f
        have neq : F.rName≠F.iName:=by unfold rName iName; omega
        simp [le,L2.Form.freeNumVars,i,Term.vars,neq,noR hn]
  · exact contextNoI fresh

theorem extensionFromPrefix {F : CRTData} (ready : F.Ready) {A : Term} (ha : F.Clean A)
    (fresh : F.ContextClean Γ) (pref : D T Γ (F.prefixState A (.succ F.n))) :
    D T Γ (F.extensionBody A) :=
  (under T Γ).and_intro (extensionAtEnd ready ha pref) (extensionPreserves ready ha fresh pref)

#print axioms extensionFromPrefix
end L2Logic.ACA0.Context.CRTData
