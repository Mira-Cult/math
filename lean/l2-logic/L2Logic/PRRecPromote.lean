import L2Logic.PRRecWitnesses

/-! A checked beta-extension witness preserves the old initial
and transition graph constraints. The new transition is inserted at
the exact next index. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure Carry (T : L2.Form→Prop) (Γ : List L2.Form) (F : RecFrame) (E : ExtensionNames)
    (b c k w : Term) : Prop where
  dist : E.Distinct
  fresh : ∀ x∈E.names,x∉11::(b.vars++c.vars++k.succ.vars++w.vars++F.names)
  proof : ExtensionProof T Γ E b c (.succ k) w

theorem Carry.weaken {F : RecFrame} {E : ExtensionNames} {b c k w : Term} {Δ : List L2.Form}
    (h : Carry T Γ F E b c k w) (ext : ∀ p∈Γ,p∈Δ) : Carry T Δ F E b c k w :=
  ⟨h.dist,h.fresh,h.proof.weaken ext⟩

theorem Carry.freshParts {F : RecFrame} {E : ExtensionNames} {b c k w : Term}
    (h : Carry T Γ F E b c k w) {x : Nat} (hx : x∈E.names) :
    x≠11 ∧ x∉b.vars ∧ x∉c.vars ∧ x∉k.vars ∧ x∉w.vars ∧ x∉F.names := by
  have e:=h.fresh x hx
  simpa [Term.vars,List.mem_append] using e

theorem Carry.cleanA {F : RecFrame} {E : ExtensionNames} {b c k w : Term}
    (h : Carry T Γ F E b c k w) : F.Clean (.var E.a) :=
  cleanVar F (h.freshParts (by simp [ExtensionNames.names])).2.2.2.2.2

theorem Carry.cleanC {F : RecFrame} {E : ExtensionNames} {b c k w : Term}
    (h : Carry T Γ F E b c k w) : F.Clean (.var E.z) :=
  cleanVar F (h.freshParts (by simp [ExtensionNames.names])).2.2.2.2.2

theorem Carry.oldAt {F : RecFrame} {E : ExtensionNames} {b c k w i r : Term}
    (h : Carry T Γ F E b c k w) (hi : 11∉i.vars) (hr : 11∉r.vars)
    (ir : E.r∉i.vars) (lt : D T Γ (.lt i (.succ k))) (d : D T Γ (betaL2 b c i r)) :
    D T Γ (betaL2 (.var E.a) (.var E.z) i r) := by
  have fi:=h.freshParts (x:=E.i) (by simp [ExtensionNames.names])
  have fr:=h.freshParts (x:=E.r) (by simp [ExtensionNames.names])
  exact h.proof.at h.dist fi.1 fr.1 ⟨fi.2.1,fi.2.2.1,fi.2.2.2.1⟩
    ⟨fr.2.1,fr.2.2.1,ir⟩ ⟨hi,ir⟩ hr lt d

theorem Carry.rNotI {F : RecFrame} {E : ExtensionNames} {b c k w : Term}
    (h : Carry T Γ F E b c k w) : E.r≠F.I := by
  intro eq
  exact (h.freshParts (x:=E.r) (by simp [ExtensionNames.names])).2.2.2.2.2 (by simp [names,eq])

theorem promoteInit {F : RecFrame} (ready : F.Ready) {E : ExtensionNames} {b c k w : Term}
    (fresh : F.ContextClean Γ) (carry : Carry T Γ F E b c k w)
    (d : D T Γ (F.init b c)) : D T Γ (F.init (.var E.a) (.var E.z)) := by
  apply ex0Elim d
  · let Δ:=Γ++[F.initBody b c]
    let H:=under T Δ
    have body : D T Δ (F.initBody b c):=hyp (by simp [Δ])
    have old : D T Δ (betaL2 b c .zero (.var F.U)):=H.mp (H.and_left _ _) body
    have base : D T Δ F.initial:=H.mp (H.and_right _ _) body
    have h11 : 11≠F.U:=by have :=ready.1; unfold U; omega
    have new := (carry.weaken (Δ:=Δ) (fun f hf=>List.mem_append_left _ hf)).oldAt
      (by simp [Term.vars]) (by simp [Term.vars,h11]) (by simp [Term.vars])
      (liftPA (zero_lt_succ k)) old
    have both : D T Δ (F.initBody (.var E.a) (.var E.z)):=H.and_intro new base
    exact ex0Intro (s:=.var F.U) (safeNumSelf _ _) (by rwa [substNumSelf])
  · exact contextNoU fresh
  · simp [init,L2.Form.ex0,L2.Form.freeNumVars]

theorem promoteOldMove {F : RecFrame} (ready : F.Ready) {E : ExtensionNames} {b c k w : Term}
    (carry : Carry T Γ F E b c k w)
    (fU : ∀ p∈Γ,F.U∉p.freeNumVars) (fV : ∀ p∈Γ,F.V∉p.freeNumVars)
    (lt : D T Γ (.lt (.var F.I) k))
    (d : D T Γ (F.move b c)) : D T Γ (F.move (.var E.a) (.var E.z)) := by
  apply ex0Elim d
  · let P:=L2.Form.ex0 F.V (F.moveBody b c)
    let Δ:=Γ++[P]
    have h : D T Δ P:=hyp (by simp [Δ])
    apply ex0Elim h
    · let Φ:=Δ++[F.moveBody b c]
      let H:=under T Φ
      have body : D T Φ (F.moveBody b c):=hyp (by simp [Φ])
      have oldI : D T Φ (betaL2 b c (.var F.I) (.var F.U)):=H.mp (H.and_left _ _) body
      have rest : D T Φ (.and (betaL2 b c (.succ (.var F.I)) (.var F.V)) F.step):=H.mp (H.and_right _ _) body
      have oldV : D T Φ (betaL2 b c (.succ (.var F.I)) (.var F.V)):=H.mp (H.and_left _ _) rest
      have step : D T Φ F.step:=H.mp (H.and_right _ _) rest
      have ext : ∀ f∈Γ,f∈Φ:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
      have car:=carry.weaken ext
      have l := weaken lt ext
      have hi : 11≠F.I:=by have :=ready.1; unfold I; omega
      have hu : 11≠F.U:=by have :=ready.1; unfold U; omega
      have hv : 11≠F.V:=by have :=ready.1; unfold V; omega
      have ir:=carry.rNotI
      have newI := car.oldAt (by simp [Term.vars,hi]) (by simp [Term.vars,hu])
        (by simp [Term.vars,ir]) (ltSuccRight l) oldI
      have newV := car.oldAt (by simp [Term.vars,hi]) (by simp [Term.vars,hv])
        (by simp [Term.vars,ir]) (ltSuccCongr l) oldV
      have both : D T Φ (F.moveBody (.var E.a) (.var E.z)):=H.and_intro newI (H.and_intro newV step)
      have e : D T Φ (.ex0 F.V (F.moveBody (.var E.a) (.var E.z))) :=
        ex0Intro (s:=.var F.V) (safeNumSelf _ _) (by rwa [substNumSelf])
      exact ex0Intro (s:=.var F.U) (safeNumSelf _ _) (by rwa [substNumSelf])
    · intro p hp
      rcases List.mem_append.mp hp with hh|hh
      · exact fV p hh
      · have e : p=P:=by simpa using hh
        subst p
        simp [P,L2.Form.ex0,L2.Form.freeNumVars]
    · simp [move,L2.Form.ex0,L2.Form.freeNumVars]
  · exact fU
  · simp [move,L2.Form.ex0,L2.Form.freeNumVars]

theorem promoteMoves {F : RecFrame} (ready : F.Ready) {E : ExtensionNames} {b c k w : Term}
    (fresh : F.ContextClean Γ) (hk : F.WitnessClean k)
    (carry : Carry T Γ F E b c k w)
    (old : D T Γ (F.moves b c k))
    (new : D T Γ ((F.move (.var E.a) (.var E.z)).subst0 F.I k)) :
    D T Γ (F.moves (.var E.a) (.var E.z) (.succ k)) := by
  apply gen0
  · apply introImp
    let i:=Term.var F.I
    let le:=L2.Form.lt i (.succ k)
    let Δ:=Γ++[le]
    let H:=under T Δ
    let l:=L2.Form.lt i k
    let r:=L2.Form.eq i k
    let goal:=F.move (.var E.a) (.var E.z)
    have h : D T Δ le:=hyp (by simp [Δ])
    have either : D T Δ (.or l r):=H.mp (H.iff_mp (lift (.ax (.ltSucc i k)))) h
    have left : D T Δ (.imp l goal) := by
      apply introImp
      let Φ:=Δ++[l]
      have ext : ∀ p∈Γ,p∈Φ:=fun p hp=>List.mem_append_left _ (List.mem_append_left _ hp)
      have h : D T Φ l:=hyp (by simp [Φ])
      have pu : F.U≠F.I:=by unfold U I; omega
      have pv : F.V≠F.I:=by unfold V I; omega
      have fU : ∀ p∈Φ,F.U∉p.freeNumVars := by
        intro p hp
        rcases List.mem_append.mp hp with e|e
        · rcases List.mem_append.mp e with e'|e'
          · exact contextNoU fresh p e'
          · have eq : p=le:=by simpa using e'
            subst p
            simp [le,i,L2.Form.freeNumVars,Term.vars,pu,noU hk.1]
        · have eq : p=l:=by simpa using e
          subst p
          simp [l,i,L2.Form.freeNumVars,Term.vars,pu,noU hk.1]
      have fV : ∀ p∈Φ,F.V∉p.freeNumVars := by
        intro p hp
        rcases List.mem_append.mp hp with e|e
        · rcases List.mem_append.mp e with e'|e'
          · exact contextNoV fresh p e'
          · have eq : p=le:=by simpa using e'
            subst p
            simp [le,i,L2.Form.freeNumVars,Term.vars,pv,noV hk.1]
        · have eq : p=l:=by simpa using e
          subst p
          simp [l,i,L2.Form.freeNumVars,Term.vars,pv,noV hk.1]
      have d := mp (all0Self (weaken old ext)) h
      exact promoteOldMove ready (carry.weaken ext) fU fV h d
    have right : D T Δ (.imp r goal) := by
      apply introImp
      let Φ:=Δ++[r]
      have eq : D T Φ r:=hyp (by simp [Φ])
      exact moveAtEqual hk (eqSymm eq) (weaken new (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)))
    exact H.mp (H.or_elim left right) either
  · exact contextNoI fresh

#print axioms promoteInit
#print axioms promoteMoves
end L2Logic.ACA0.Context.RecFrame
