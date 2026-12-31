import L2Logic.PRRecPromote

/-! Base trace state from a genuinely total initial graph and one
literal beta extension. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem extensionNamesClean {F : RecFrame} {E : ExtensionNames} {b c n w : Term}
    (fresh : ∀ x∈E.names,x∉11::(b.vars++c.vars++n.vars++w.vars++F.names)) :
    F.Clean (.var E.a) ∧ F.Clean (.var E.z) ∧ F.Clean (.var E.i) ∧ F.Clean (.var E.r) := by
  have fre (x : Nat) (hx : x∈E.names) : x∉F.names := by
    intro h; exact fresh x hx (by simp [h])
  exact ⟨cleanVar F (fre _ (by simp [ExtensionNames.names])),
    cleanVar F (fre _ (by simp [ExtensionNames.names])),
    cleanVar F (fre _ (by simp [ExtensionNames.names])),
    cleanVar F (fre _ (by simp [ExtensionNames.names]))⟩

theorem extensionBodyClean {F : RecFrame} {E : ExtensionNames} {b c n w : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hn : F.Clean n) (hw : F.Clean w)
    (fresh : ∀ x∈E.names,x∉11::(b.vars++c.vars++n.vars++w.vars++F.names)) :
    F.FormClean (E.body b c n w) := by
  obtain ⟨ha,hz,hi,hr⟩:=extensionNamesClean fresh
  intro x hx h
  simp only [ExtensionNames.body,L2.Form.and,L2.Form.freeNumVars,List.mem_append] at h
  rcases h with h|h
  · exact cleanBeta ha hz hn hw x hx h
  · simp only [List.mem_filter,bne_iff_ne,List.mem_append] at h
    rcases h with ⟨h|h,_⟩
    · exact h.elim (cleanProtected hi hx) (cleanProtected hn hx)
    · rcases h with ⟨h|h,_⟩
      · exact cleanBeta hb hc hi hr x hx h
      · exact cleanBeta ha hz hi hr x hx h

theorem extensionContextClean {F : RecFrame} {E : ExtensionNames} {b c n w : Term}
    (hΓ : F.ContextClean Γ) (hb : F.Clean b) (hc : F.Clean c) (hn : F.Clean n) (hw : F.Clean w)
    (fresh : ∀ x∈E.names,x∉11::(b.vars++c.vars++n.vars++w.vars++F.names)) :
    F.ContextClean (E.ctx Γ b c n w) := by
  have h:=extensionBodyClean hb hc hn hw fresh
  apply contextAppend
  · apply contextAppend hΓ
    apply contextOne
    intro x hx hm
    exact h x hx (List.mem_filter.mp hm).1
  · exact contextOne h

theorem emptyMoves (F : RecFrame) (b c : Term) : D T [] (F.moves b c .zero) := by
  apply gen0
  · exact (under T []).mp ((under T []).ex_falso _ _) (lift (.ax (.ltZero (.var F.I))))
  · simp

theorem baseState (F : RecFrame) (ready : F.Ready) (total : D T [] (.ex0 F.U F.initial)) :
    D T [] (F.stateEx .zero) := by
  apply withExistsFreshShadow total F.witnessAvoid
  intro u _ fu _ _
  let Δ:=[F.initial.subst0 F.U (.var u)]
  have cu:=witnessVar F fu
  have base : D T Δ (F.initial.subst0 F.U (.var u)):=hyp (by simp [Δ])
  apply withBetaExtension (b:=.zero) (c:=.zero) (n:=.zero) (w:=.var u)
    (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (no11 cu.1) (F.stateEx .zero) F.names
  intro E _ hE
  let Φ:=E.ctx Δ .zero .zero .zero (.var u)
  have d : D T Φ (E.body .zero .zero .zero (.var u)):=hyp (by simp [Φ,ExtensionNames.ctx])
  let ext := ExtensionProof.ofDerives d
  obtain ⟨ha,hc,_,_⟩:=extensionNamesClean (F:=F) hE
  have init := initAtIntro ready ha hc cu ext.endValue (weaken base (E.ctxExt _ _ _ _))
  have moves : D T Φ (F.moves (.var E.a) (.var E.z) .zero):=
    weaken (emptyMoves F _ _) (by simp)
  exact stateIntro ready ha hc (cleanZero F) ⟨init,moves⟩

#print axioms baseState
end L2Logic.ACA0.Context.RecFrame
