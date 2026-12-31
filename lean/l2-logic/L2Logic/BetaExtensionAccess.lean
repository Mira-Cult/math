import L2Logic.BetaExtension

/-! Fresh witness elimination and per-index preservation from the
literal Gödel-beta extension theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure ExtensionNames where
  a : Nat
  z : Nat
  i : Nat
  r : Nat

def ExtensionNames.names (E : ExtensionNames) := [E.a,E.z,E.i,E.r]
def ExtensionNames.Distinct (E : ExtensionNames) : Prop :=
  E.a≠E.z ∧ E.a≠E.i ∧ E.a≠E.r ∧ E.z≠E.i ∧ E.z≠E.r ∧ E.i≠E.r

def ExtensionNames.body (E : ExtensionNames) (b c n w : Term) : L2.Form :=
  .and (betaL2 (.var E.a) (.var E.z) n w)
    (.all0 E.i (.imp (.lt (.var E.i) n)
      (.all0 E.r (.imp (betaL2 b c (.var E.i) (.var E.r))
        (betaL2 (.var E.a) (.var E.z) (.var E.i) (.var E.r))))))

def ExtensionNames.ctx (E : ExtensionNames) (Γ : List L2.Form) (b c n w : Term) : List L2.Form :=
  Γ++[.ex0 E.a (E.body b c n w)]++[E.body b c n w]

theorem ExtensionNames.ctxExt (E : ExtensionNames) (b c n w : Term) :
    ∀ f∈Γ,f∈E.ctx Γ b c n w :=
  fun _ h=>List.mem_append_left _ (List.mem_append_left _ h)

theorem withBetaExtension {b c n w : Term}
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hn : 11∉n.vars) (hw : 11∉w.vars)
    (goal : L2.Form) (avoid : List Nat)
    (branch : ∀ E : ExtensionNames, E.Distinct →
      (∀ x∈E.names,x∉11::(b.vars++c.vars++n.vars++w.vars++avoid)) →
      D T (E.ctx Γ b c n w) goal) : D T Γ goal := by
  let av:=avoid++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars
  obtain ⟨a,z,i,r,az,ai,ar,zi,zr,ir,fa,fz,fi,fr,d⟩:=betaExtension (T:=T) b c n w hb hc hn hw av
  let E:ExtensionNames:=⟨a,z,i,r⟩
  have hD : E.Distinct:=⟨az,ai,ar,zi,zr,ir⟩
  have fresh : ∀ x∈E.names,x∉11::(b.vars++c.vars++n.vars++w.vars++av) := by
    intro x h
    simp only [E,ExtensionNames.names,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have fctx (x : Nat) (h : x∈E.names) (p : L2.Form) (hp : p∈Γ) : x∉p.freeNumVars := by
    intro mem
    have ht : x∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨p,hp,mem⟩
    exact fresh x h (by simp [av,ht])
  have fgoal (x : Nat) (h : x∈E.names) : x∉goal.freeNumVars :=
    fun mem=>fresh x h (by simp [av,mem])
  have ed : D T Γ (.ex0 z (.ex0 a (E.body b c n w))) :=lift d
  apply ex0Elim ed
  · let Δ:=Γ++[.ex0 a (E.body b c n w)]
    have h : D T Δ (.ex0 a (E.body b c n w)):=hyp (by simp [Δ])
    apply ex0Elim h
    · apply branch E hD
      intro x hx mem
      apply fresh x hx
      have eq : 11::(b.vars++c.vars++n.vars++w.vars++av) =
          (11::(b.vars++c.vars++n.vars++w.vars++avoid))++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars := by
        simp [av,List.append_assoc]
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_left _ mem)
    · intro p hp
      rcases List.mem_append.mp hp with e|e
      · exact fctx a (by simp [E,ExtensionNames.names]) p e
      · have r : p=.ex0 a (E.body b c n w):=by simpa using e
        subst p
        simp [L2.Form.ex0,L2.Form.freeNumVars]
    · exact fgoal a (by simp [E,ExtensionNames.names])
  · exact fctx z (by simp [E,ExtensionNames.names])
  · exact fgoal z (by simp [E,ExtensionNames.names])

structure ExtensionProof (T : L2.Form→Prop) (Γ : List L2.Form) (E : ExtensionNames)
    (b c n w : Term) : Prop where
  endValue : D T Γ (betaL2 (.var E.a) (.var E.z) n w)
  preserves : D T Γ (.all0 E.i (.imp (.lt (.var E.i) n)
      (.all0 E.r (.imp (betaL2 b c (.var E.i) (.var E.r))
        (betaL2 (.var E.a) (.var E.z) (.var E.i) (.var E.r))))))

theorem ExtensionProof.ofDerives {E : ExtensionNames} {b c n w : Term}
    (d : D T Γ (E.body b c n w)) : ExtensionProof T Γ E b c n w :=
  ⟨(under T Γ).mp ((under T Γ).and_left _ _) d,(under T Γ).mp ((under T Γ).and_right _ _) d⟩

theorem ExtensionProof.weaken {E : ExtensionNames} {b c n w : Term} {Δ : List L2.Form}
    (d : ExtensionProof T Γ E b c n w) (h : ∀ f∈Γ,f∈Δ) : ExtensionProof T Δ E b c n w :=
  ⟨Context.weaken d.endValue h,Context.weaken d.preserves h⟩

theorem ExtensionProof.at {E : ExtensionNames} {b c n w i r : Term}
    (d : ExtensionProof T Γ E b c n w) (dist : E.Distinct)
    (i11 : E.i≠11) (r11 : E.r≠11)
    (fi : E.i∉b.vars ∧ E.i∉c.vars ∧ E.i∉n.vars)
    (fr : E.r∉b.vars ∧ E.r∉c.vars ∧ E.r∉i.vars)
    (hi : 11∉i.vars ∧ E.r∉i.vars) (hr : 11∉r.vars)
    (lt : D T Γ (.lt i n)) (old : D T Γ (betaL2 b c i r)) :
    D T Γ (betaL2 (.var E.a) (.var E.z) i r) := by
  have h := all0Elim d.preserves i (by
    simp [SafeSubst0,betaSafe _ _ _ _ _ _ hi.1,hi.2])
  have se : (L2.Form.imp (.lt (.var E.i) n)
      (.all0 E.r (.imp (betaL2 b c (.var E.i) (.var E.r))
        (betaL2 (.var E.a) (.var E.z) (.var E.i) (.var E.r))))).subst0 E.i i =
      .imp (.lt i n) (.all0 E.r (.imp (betaL2 b c i (.var E.r))
        (betaL2 (.var E.a) (.var E.z) i (.var E.r)))) := by
    simp [L2.Form.subst0,Term.subst,Ne.symm dist.2.2.2.2.2,
      dist.2.1,dist.2.2.2.1,betaSubst _ _ _ _ _ _ i11,
      term_subst_of_not_mem b _ _ fi.1,term_subst_of_not_mem c _ _ fi.2.1,
      term_subst_of_not_mem n _ _ fi.2.2]
  rw [se] at h
  have all := mp h lt
  have out := all0Elim all r (by simp [SafeSubst0,betaSafe _ _ _ _ _ _ hr])
  have re : (L2.Form.imp (betaL2 b c i (.var E.r))
      (betaL2 (.var E.a) (.var E.z) i (.var E.r))).subst0 E.r r=
      .imp (betaL2 b c i r) (betaL2 (.var E.a) (.var E.z) i r) := by
    simp [L2.Form.subst0,Term.subst,dist.2.2.1,dist.2.2.2.2.1,betaSubst _ _ _ _ _ _ r11,
      term_subst_of_not_mem b _ _ fr.1,term_subst_of_not_mem c _ _ fr.2.1,term_subst_of_not_mem i _ _ fr.2.2]
  rw [re] at out
  exact mp out old

#print axioms withBetaExtension
#print axioms ExtensionProof.at
end L2Logic.ACA0.Context
