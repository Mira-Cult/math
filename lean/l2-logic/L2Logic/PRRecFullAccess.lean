import L2Logic.PRRecAccess

/-! Open a complete original recursor graph, retaining its prefix
trace and final beta-value witnesses. The argument/output terms may
contain eleven; the beta index itself is opened as a genuinely fresh
variable before comparisons are performed. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def SlotClean (F : RecFrame) (t : Term) : Prop := ∀ x∈F.slotNames,x∉t.vars
theorem slotOfClean {F : RecFrame} {t : Term} (h : F.Clean t) : F.SlotClean t :=
  fun _ hx=>cleanProtected h hx
theorem slotBelow {F : RecFrame} {t : Term} (h : ∀ x∈t.vars,x<F.lo) : F.SlotClean t := by
  intro x hx mem
  have e:=h x mem
  simp only [slotNames,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [B,C,I,U,V] at e <;> omega

theorem slotB {F : RecFrame} {t : Term} (h : F.SlotClean t) : F.B∉t.vars:=h _ (by simp [slotNames])
theorem slotC {F : RecFrame} {t : Term} (h : F.SlotClean t) : F.C∉t.vars:=h _ (by simp [slotNames])
theorem slotI {F : RecFrame} {t : Term} (h : F.SlotClean t) : F.I∉t.vars:=h _ (by simp [slotNames])
theorem slotU {F : RecFrame} {t : Term} (h : F.SlotClean t) : F.U∉t.vars:=h _ (by simp [slotNames])
theorem slotV {F : RecFrame} {t : Term} (h : F.SlotClean t) : F.V∉t.vars:=h _ (by simp [slotNames])

theorem withFull {F : RecFrame} (ready : F.Ready) {k out : Term} (hk : F.SlotClean k) (ho : F.SlotClean out)
    {goal : L2.Form} (d : D T Γ (F.full k out)) (avoid : List Nat)
    (branch : ∀ b c,b∉avoid → c∉avoid → F.WitnessClean (.var b) → F.WitnessClean (.var c) →
      StateProof T (Γ++[.ex0 F.C (F.fullBody (.var b) (.var F.C) k out)]++[F.fullBody (.var b) (.var c) k out])
        F (.var b) (.var c) k →
      D T (Γ++[.ex0 F.C (F.fullBody (.var b) (.var F.C) k out)]++[F.fullBody (.var b) (.var c) k out])
        (F.last (.var b) (.var c) k out) →
      D T (Γ++[.ex0 F.C (F.fullBody (.var b) (.var F.C) k out)]++[F.fullBody (.var b) (.var c) k out]) goal) :
      D T Γ goal := by
  apply withExistsFreshShadow d (F.witnessAvoid++avoid)
  intro b _ fb _ _
  have cb:=witnessVar F (fun h=>fb (List.mem_append_left _ h))
  have eB : (L2.Form.ex0 F.C (F.fullBody (.var F.B) (.var F.C) k out)).subst0 F.B (.var b)=
      .ex0 F.C (F.fullBody (.var b) (.var F.C) k out) := by
    simp only [L2.Form.ex0,L2.Form.subst0,ite_eq_right (by simp [B,C] : F.C≠F.B)]
    rw [fullSubst F _ _ _ _ _ _ (by have :=ready.1; unfold B; omega)
      (by simp [B,I]) (by simp [B,U]) (by simp [B,V]) ready.2.1 ready.2.2.2.2.2.1]
    simp only [Term.subst,ite_true,term_subst_of_not_mem k _ _ (slotB hk),term_subst_of_not_mem out _ _ (slotB ho)]
    rw [ite_eq_right (by simp [B,C] : F.C≠F.B)]
  rw [eB]
  let E:=L2.Form.ex0 F.C (F.fullBody (.var b) (.var F.C) k out)
  have e : D T (Γ++[E]) E:=hyp (by simp)
  apply withExistsFreshShadow e (F.witnessAvoid++avoid)
  intro c _ fc _ _
  have cc:=witnessVar F (fun h=>fc (List.mem_append_left _ h))
  have eC : (F.fullBody (.var b) (.var F.C) k out).subst0 F.C (.var c)=F.fullBody (.var b) (.var c) k out := by
    rw [fullSubst F _ _ _ _ _ _ (by have :=ready.1; unfold C; omega)
      (by unfold C I; omega) (by unfold C U; omega) (by unfold C V; omega)
      ready.2.2.1 ready.2.2.2.2.2.2.1]
    have bn : b≠F.C:=Ne.symm (by simpa [Term.vars] using noC cb.1)
    simp [Term.subst,bn,
      term_subst_of_not_mem k _ _ (slotC hk),term_subst_of_not_mem out _ _ (slotC ho)]
  rw [eC]
  let Δ:=Γ++[E]++[F.fullBody (.var b) (.var c) k out]
  let H:=under T Δ
  have d : D T Δ (F.fullBody (.var b) (.var c) k out):=hyp (by simp [Δ])
  have a : D T Δ (F.init (.var b) (.var c)):=H.mp (H.and_left _ _) d
  have rest : D T Δ (.and (F.moves (.var b) (.var c) k) (F.last (.var b) (.var c) k out)):=H.mp (H.and_right _ _) d
  exact branch b c (fun h=>fb (List.mem_append_right _ h)) (fun h=>fc (List.mem_append_right _ h)) cb cc
    ⟨a,H.mp (H.and_left _ _) rest⟩ (H.mp (H.and_right _ _) rest)

def lastAt (_F : RecFrame) (b c k out i u : Term) : L2.Form :=
  .and (.eq i k) (.and (betaL2 b c i u) (.eq u out))

theorem withLast {F : RecFrame} (ready : F.Ready) {b c k out : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hk : F.SlotClean k) (ho : F.SlotClean out)
    {goal : L2.Form} (d : D T Γ (F.last b c k out)) (avoid : List Nat)
    (branch : ∀ i u,i∉avoid → u∉avoid → F.WitnessClean (.var i) → F.WitnessClean (.var u) →
      D T (Γ++[.ex0 F.U (F.lastAt b c k out (.var i) (.var F.U))]++[F.lastAt b c k out (.var i) (.var u)])
        (.eq (.var i) k) →
      D T (Γ++[.ex0 F.U (F.lastAt b c k out (.var i) (.var F.U))]++[F.lastAt b c k out (.var i) (.var u)])
        (betaL2 b c (.var i) (.var u)) →
      D T (Γ++[.ex0 F.U (F.lastAt b c k out (.var i) (.var F.U))]++[F.lastAt b c k out (.var i) (.var u)])
        (.eq (.var u) out) →
      D T (Γ++[.ex0 F.U (F.lastAt b c k out (.var i) (.var F.U))]++[F.lastAt b c k out (.var i) (.var u)]) goal) :
      D T Γ goal := by
  apply withExistsFreshShadow d (F.witnessAvoid++avoid)
  intro i _ fi _ _
  have ci:=witnessVar F (fun h=>fi (List.mem_append_left _ h))
  have eI : (L2.Form.ex0 F.U (.and (.eq (.var F.I) k)
       (.and (betaL2 b c (.var F.I) (.var F.U)) (.eq (.var F.U) out)))).subst0 F.I (.var i) =
       .ex0 F.U (F.lastAt b c k out (.var i) (.var F.U)) := by
    have i11 : F.I≠11:=by have :=ready.1; unfold I; omega
    have ui : F.U≠F.I:=by unfold U I; omega
    simp [lastAt,L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,ui,betaSubst _ _ _ _ _ _ i11,
      term_subst_of_not_mem b _ _ (noI hb),term_subst_of_not_mem c _ _ (noI hc),
      term_subst_of_not_mem k _ _ (slotI hk),term_subst_of_not_mem out _ _ (slotI ho)]
  rw [eI]
  let Δ:=Γ++[.ex0 F.U (F.lastAt b c k out (.var i) (.var F.U))]
  have e : D T Δ (.ex0 F.U (F.lastAt b c k out (.var i) (.var F.U))):=hyp (by simp [Δ])
  apply withExistsFreshShadow e (F.witnessAvoid++avoid)
  intro u _ fu _ _
  have cu:=witnessVar F (fun h=>fu (List.mem_append_left _ h))
  have eU : (F.lastAt b c k out (.var i) (.var F.U)).subst0 F.U (.var u)=F.lastAt b c k out (.var i) (.var u) := by
    have u11 : F.U≠11:=by have :=ready.1; unfold U; omega
    have ni : i≠F.U:=Ne.symm (by simpa [Term.vars] using noU ci.1)
    simp [lastAt,L2.Form.and,L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ u11,
      term_subst_of_not_mem b _ _ (noU hb),term_subst_of_not_mem c _ _ (noU hc),
      term_subst_of_not_mem k _ _ (slotU hk),term_subst_of_not_mem out _ _ (slotU ho),
      ni]
  rw [eU]
  let Φ:=Δ++[F.lastAt b c k out (.var i) (.var u)]
  let H:=under T Φ
  have d : D T Φ (F.lastAt b c k out (.var i) (.var u)):=hyp (by simp [Φ])
  have h1 : D T Φ (.eq (.var i) k):=H.mp (H.and_left _ _) d
  have h2 : D T Φ (.and (betaL2 b c (.var i) (.var u)) (.eq (.var u) out)):=H.mp (H.and_right _ _) d
  exact branch i u (fun h=>fi (List.mem_append_right _ h)) (fun h=>fu (List.mem_append_right _ h)) ci cu
    h1 (H.mp (H.and_left _ _) h2) (H.mp (H.and_right _ _) h2)

end L2Logic.ACA0.Context.RecFrame

namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem betaIndexEq {b c i j r : Term} (hi : 11∉i.vars) (hj : 11∉j.vars)
    (eq : D T Γ (.eq i j)) (d : D T Γ (betaL2 b c i r)) : D T Γ (betaL2 b c j r) := by
  let used:=11::(b.vars++c.vars++r.vars)
  let x:=freshVar used
  have fresh : x∉used:=freshVar_not_mem used
  have x11 : x≠11:=fun e=>fresh (by simp [used,e])
  have xb : x∉b.vars:=fun h=>fresh (by simp [used,h])
  have xc : x∉c.vars:=fun h=>fresh (by simp [used,h])
  have xr : x∉r.vars:=fun h=>fresh (by simp [used,h])
  let p:=betaL2 b c (.var x) r
  have sub (t : Term) : p.subst0 x t=betaL2 b c t r := by
    simp [p,betaSubst _ _ _ _ _ _ x11,Term.subst,term_subst_of_not_mem b _ _ xb,
      term_subst_of_not_mem c _ _ xc,term_subst_of_not_mem r _ _ xr]
  have rule : D T Γ (.imp (.eq i j) (.imp (p.subst0 x i) (p.subst0 x j))) :=
    lift (.ax (.eqSubst x i j p (betaSafe _ _ _ _ _ _ hi) (betaSafe _ _ _ _ _ _ hj)))
  rw [sub,sub] at rule
  exact mp (mp rule eq) d

#print axioms RecFrame.withFull
#print axioms RecFrame.withLast
#print axioms betaIndexEq
end L2Logic.ACA0.Context
