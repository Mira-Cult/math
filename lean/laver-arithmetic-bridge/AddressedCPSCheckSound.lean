import AddressedCPSSyntaxEquations
import NativeStoredRecursor
import NativeTerminalTrace

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace NativeQuery.AddressedCPSCheckSound
open NativeLongAsk NativeLazyReceipt NativeStreamTrace NativeAnnotationErasure
open NativeCPSRuntime NativeSelectedSemantics AddressedCPSLogicalRelation NativeTerminalTrace
open AddressedCPSCompiler NativeTypedBuilders AddressedTypeTranslation AddressedCPSSyntaxEquations NativeStoredRecursor
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data E IsValue Job Run Env atomic)
open Aperture.Tier (Alg Obj Dict sem Strict push rename bump viaSem Via semInst arg)
open Aperture.Tier.Native.Ask (Check)

variable {r : Nat → Nat} {S : Nat → Term → Prop} {F : Nat → Term → Prop}
  {g : Nat}

def Meaning (g : Nat) (r : Nat → Nat) (S : Nat → Term → Prop) (F : Nat → Term → Prop)
    (α : Dict Candidate) (a : ATy) : Candidate := sem (algebra g r S F) a α

def Fits (g : Nat) (r : Nat → Nat) (S : Nat → Term → Prop) (F : Nat → Term → Prop)
    (α : Dict Candidate) (Γ : List ATy) (ρ : Env) (env : Nat → Term) : Prop :=
  ∀ {i a}, Γ[i]? = some a → Value (env i) ∧ Meaning g r S F α a (ρ i) (env i)

theorem Fits.add {α Γ ρ env a d v} (h : Fits g r S F α Γ ρ env)
    (hv : Value v) (hm : Meaning g r S F α a d v) :
    Fits g r S F α (a::Γ) (extend d ρ) (extend v env) := by
  intro i b e; cases i with
  | zero =>
    have eq : a = b := Option.some.inj e
    subst b; exact ⟨hv,hm⟩
  | succ i => exact h e

theorem Fits.weak {α Γ ρ env} (h : Fits g r S F α Γ ρ env) (j : Nat)
    (Y : Obj Candidate j) :
    Fits g r S F (push α j Y) (Γ.map (rename (bump j))) ρ env := by
  intro i b h'
  rw [List.getElem?_map] at h'
  cases e : Γ[i]? with
  | none => simp [e] at h'
  | some u =>
    rw [e] at h'
    have eq : rename (bump j) u = b := Option.some.inj h'
    rw [←eq,Meaning,viaSem (algebra g r S F) (Via.bumped α j Y)]
    exact h e

theorem atomicRun (v : IsValue m) (ρ : Env) (r : Nat → Nat) :
    Run r (.run m ρ) (atomic ρ m) := by
  cases m <;> first | exact .ret | exact .lam | exact .zero | contradiction

theorem unitComp {κ Γ t a} (v : Tm g κ (trCtx g κ Γ) (translate g κ a))
    {α ρ env} (h : Pending (Meaning g r S F α a (atomic ρ t)) (v.term.sub env))
    (hv : IsValue t) :
    Comp r S F (Meaning g r S F α a) (.run t ρ) ((ofValue (t:=t) v).computation.term.sub env) := by
  refine (compEta (atomicRun hv ρ r) h).congr ?_
  change shape ((eta v (translateKind _ _ _)).term.sub env) = _
  rw [subShape (etaShape v _) env,etaRawSub]

theorem genPending {R : Candidate} {d : Data} {t : Term} {env : Nat → Term}
    (h : Pending (R d) (t.sub env)) (j : Kind) (a : Ty) :
    Pending (R d) (.spec ((Term.gen j t).sub env) a) := by
  obtain ⟨v,hv,hV,hR⟩ := h
  let z := (t.sub (fun i => (env i).tyRen (·+1))).tyPlug a
  have e : shape z = shape (t.sub env) := by
    rw [show shape z = shape (t.sub (fun i => (env i).tyRen (·+1))) from shapeTyPlug _ _,
      shapeSub,shapeSub]
    apply congrArg (fun rho => (shape t).sub rho)
    funext n; exact shapeTyRen _ _
  obtain ⟨w,hw,ew⟩ := shapeSilent hv z e
  exact ⟨w,.step (.typeBeta j _ a) hw,shapeValue ew.symm hV,R.shapeInvariant hR ew⟩

/-- Isolated, precise proof obligation for the actual suspended-value
Church recursor; no assumption about source runs or proof soundness
is hidden here. -/
def RecursorLaw (g : Nat) (r : Nat → Nat) (S : Nat → Term → Prop)
    (F : Nat → Term → Prop) : Prop :=
  ∀ {κ Γ a i j l} (hz : Γ[i]? = some a)
    (hh : Γ[j]? = some (.arr .ground (.arr a a)))
    (hn : Γ[l]? = some .ground)
    (α : Dict Candidate) (ρ : Env) (env : Nat → Term),
    Fits g r S F α Γ ρ env →
    Comp r S F (Meaning g r S F α a) (.run (.recN i j l) ρ)
      ((compile (Check.recN (g:=g) hz hh hn) κ).computation.term.sub env)

/-- Each source derivation yields a computational and an atomic
private-value specification for the actual compiled term. -/
def Sound {g Γ t a} (d : Check g Γ t a) (κ : List Nat) (r : Nat → Nat)
    (S : Nat → Term → Prop) (F : Nat → Term → Prop)
    (α : Dict Candidate) (ρ : Env) (env : Nat → Term) : Prop :=
  Comp r S F (Meaning g r S F α a) (.run t ρ) ((compile d κ).computation.term.sub env) ∧
  ∀ hv : IsValue t, Pending (Meaning g r S F α a (atomic ρ t))
    (((compile d κ).value hv).term.sub env)

theorem soundValue {Γ t a} (d : Check g Γ t a) (κ : List Nat)
    {α ρ env} (hv : IsValue t)
    (h : Pending (Meaning g r S F α a (atomic ρ t))
      (((compile d κ).value hv).term.sub env)) :
    Sound d κ r S F α ρ env := by
  refine ⟨(compEta (atomicRun hv ρ r) h).congr ?_,fun _ => h⟩
  rw [subShape (valueCompShape d hv) env,etaRawSub]

theorem actualRecursorLaw : RecursorLaw g r S F := by
  intro κ Γ a i j l hz hh hn α ρ env h
  obtain ⟨vz,hz'⟩ := h hz
  obtain ⟨vh,hh'⟩ := h hh
  obtain ⟨vn,n,he,hn'⟩ := h hn
  have hc := recRawComp (r:=r) (S:=S) (F:=F) (R:=Meaning g r S F α a)
    vz hz' vh hh' hn'.rep
  refine (hc.map (fun _ h => Run.recN he h) (fun _ _ h => h)).congr ?_
  change shape ((NativeChurchBuilders.recN (slot i hz) (slot j hh) (slot l hn) (translateKind _ _ _)).term.sub env) = _
  exact (subShape (recTermShape (g:=g) (κ:=κ) (Γ:=trCtx g κ Γ) (a:=translate g κ a)
    (slot i hz) (slot j hh) (slot l hn) (translateKind _ _ _)) env).trans (by rw [recRawSub]; rfl)

def defaultObj : (j : Nat) → Obj Candidate j
  | 0 => numeralCandidate
  | _+1 => fun _ => numeralCandidate

theorem checkSound {Γ t a}
    (d : Check g Γ t a) (κ : List Nat) (α : Dict Candidate)
    (ρ : Env) (env : Nat → Term) (h : Fits g r S F α Γ ρ env) :
    Sound d κ r S F α ρ env := by
  induction d generalizing κ α ρ env with
  | ret e =>
    rename_i Γ i a
    have ⟨hv,hr⟩ := h e
    apply soundValue _ _ (hv:=show IsValue (.ret i) from trivial)
    rw [compile.eq_1]
    exact .introValue hv hr
  | lam d ih =>
    rename_i Γ t a b
    let v := Tm.lam (translateKind g a κ) (compile d κ).computation
    have hh : Pending (Meaning g r S F α (.arr a b) (.clos t ρ)) (v.term.sub env) := by
      apply Pending.introValue (.lam _ _)
      intro x w hw hx
      have hb := (ih κ α (extend x ρ) (extend w env) (h.add hw hx)).1
      exact (hb.map (fun _ h => Run.beta h) (fun _ _ h => h)).prepend
        (lamEnvBeta _ _ _ _ hw r)
    apply soundValue _ _ (hv:=show IsValue (.lam t) from trivial)
    exact hh
  | zero =>
    rename_i Γ
    let v : Tm g κ (trCtx g κ Γ) CN := NativeChurchBuilders.numeral 0
    have hh : Pending (Meaning g r S F α .ground (.num 0)) (v.term.sub env) := by
      have he : v.term.sub env = NativeLongAsk.numeral 0 := by
        rw [numeralBuilderTerm,canonicalNumeralSub]
      rw [he]
      exact .introValue (.gen _ _) ⟨0,rfl,(canonicalNumValue 0).shapeRep⟩
    apply soundValue _ _ (hv:=show IsValue .zero from trivial)
    exact hh
  | succ e =>
    rename_i Γ i
    obtain ⟨hv,n,hd,hr⟩ := h e
    let v := NativeChurchBuilders.succNum (slot (g:=g) (κ:=κ) i e)
    have hn : ShapeNumRep (n+1) (v.term.sub env) := by
      change ShapeNumRep (n+1) ((rawSucc (.var i)).sub env)
      rw [rawSuccSub]
      exact (rawPRShapeRep (.succ : Aperture.Bridge.PR 1)
        (fun _ => env i) (fun _ => n) (fun _ => hr.rep))
    obtain ⟨w,hw,hW⟩ := hn.reduce
    have hc := compEta (r:=r) (S:=S) (F:=F) (R:=Meaning g r S F α .ground)
      (Run.succ hd) (show Pending (Meaning g r S F α .ground (.num (n+1))) (v.term.sub env)
        from ⟨w,hw,hW.value,⟨n+1,rfl,hW⟩⟩)
    refine ⟨hc.congr ?_, fun v => False.elim v⟩
    change shape ((eta v (cnKind _ _)).term.sub env) = _
    rw [subShape (etaShape v _) env,etaRawSub]
  | call f x =>
    obtain ⟨hv,hf⟩ := h f
    obtain ⟨hw,hx⟩ := h x
    exact ⟨(hf _ _ hw hx).map (fun _ h => Run.call h) (fun _ _ e => e),fun v => False.elim v⟩
  | bind d e ih ih' =>
    rename_i Γ m b a c
    let f := Tm.lam (translateKind g a κ) (compile e κ).computation
    have hm := (ih κ α ρ env h).1
    have hb := compBind hm (f:=f.term.sub env) (T:=Meaning g r S F α c)
      (l:=.run (.bind m b) ρ) (fun x v hx hv hr => by
      have h₂ := (ih' κ α (extend x ρ) (extend v env) (h.add hv hr)).1
      exact ⟨_,h₂.prepend (lamEnvBeta _ _ _ _ hv r),fun _ hy => Run.bind hx hy⟩)
    refine ⟨hb.congr ?_,fun v => False.elim v⟩
    change shape ((bind (compile d κ).computation f (translateKind _ _ _) (translateKind _ _ _)).term.sub env) = _
    exact (subShape (bindShape (g:=g) (κ:=κ) (Γ:=trCtx g κ Γ)
      (a:=translate g κ a) (b:=translate g κ c)
      (compile d κ).computation f (translateKind _ _ _) (translateKind _ _ _)) env).trans
       (by rw [bindRawSub])
  | recN hz hh hn => exact ⟨actualRecursorLaw hz hh hn α ρ env h,fun v => False.elim v⟩
  | gen hv d ih =>
    rename_i Γ j t a
    apply soundValue _ _ hv
    by_cases hj : j ≤ g
    · rw [genValLow _ _ _ hj]
      apply Pending.introValue (.gen _ _)
      change (if j≤g then ∀ x : Obj Candidate j, ∀ a', Pending
        (Meaning g r S F (push α j x) a (atomic ρ t))
        (.spec ((Term.gen (levelKind j) ((compile d (j::κ)).value hv).term).sub env) a')
        else _) 
      rw [ite_eq_left hj]
      intro x a'
      exact genPending ((ih (j::κ) (push α j x) ρ env (h.weak j x)).2 hv) _ a'
    · rw [genValHigh _ _ _ hj]
      obtain ⟨v,ev,hv',hR⟩ := (ih κ (push α j (defaultObj j)) ρ env (h.weak j _)).2 hv
      refine ⟨v,ev,hv',?_⟩
      change (if j≤g then _ else ∀ x : Obj Candidate j,
        Meaning g r S F (push α j x) a (atomic ρ t) v)
      rw [ite_eq_right hj]
      intro x
      obtain ⟨w,ew,hw,hW⟩ := (ih κ (push α j x) ρ env (h.weak j x)).2 hv
      have e := silentValueUnique ev ew hv' hw
      exact e.symm ▸ hW
  | spec x hj hv d ih =>
    rename_i Γ t j a
    apply soundValue _ _ hv
    rw [specVal]
    obtain ⟨v,ev,hV,hR⟩ := (ih κ α ρ env h).2 hv
    change (if j≤g then ∀ Y : Obj Candidate j, ∀ a', Pending
      (Meaning g r S F (push α j Y) a (atomic ρ t)) (.spec v a') else _) at hR
    rw [ite_eq_left hj] at hR
    let Y := arg (sem (algebra g r S F) x) α j
    obtain ⟨w,ew,hw,hW⟩ := hR Y (argument g κ j x)
    refine ⟨w,silentTrans (silentSpec ev _) ew,hw,?_⟩
    unfold Meaning
    rw [semInst (algebraStrict g r S F)]
    exact hW

#print axioms actualRecursorLaw
#print axioms checkSound
end NativeQuery.AddressedCPSCheckSound
