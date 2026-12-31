import PRAL2BridgeMathlib436.LiteralGuardTransport

/-! The compositional truth rules operate on arbitrary computed
formula/assignment codes, without a syntactic named-canonical code
restriction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem withGraphValues {m k : Nat} (gs : Fin k→PR m) (ts : Fin m→Term) (goal : L2.Form)
    (branch : ∀ Δ (zs : Fin k→Term), (∀ q∈Γ,q∈Δ) → (∀ i,D T Δ (graph (gs i) ts (zs i))) → D T Δ goal) :
    D T Γ goal := by
  let f:=(PR.zero : PR k)
  apply withGraphValue (.comp f gs) ts goal []
  intro y _ d
  apply withComposition f gs ts (.var y) d goal []
  intro lo zs _ _ ds _
  exact branch _ zs (fun q h=>List.mem_append_left _ (List.mem_append_left _ h)) ds

theorem InstanceRules.weaken {Δ : List L2.Form} {R S : Nat} (h : InstanceRules T Γ R S)
    (ext : ∀ q∈Γ,q∈Δ) : InstanceRules T Δ R S where
  eq ts := L2Logic.ACA0.Context.weaken (h.eq ts) ext
  lt ts := L2Logic.ACA0.Context.weaken (h.lt ts) ext
  mem ts := L2Logic.ACA0.Context.weaken (h.mem ts) ext
  imp ts := L2Logic.ACA0.Context.weaken (h.imp ts) ext
  neg ts := L2Logic.ACA0.Context.weaken (h.neg ts) ext
  all0 ts := L2Logic.ACA0.Context.weaken (h.all0 ts) ext
  all1 ts := L2Logic.ACA0.Context.weaken (h.all1 ts) ext

private theorem composeInputConst {m k : Nat} (c : Nat) (gs : Fin k→PR m) :
    composeInputs (constant c) gs=constant c := by
  induction c with
  | zero=>rfl
  | succ c ih=>simp [constant,inc,composeInputOne,ih]

theorem composeInputCode2 {m k : Nat} (c : Nat) (p q : PR k) (gs : Fin k→PR m) :
    composeInputs (code2 c p q) gs=code2 c (composeInputs p gs) (composeInputs q gs) := by
  simp only [code2,composeInputPair,composeInputConst]

private theorem validAtProj {k : Nat} (i : Fin k) (zs : Fin k→Term) :
    D T Γ ((formValid (.proj i : PR k)).compile zs) ↔
      D T Γ ((formValid (.proj 0 : PR 1)).compile (fun _=>zs i)) :=
  formValidValue (.proj i) zs (zs i) (eqRefl _)

theorem computedMP {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (p q a b : PR m) (ts : Fin m→Term)
    (vp : D T Γ ((formValid p).compile ts)) (vq : D T Γ ((formValid q).compile ts))
    (d : D T Γ ((satCode S (code2 3 p q) a b).compile ts))
    (e : D T Γ ((satCode S p a b).compile ts)) : D T Γ ((satCode S q a b).compile ts) := by
  let gs : Fin 4→PR m:=Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases q Fin.elim0)))
  apply withGraphValues gs ts _
  intro Δ zs ext ds
  let av:=zs 0
  let bv:=zs 1
  let pv:=zs 2
  let qv:=zs 3
  have va : D T Δ (graph a ts av):=ds 0
  have vb : D T Δ (graph b ts bv):=ds 1
  have pval : D T Δ (graph p ts pv):=ds 2
  have qval : D T Δ (graph q ts qv):=ds 3
  apply withGraphValue (code2 3 p q) ts _ []
  intro c _ cd
  let Φ:=Δ++[graph (code2 3 p q) ts (.var c)]
  have ext' : ∀ f∈Δ,f∈Φ:=fun f hf=>List.mem_append_left _ hf
  have E : ∀ f∈Γ,f∈Φ:=fun f hf=>ext' f (ext f hf)
  have va':=weaken va ext'
  have vb':=weaken vb ext'
  have pv':=weaken pval ext'
  have qv':=weaken qval ext'
  let v:=terms4 av bv pv qv
  have vg : v=zs := by
    funext i
    refine Fin.cases rfl (fun j=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.cases rfl (fun w=>Fin.elim0 w) z) l) j) i
  have cc : composeInputs (code2 3 (.proj 2 : PR 4) (.proj 3)) gs=code2 3 p q:=by
    rw [composeInputCode2]; rfl
  have code : D T Φ (graph (code2 3 (.proj 2 : PR 4) (.proj 3)) v (.var c)) := by
    rw [vg]
    apply (graphComposeInputs (code2 3 (.proj 2 : PR 4) (.proj 3)) gs ts zs (.var c)
      (fun i=>weaken (ds i) ext')).mp
    rw [cc]; exact cd
  have validP : D T Φ ((formValid (.proj 2 : PR 4)).compile v) :=
    (validAtProj 2 v).mpr ((formValidValue p ts pv pv').mp (weaken vp E))
  have validQ : D T Φ ((formValid (.proj 3 : PR 4)).compile v) :=
    (validAtProj 3 v).mpr ((formValidValue q ts qv qv').mp (weaken vq E))
  have im := (satValue S (code2 3 p q) a b ts (.var c) av bv cd va' vb').mp (weaken d E)
  have an := (satValue S p a b ts pv av bv pv' va' vb').mp (weaken e E)
  have res :=rawMP (h.weaken E) av bv pv qv (.var c) validP validQ code im an
  exact (satValue S q a b ts qv av bv qv' va' vb').mpr res

theorem computedImpIntro {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (p q a b : PR m) (ts : Fin m→Term)
    (vp : D T Γ ((formValid p).compile ts)) (vq : D T Γ ((formValid q).compile ts))
    (d : D T Γ (.imp ((satCode S p a b).compile ts) ((satCode S q a b).compile ts))) :
    D T Γ ((satCode S (code2 3 p q) a b).compile ts) := by
  let gs : Fin 4→PR m:=Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases q Fin.elim0)))
  apply withGraphValues gs ts _
  intro Δ zs ext ds
  let av:=zs 0
  let bv:=zs 1
  let pv:=zs 2
  let qv:=zs 3
  have va : D T Δ (graph a ts av):=ds 0
  have vb : D T Δ (graph b ts bv):=ds 1
  have pval : D T Δ (graph p ts pv):=ds 2
  have qval : D T Δ (graph q ts qv):=ds 3
  apply withGraphValue (code2 3 p q) ts _ []
  intro c _ cd
  let Φ:=Δ++[graph (code2 3 p q) ts (.var c)]
  have ext' : ∀ f∈Δ,f∈Φ:=fun f hf=>List.mem_append_left _ hf
  have E : ∀ f∈Γ,f∈Φ:=fun f hf=>ext' f (ext f hf)
  have va':=weaken va ext'
  have vb':=weaken vb ext'
  have pv':=weaken pval ext'
  have qv':=weaken qval ext'
  let v:=terms4 av bv pv qv
  have vg : v=zs := by
    funext i
    refine Fin.cases rfl (fun j=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.cases rfl (fun w=>Fin.elim0 w) z) l) j) i
  have cc : composeInputs (code2 3 (.proj 2 : PR 4) (.proj 3)) gs=code2 3 p q:=by
    rw [composeInputCode2]; rfl
  have code : D T Φ (graph (code2 3 (.proj 2 : PR 4) (.proj 3)) v (.var c)) := by
    rw [vg]
    apply (graphComposeInputs (code2 3 (.proj 2 : PR 4) (.proj 3)) gs ts zs (.var c)
      (fun i=>weaken (ds i) ext')).mp
    rw [cc]; exact cd
  have validP : D T Φ ((formValid (.proj 2 : PR 4)).compile v) :=
    (validAtProj 2 v).mpr ((formValidValue p ts pv pv').mp (weaken vp E))
  have validQ : D T Φ ((formValid (.proj 3 : PR 4)).compile v) :=
    (validAtProj 3 v).mpr ((formValidValue q ts qv qv').mp (weaken vq E))
  have rule : D T Φ (.imp (satAt S pv av bv) (satAt S qv av bv)) := by
    apply introImp
    let Ψ:=Φ++[satAt S pv av bv]
    have W : ∀ f∈Φ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
    have vA:=weaken va' W
    have vB:=weaken vb' W
    have vP:=weaken pv' W
    have vQ:=weaken qv' W
    have dp : D T Ψ (satAt S pv av bv):=hyp (by simp [Ψ])
    have ant := (satValue S p a b ts pv av bv vP vA vB).mpr dp
    have res := mp (weaken d (fun f hf=>W f (E f hf))) ant
    exact (satValue S q a b ts qv av bv vQ vA vB).mp res
  have res :=rawImpIntro (h.weaken E) av bv pv qv (.var c) validP validQ code rule
  exact (satValue S (code2 3 p q) a b ts (.var c) av bv cd va' vb').mpr res

theorem computedK1 {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (p q a b : PR m) (ts : Fin m→Term)
    (vp : D T Γ ((formValid p).compile ts)) (vq : D T Γ ((formValid q).compile ts)) :
    D T Γ ((satCode S (code2 3 p (code2 3 q p)) a b).compile ts) := by
  have vqp := modelFormImpValid q p ts vq vp
  apply computedImpIntro h p (code2 3 q p) a b ts vp vqp
  apply introImp
  let Δ:=Γ++[(satCode S p a b).compile ts]
  have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  apply computedImpIntro (h.weaken ext) q p a b ts (weaken vq ext) (weaken vp ext)
  exact (under T Δ).mp ((under T Δ).k1 _ _) (hyp (by simp [Δ]))

theorem composeInputCode1 {m k : Nat} (c : Nat) (p : PR k) (gs : Fin k→PR m) :
    composeInputs (code1 c p) gs=code1 c (composeInputs p gs) := by
  simp only [code1,composeInputPair,composeInputConst]

theorem computedNeg {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (p a b : PR m) (ts : Fin m→Term) (vp : D T Γ ((formValid p).compile ts)) :
    D T Γ ((satCode S (code1 4 p) a b).compile ts) ↔
      D T Γ (.neg ((satCode S p a b).compile ts)) := by
  let neg:=((satCode S (code1 4 p) a b).compile ts)
  let pos:=((satCode S p a b).compile ts)
  let gs : Fin 3→PR m:=Fin.cases a (Fin.cases b (Fin.cases p Fin.elim0))
  have branch {Δ : List L2.Form} (ext : ∀ f∈Γ,f∈Δ) (zs : Fin 3→Term)
      (ds : ∀ i,D T Δ (graph (gs i) ts (zs i))) (c : Nat) :
      D T (Δ++[graph (code1 4 p) ts (.var c)]) neg ↔
        D T (Δ++[graph (code1 4 p) ts (.var c)]) (.neg pos) := by
    let Φ:=Δ++[graph (code1 4 p) ts (.var c)]
    let av:=zs 0
    let bv:=zs 1
    let pv:=zs 2
    let v:=terms3 av bv pv
    have vg : v=zs:=by funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.cases rfl (fun w=>Fin.elim0 w) z) j) i
    have ext' : ∀ f∈Δ,f∈Φ:=fun f hf=>List.mem_append_left _ hf
    have E : ∀ f∈Γ,f∈Φ:=fun f hf=>ext' f (ext f hf)
    have va : D T Φ (graph a ts av):=weaken (ds 0) ext'
    have vb : D T Φ (graph b ts bv):=weaken (ds 1) ext'
    have pv' : D T Φ (graph p ts pv):=weaken (ds 2) ext'
    have cd : D T Φ (graph (code1 4 p) ts (.var c)):=hyp (by simp [Φ])
    have code : D T Φ (graph (code1 4 (.proj 2 : PR 3)) v (.var c)) := by
      rw [vg]
      apply (graphComposeInputs (code1 4 (.proj 2 : PR 3)) gs ts zs (.var c) (fun i=>weaken (ds i) ext')).mp
      rw [composeInputCode1]
      exact cd
    have valid : D T Φ ((formValid (.proj 2 : PR 3)).compile v) :=
      (validAtProj 2 v).mpr ((formValidValue p ts pv pv').mp (weaken vp E))
    constructor
    · intro d
      have im := (satValue S (code1 4 p) a b ts (.var c) av bv cd va vb).mp d
      let Ψ:=Φ++[pos]
      have W : ∀ f∈Φ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
      have ant : D T Ψ pos:=hyp (by simp [Ψ])
      have pv'' :=weaken pv' W
      have dp := (satValue S p a b ts pv av bv pv'' (weaken va W) (weaken vb W)).mp ant
      have bot:=rawNegationE ((h.weaken E).weaken W) av bv pv (.var c) (weaken valid W) (weaken code W) (weaken im W) dp
      have imp := introImp bot
      let H:=under T Φ
      exact H.mp (H.contrapos imp) (H.mp (H.dni (.eq .zero .zero)) (eqRefl _))
    · intro d
      let Ψ:=Φ++[satAt S pv av bv]
      have W : ∀ f∈Φ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
      have hp : D T Ψ (satAt S pv av bv):=hyp (by simp [Ψ])
      have ant := (satValue S p a b ts pv av bv (weaken pv' W) (weaken va W) (weaken vb W)).mpr hp
      have rule : D T Φ (.imp (satAt S pv av bv) pos):=introImp ant
      have rneg := mp ((under T Φ).contrapos rule) d
      have ng := rawNegIntro (h.weaken E) av bv pv (.var c) valid code rneg
      exact (satValue S (code1 4 p) a b ts (.var c) av bv cd va vb).mpr ng
  constructor
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code1 4 p) ts _ []
    intro c _ _
    exact (branch ext zs ds c).mp (weaken d (fun f hf=>List.mem_append_left _ (ext f hf)))
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code1 4 p) ts _ []
    intro c _ _
    exact (branch ext zs ds c).mpr (weaken d (fun f hf=>List.mem_append_left _ (ext f hf)))

theorem computedK2 {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (p q r a b : PR m) (ts : Fin m→Term)
    (vp : D T Γ ((formValid p).compile ts)) (vq : D T Γ ((formValid q).compile ts))
    (vr : D T Γ ((formValid r).compile ts)) :
    D T Γ ((satCode S (code2 3 (code2 3 p (code2 3 q r)) (code2 3 (code2 3 p q) (code2 3 p r))) a b).compile ts) := by
  let qr:=code2 3 q r
  let pq:=code2 3 p q
  let pr:=code2 3 p r
  let pqr:=code2 3 p qr
  let pqp:=code2 3 pq pr
  have vqr:=modelFormImpValid q r ts vq vr
  have vpq:=modelFormImpValid p q ts vp vq
  have vpr:=modelFormImpValid p r ts vp vr
  have vpqr:=modelFormImpValid p qr ts vp vqr
  have vpqp:=modelFormImpValid pq pr ts vpq vpr
  apply computedImpIntro h pqr pqp a b ts vpqr vpqp
  apply introImp
  let Δ:=Γ++[(satCode S pqr a b).compile ts]
  have E : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  apply computedImpIntro (h.weaken E) pq pr a b ts (weaken vpq E) (weaken vpr E)
  apply introImp
  let Φ:=Δ++[(satCode S pq a b).compile ts]
  have E' : ∀ f∈Δ,f∈Φ:=fun f hf=>List.mem_append_left _ hf
  have ext : ∀ f∈Γ,f∈Φ:=fun f hf=>E' f (E f hf)
  apply computedImpIntro (h.weaken ext) p r a b ts (weaken vp ext) (weaken vr ext)
  apply introImp
  let Ψ:=Φ++[(satCode S p a b).compile ts]
  have W : ∀ f∈Φ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have ext0 : ∀ f∈Γ,f∈Ψ:=fun f hf=>W f (ext f hf)
  let H:=h.weaken ext0
  have d1 : D T Ψ ((satCode S pqr a b).compile ts):=hyp (by simp [Ψ,Φ,Δ])
  have d2 : D T Ψ ((satCode S pq a b).compile ts):=hyp (by simp [Ψ,Φ])
  have dp : D T Ψ ((satCode S p a b).compile ts):=hyp (by simp [Ψ])
  have dqr:=computedMP H p qr a b ts (weaken vp ext0) (weaken vqr ext0) d1 dp
  have dq:=computedMP H p q a b ts (weaken vp ext0) (weaken vq ext0) d2 dp
  exact computedMP H q r a b ts (weaken vq ext0) (weaken vr ext0) dqr dq

theorem computedK3 {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (p q a b : PR m) (ts : Fin m→Term)
    (vp : D T Γ ((formValid p).compile ts)) (vq : D T Γ ((formValid q).compile ts)) :
    D T Γ ((satCode S (code2 3 (code2 3 (code1 4 q) (code1 4 p)) (code2 3 p q)) a b).compile ts) := by
  let np:=code1 4 p
  let nq:=code1 4 q
  let nqp:=code2 3 nq np
  let pq:=code2 3 p q
  have vnp:=modelFormNegValid p ts vp
  have vnq:=modelFormNegValid q ts vq
  have vnqp:=modelFormImpValid nq np ts vnq vnp
  have vpq:=modelFormImpValid p q ts vp vq
  apply computedImpIntro h nqp pq a b ts vnqp vpq
  apply introImp
  let Δ:=Γ++[(satCode S nqp a b).compile ts]
  have E : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have negRule : D T Δ (.imp (.neg ((satCode S q a b).compile ts)) (.neg ((satCode S p a b).compile ts))) := by
    apply introImp
    let Φ:=Δ++[.neg ((satCode S q a b).compile ts)]
    have ext : ∀ f∈Γ,f∈Φ:=fun f hf=>List.mem_append_left _ (E f hf)
    let H:=h.weaken ext
    have nqtruth := (computedNeg H q a b ts (weaken vq ext)).mpr (hyp (by simp [Φ]))
    have imptruth : D T Φ ((satCode S nqp a b).compile ts):=hyp (by simp [Φ,Δ])
    have nptruth := computedMP H nq np a b ts (weaken vnq ext) (weaken vnp ext) imptruth nqtruth
    exact (computedNeg H p a b ts (weaken vp ext)).mp nptruth
  have posRule := mp ((under T Δ).k3 _ _) negRule
  exact computedImpIntro (h.weaken E) p q a b ts (weaken vp E) (weaken vq E) posRule

#print axioms computedNeg
#print axioms computedK2
#print axioms computedK3
#print axioms computedImpIntro
#print axioms computedK1
#print axioms computedMP
end L2Logic.Arithmetized
