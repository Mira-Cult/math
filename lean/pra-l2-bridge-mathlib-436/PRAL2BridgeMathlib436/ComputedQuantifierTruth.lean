import PRAL2BridgeMathlib436.LiteralArithmeticRows

/-! Actual numeric and set-index universal quantifier truth for arbitrary
computed formula and assignment codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open LogicCommon.Hilbert
local notation "pair" => Aperture.Code.pair
local notation "push" => L2Logic.Arithmetized.push
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def shifted {m : Nat} (p : PR m) : PR (m+1) := composeInputs p (fun i=>.proj i.succ)
def quantA {m : Nat} (tag : Nat) (a x : PR m) : PR (m+1) :=
  if tag=5 then push (shifted x) (.proj 0) (shifted a) else shifted a
def quantB {m : Nat} (tag : Nat) (b x : PR m) : PR (m+1) :=
  if tag=6 then push (shifted x) (.proj 0) (shifted b) else shifted b
def quantBody {m : Nat} (S tag : Nat) (a b x p : PR m) : Relation (m+1) :=
  satCode S (shifted p) (quantA tag a x) (quantB tag b x)

theorem shiftedGraph {m : Nat} (p : PR m) (ts : Fin m→Term) (v out : Term) :
    D T Γ (graph (shifted p) (Fin.cases v ts) out) ↔ D T Γ (graph p ts out) := by
  apply graphComposeInputs p (fun i=>.proj i.succ) (Fin.cases v ts) ts out
  intro i
  exact eqRefl _

def quantPayload (tag : Nat) : PR 5 :=
  pair (.proj 4) (pair
    (if tag=5 then push (.proj 3) (.proj 0) (.proj 1) else .proj 1)
    (if tag=6 then push (.proj 3) (.proj 0) (.proj 2) else .proj 2))

def quantInputs {m : Nat} (a b x p : PR m) : Fin 5→PR (m+1) :=
  Fin.cases (.proj 0) (Fin.cases (shifted a) (Fin.cases (shifted b) (Fin.cases (shifted x) (Fin.cases (shifted p) Fin.elim0))))

theorem quantPayloadCompose {m : Nat} (tag : Nat) (a b x p : PR m) :
    composeInputs (quantPayload tag) (quantInputs a b x p)=pair (shifted p) (pair (quantA tag a x) (quantB tag b x)) := by
  unfold quantPayload quantA quantB
  by_cases h5:tag=5 <;> by_cases h6:tag=6 <;> simp [h5,h6,L2Logic.Arithmetized.push,inc,composeInputPair,composeInputOne,composeInputs,quantInputs] <;> rfl

theorem quantBodyValue {m : Nat} (S tag : Nat) (a b x p : PR m) (ts : Fin m→Term)
    (av bv xv pv v : Term) (da:D T Γ (graph a ts av)) (db:D T Γ (graph b ts bv))
    (dx:D T Γ (graph x ts xv)) (dp:D T Γ (graph p ts pv)) :
    D T Γ ((quantBody S tag a b x p).compile (Fin.cases v ts)) ↔
    D T Γ ((Relation.mem S (quantPayload tag)).compile (Fin.cases v (terms4 av bv xv pv))) := by
  unfold quantBody satCode
  rw [←quantPayloadCompose]
  apply Relation.memComposeInputs
  intro i
  refine Fin.cases (eqRefl _) (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.cases ?_ (fun w=>Fin.elim0 w) z) l) k) j) i
  · exact (shiftedGraph a ts v av).mpr da
  · exact (shiftedGraph b ts v bv).mpr db
  · exact (shiftedGraph x ts v xv).mpr dx
  · exact (shiftedGraph p ts v pv).mpr dp

theorem computedQuantTruth {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S) (tag : Nat) (ht:tag=5∨tag=6)
    (a b x p : PR m) (ts : Fin m→Term) (vp : D T Γ ((formValid p).compile ts)) :
    D T Γ ((satCode S (code2 tag x p) a b).compile ts) ↔ D T Γ ((Relation.all (quantBody S tag a b x p)).compile ts) := by
  let gs : Fin 4→PR m:=Fin.cases a (Fin.cases b (Fin.cases x (Fin.cases p Fin.elim0)))
  have branch {Δ : List L2.Form} (ext : ∀ f∈Γ,f∈Δ) (zs : Fin 4→Term)
      (ds : ∀ i,D T Δ (graph (gs i) ts (zs i))) (c : Nat)
      (dc : D T (Δ++[graph (code2 tag x p) ts (.var c)]) (graph (code2 tag x p) ts (.var c))) :
      D T (Δ++[graph (code2 tag x p) ts (.var c)]) ((satCode S (code2 tag x p) a b).compile ts) ↔
      D T (Δ++[graph (code2 tag x p) ts (.var c)]) ((Relation.all (quantBody S tag a b x p)).compile ts) := by
    let E:=Δ++[graph (code2 tag x p) ts (.var c)]
    have ext' : ∀ q∈Δ,q∈E:=fun q h=>List.mem_append_left _ h
    let av:=zs 0;let bv:=zs 1;let xv:=zs 2;let pv:=zs 3
    have da : D T E (graph a ts av):=weaken (ds 0) ext'
    have db : D T E (graph b ts bv):=weaken (ds 1) ext'
    have dx : D T E (graph x ts xv):=weaken (ds 2) ext'
    have dp : D T E (graph p ts pv):=weaken (ds 3) ext'
    let raw:=terms4 av bv xv pv
    have valid : D T E ((formValid (.proj 3 : PR 4)).compile raw) :=
      (formValidValue (.proj 3) raw pv (eqRefl _)).mpr ((formValidValue p ts pv dp).mp (weaken vp (fun q h=>ext' _ (ext _ h))))
    have code : D T E (graph (code2 tag (.proj 2 : PR 4) (.proj 3)) raw (.var c)):=
      (tagPairValue tag x p ts xv pv (.var c) av bv dx dp).mp dc
    let h':=h.weaken (fun q h=>ext' _ (ext _ h))
    have sat := satValue S (code2 tag x p) a b ts (.var c) av bv dc da db
    constructor
    · intro d
      have sd:=sat.mp d
      apply Relation.allCompileIntroFresh (quantBody S tag a b x p) ts []
      intro v _ _ _
      apply (quantBodyValue S tag a b x p ts av bv xv pv (.var v) da db dx dp).mpr
      rcases ht with rfl|rfl
      · exact rawAll0Elim h' av bv xv pv (.var c) (.var v) valid code sd
      · exact rawAll1Elim h' av bv xv pv (.var c) (.var v) valid code sd
    · intro d
      apply sat.mpr
      rcases ht with rfl|rfl
      · apply rawAll0Intro h' av bv xv pv (.var c) valid code
        intro v _
        exact (quantBodyValue S 5 a b x p ts av bv xv pv (.var v) da db dx dp).mp
          (Relation.allCompileElim (quantBody S 5 a b x p) ts (.var v) d)
      · apply rawAll1Intro h' av bv xv pv (.var c) valid code
        intro v _
        exact (quantBodyValue S 6 a b x p ts av bv xv pv (.var v) da db dx dp).mp
          (Relation.allCompileElim (quantBody S 6 a b x p) ts (.var v) d)
  constructor
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code2 tag x p) ts _ []
    intro c _ dc
    exact (branch ext zs ds c dc).mp (weaken d (fun f h=>List.mem_append_left _ (ext _ h)))
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code2 tag x p) ts _ []
    intro c _ dc
    exact (branch ext zs ds c dc).mpr (weaken d (fun f h=>List.mem_append_left _ (ext _ h)))

#print axioms computedQuantTruth
end L2Logic.CodedOmega.Literal.L2Transfer
