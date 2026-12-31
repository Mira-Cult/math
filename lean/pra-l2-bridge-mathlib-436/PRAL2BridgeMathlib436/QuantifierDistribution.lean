import PRAL2BridgeMathlib436.ComputedQuantifierTruth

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

theorem shiftedValid {m : Nat} (p : PR m) (ts : Fin m→Term) (v : Term)
    (h : D T Γ ((formValid p).compile ts)) :
    D T Γ ((formValid (shifted p)).compile (Fin.cases v ts)) := by
  apply withGraphValue p ts _ []
  intro c _ dc
  let E:=Γ++[graph p ts (.var c)]
  have d : D T E ((formValid p).compile ts):=weaken h (fun q h=>List.mem_append_left _ h)
  have dg : D T E (graph (shifted p) (Fin.cases v ts) (.var c)):=(shiftedGraph p ts v (.var c)).mpr dc
  exact (formValidValue (shifted p) (Fin.cases v ts) (.var c) dg).mpr ((formValidValue p ts (.var c) dc).mp d)

theorem quantImpBody {m : Nat} (S tag : Nat) (a b x p q : PR m) :
   quantBody S tag a b x (code2 3 p q)=satCode S (code2 3 (shifted p) (shifted q)) (quantA tag a x) (quantB tag b x) := by
  unfold quantBody shifted
  rw [composeInputCode2]

theorem computedQuantDistribution {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S) (tag : Nat) (ht:tag=5∨tag=6)
    (a b x p q : PR m) (ts : Fin m→Term)
    (vp:D T Γ ((formValid p).compile ts)) (vq:D T Γ ((formValid q).compile ts)) :
    D T Γ ((satCode S (code2 3 (code2 tag x (code2 3 p q)) (code2 3 (code2 tag x p) (code2 tag x q))) a b).compile ts) := by
  have vpq:=modelFormImpValid p q ts vp vq
  have vqp:=modelFormAllValid tag ht x p ts vp
  have vqq:=modelFormAllValid tag ht x q ts vq
  have vqi:=modelFormAllValid tag ht x (code2 3 p q) ts vpq
  apply computedImpIntro h _ _ a b ts vqi (modelFormImpValid _ _ ts vqp vqq)
  apply introImp
  let l : L2.Form := (satCode S (code2 tag x (code2 3 p q)) a b).compile ts
  let G:=Γ++[l]
  have E : ∀ f∈Γ,f∈G := fun f hf=>List.mem_append_left _ hf
  have hG:=h.weaken E
  apply computedImpIntro hG _ _ a b ts (weaken vqp E) (weaken vqq E)
  apply introImp
  let r : L2.Form := (satCode S (code2 tag x p) a b).compile ts
  let J:=G++[r]
  have F : ∀ f∈G,f∈J:=fun f hf=>List.mem_append_left _ hf
  have K : ∀ f∈Γ,f∈J:=fun f hf=>F f (E f hf)
  have hJ:=h.weaken K
  have left : D T J l:=hyp (List.mem_append_left _ (by simp [G,l]))
  have right : D T J r:=hyp (by simp [J,r])
  apply (computedQuantTruth hJ tag ht a b x q ts (weaken vq K)).mpr
  have allLeft := (computedQuantTruth hJ tag ht a b x (code2 3 p q) ts (weaken vpq K)).mp left
  have allRight := (computedQuantTruth hJ tag ht a b x p ts (weaken vp K)).mp right
  apply Relation.allCompileIntroFresh (quantBody S tag a b x q) ts []
  intro v _ _ _
  have aL:=Relation.allCompileElim (quantBody S tag a b x (code2 3 p q)) ts (.var v) allLeft
  rw [quantImpBody] at aL
  have aR:=Relation.allCompileElim (quantBody S tag a b x p) ts (.var v) allRight
  change D T J ((satCode S (shifted q) (quantA tag a x) (quantB tag b x)).compile (Fin.cases (.var v) ts))
  let u : Fin (m+1)→Term := Fin.cases (.var v) ts
  have vp' : D T J ((formValid (shifted p)).compile u) := shiftedValid (T:=T) (Γ:=J) p ts (.var v) (weaken vp K)
  have vq' : D T J ((formValid (shifted q)).compile u) := shiftedValid (T:=T) (Γ:=J) q ts (.var v) (weaken vq K)
  change D T J ((satCode S (shifted p) (quantA tag a x) (quantB tag b x)).compile u) at aR
  exact computedMP hJ (shifted p) (shifted q) (quantA tag a x) (quantB tag b x) u vp' vq' aL aR

#print axioms computedQuantDistribution
end L2Logic.CodedOmega.Literal.L2Transfer
