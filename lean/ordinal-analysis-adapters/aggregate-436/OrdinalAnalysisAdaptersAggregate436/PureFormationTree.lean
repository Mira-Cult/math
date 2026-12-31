import OrdinalAnalysisAdaptersAggregate436.GradedStage
import OrderSelectedPreservation
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation OrderPotential OrderGradedTyping

theorem contextOKAll {g : Nat} {Δ : List Kind} (hc : ContextOK g Δ) :
    Δ.all (allowed g)=true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hk
  exact (allowedExact _ _).mpr (hc i k (by rw [List.getElem?_eq_getElem hi,e]))

theorem contextTypesAll {g : Nat} {Δ : List Kind} {Γ : List Ty} (hΓ : ContextTypes g Δ Γ) :
    Γ.all (fun t=>infer g Δ t == some .star)=true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
  simp [inferComplete (hΓ i a (by rw [List.getElem?_eq_getElem hi,e]))]

theorem signatureGraded {g : Nat} {Δ : List Kind} {Γ : List Ty} {a : Ty}
    (hc : ContextOK g Δ) (hΓ : ContextTypes g Δ Γ) (ha : Graded g Δ a .star) :
    signatureOK g ⟨Δ,Γ,a⟩=true := by
  simp [signatureOK,contextOKAll hc,contextTypesAll hΓ,inferComplete ha]

theorem contextTypesCons {g : Nat} {Δ : List Kind} {Γ : List Ty} {a : Ty}
    (h : ContextTypes g Δ Γ) (ha : Graded g Δ a .star) :
    ContextTypes g Δ (a::Γ) := by
  intro i b e
  cases i with
  | zero=>simp at e;subst b;exact ha
  | succ i=>exact h _ _ e

theorem contextTypesWeak {g : Nat} {Δ : List Kind} {Γ : List Ty}
    (h : ContextTypes g Δ Γ) (k : Kind) : ContextTypes g (k::Δ) (Γ.map (fun a=>a.ren (·+1))) := by
  intro i a e
  rw [List.getElem?_map] at e
  cases hb : Γ[i]? with
  | none=>simp [hb] at e
  | some b=>simp [hb] at e;subst a;exact (h _ _ hb).weak k

def treeTerm {g : Nat} {s : Signature} (t : Aggregate.Tree (formation g) s) : Term :=
  ((semanticAlgebra g).evaluateTree t).term

def TreeRep (g : Nat) (s : Signature) (t : Term) : Prop :=
  ∃ d : Aggregate.Tree (formation g) s, treeTerm d=t

theorem treeConvEdge {g : Nat} {Δ : List Kind} {Γ : List Ty} {a b : Ty} {t : Term}
    (ha : signatureOK g ⟨Δ,Γ,a⟩=true) (hb : signatureOK g ⟨Δ,Γ,b⟩=true)
    (e : a=b ∨ TyStep a b ∨ TyStep b a) (h : TreeRep g ⟨Δ,Γ,a⟩ t) :
    TreeRep g ⟨Δ,Γ,b⟩ t := by
  obtain ⟨d,hd⟩ := h
  let r : Rule g ⟨Δ,Γ,b⟩ := ⟨.conv a,by
    simp [ruleCheck,ha,hb,premises,localCheck,reductionsExact]
    rcases e with h|h|h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h⟩
  let kids : (i : Fin ((formation g).arity r))→Aggregate.Tree (formation g) ((formation g).premise r i) := fun i=>by
    have e : i=⟨0,by change 0<1; decide⟩ := Fin.ext (by change i.val=0; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val<1 from i.isLt)))
    subst i;exact d
  exact ⟨.node r kids,hd⟩

theorem treeConversion {g : Nat} {Δ : List Kind} {Γ : List Ty} {a b : Ty} {t : Term}
    (c : Conversion g Δ .star a b) (hc : ContextOK g Δ) (hΓ : ContextTypes g Δ Γ) :
    TreeRep g ⟨Δ,Γ,a⟩ t ↔ TreeRep g ⟨Δ,Γ,b⟩ t := by
  induction c with
  | refl=>rfl
  | edge h ha hb =>
    exact ⟨treeConvEdge (signatureGraded hc hΓ ha) (signatureGraded hc hΓ hb) (.inr (.inl h)),
      treeConvEdge (signatureGraded hc hΓ hb) (signatureGraded hc hΓ ha) (.inr (.inr h))⟩
  | symm _ ih=>exact ih.symm
  | trans _ _ ih jh=>exact ih.trans jh

/-- Every pure grade-checked expression is the exact term of a finite
formation tree for the already defined aggregate rules. Conversion
chains are expanded into single legal type-beta formation nodes. -/
theorem pureGradedTree {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (hp : Pure t) (hc : ContextOK g Δ)
    (hΓ : ContextTypes g Δ Γ) : TreeRep g ⟨Δ,Γ,a⟩ t := by
  induction h with
  | @var Δ Γ i a h ha =>
    let r : Rule g ⟨Δ,Γ,a⟩ := ⟨.var i,by simp [ruleCheck,signatureGraded hc hΓ ha,premises,localCheck,h]⟩
    exact ⟨.node r (fun i=>Fin.elim0 i),rfl⟩
  | @lam Δ Γ a b m ha hm ih =>
    cases hp with
    | lam hp =>
      have hΓ' := contextTypesCons hΓ ha
      obtain ⟨d,hd⟩ := ih hp hc hΓ'
      let r : Rule g ⟨Δ,Γ,.arr a b⟩ := ⟨.lam a b,by
        simp [ruleCheck,premises,localCheck,signatureGraded hc hΓ (.arr ha (hm.result hc)),
          signatureGraded hc hΓ' (hm.result hc),inferComplete ha]⟩
      let kids : (i : Fin ((formation g).arity r))→Aggregate.Tree (formation g) ((formation g).premise r i) := fun i=>by
        have e : i=⟨0,by change 0<1; decide⟩ := Fin.ext (by change i.val=0; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val<1 from i.isLt)))
        subst i;exact d
      refine ⟨.node r kids,?_⟩
      change Term.lam a (treeTerm d)=_
      rw [hd]
  | @app Δ Γ f x a b hf hx iff ia =>
    cases hp with
    | app hp hq =>
      obtain ⟨d,hd⟩ := iff hp hc hΓ
      obtain ⟨e,he⟩ := ia hq hc hΓ
      have ha:=hx.result hc
      have hb:= GTyped.result (.app hf hx) hc
      let r : Rule g ⟨Δ,Γ,b⟩ := ⟨.app a,by
        simp [ruleCheck,premises,localCheck,signatureGraded hc hΓ hb,
          signatureGraded hc hΓ (hf.result hc),signatureGraded hc hΓ ha,inferComplete ha]⟩
      let kids : (i : Fin ((formation g).arity r))→Aggregate.Tree (formation g) ((formation g).premise r i) :=
        fun i=>Fin.cases d (fun j=>by
          have hj : j=⟨0,by change 0<1; decide⟩ := Fin.ext (by change j.val=0; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show j.val<1 from j.isLt)))
          subst j;exact e) i
      refine ⟨.node r kids,?_⟩
      change Term.app (treeTerm d) (treeTerm e)=_
      rw [hd,he]
  | @gen Δ Γ k b m hk hm ih =>
    cases hp with
    | gen hp =>
      have hc' := hc.cons hk
      have hΓ' := contextTypesWeak hΓ k
      obtain ⟨d,hd⟩ := ih hp hc' hΓ'
      let r : Rule g ⟨Δ,Γ,.all k b⟩ := ⟨.gen k b,by
        simp [ruleCheck,premises,localCheck,signatureGraded hc hΓ (.all hk (hm.result hc')),
          signatureGraded hc' hΓ' (hm.result hc')]⟩
      let kids : (i : Fin ((formation g).arity r))→Aggregate.Tree (formation g) ((formation g).premise r i) := fun i=>by
        have e : i=⟨0,by change 0<1; decide⟩ := Fin.ext (by change i.val=0; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val<1 from i.isLt)))
        subst i;exact d
      refine ⟨.node r kids,?_⟩
      change Term.gen k (treeTerm d)=_
      rw [hd]
  | @spec Δ Γ f k b a hf ha ih =>
    cases hp with
    | spec hp =>
      obtain ⟨d,hd⟩ := ih hp hc hΓ
      let r : Rule g ⟨Δ,Γ,b.plug a⟩ := ⟨.spec k b a,by
        simp [ruleCheck,premises,localCheck,signatureGraded hc hΓ (GTyped.result (.spec hf ha) hc),
          signatureGraded hc hΓ (hf.result hc),inferComplete ha]⟩
      let kids : (i : Fin ((formation g).arity r))→Aggregate.Tree (formation g) ((formation g).premise r i) := fun i=>by
        have e : i=⟨0,by change 0<1; decide⟩ := Fin.ext (by change i.val=0; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val<1 from i.isLt)))
        subst i;exact d
      refine ⟨.node r kids,?_⟩
      change Term.spec (treeTerm d) a=_
      rw [hd]
  | ask hf ih=>cases hp
  | conv hm c ih=>exact (treeConversion c hc hΓ).mp (ih hp hc hΓ)

#print axioms pureGradedTree
end NativeLongAsk.OrderSemantic