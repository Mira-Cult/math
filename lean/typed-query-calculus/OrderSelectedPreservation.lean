import OrderGradedInversion
import OrderTraversal
set_option autoImplicit false
namespace NativeLongAsk.OrderGradedTyping
open NativeLongAsk OrderPotential

def ContextTypes (g : Nat) (Δ : List Kind) (Γ : List Ty) : Prop :=
  ∀ (i : Nat) (a : Ty),Γ[i]?=some a→Graded g Δ a .star

/-- The syntax-directed typing head and its trailing legal type
conversion. These local rules are sufficient for selected reduction. -/
inductive HeadTyped (g : Nat) (Δ : List Kind) (Γ : List Ty) : Term→Ty→Prop where
  | var {i a A} : Γ[i]?=some a→Conversion g Δ .star a A→HeadTyped g Δ Γ (.var i) A
  | lam {a b m A} : Graded g Δ a .star→GTyped g Δ (a::Γ) m b→
      Conversion g Δ .star (.arr a b) A→HeadTyped g Δ Γ (.lam a m) A
  | app {f x a b A} : GTyped g Δ Γ f (.arr a b)→GTyped g Δ Γ x a→
      Conversion g Δ .star b A→HeadTyped g Δ Γ (.app f x) A
  | gen {k b m A} : AllowedKind g k→GTyped g (k::Δ) (Γ.map (fun a=>a.ren (·+1))) m b→
      Conversion g Δ .star (.all k b) A→HeadTyped g Δ Γ (.gen k m) A
  | spec {f k b a A} : GTyped g Δ Γ f (.all k b)→Graded g Δ a k→
      Conversion g Δ .star (b.plug a) A→HeadTyped g Δ Γ (.spec f a) A
  | ask {f a A} : GTyped g Δ Γ f (.arr CN a)→Conversion g Δ .star a A→HeadTyped g Δ Γ (.ask f) A

theorem HeadTyped.convert {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {A B : Ty}
    (h : HeadTyped g Δ Γ t A) (c : Conversion g Δ .star A B) : HeadTyped g Δ Γ t B := by
  cases h with
  | var h c' =>exact .var h (.trans c' c)
  | lam h h' c'=>exact .lam h h' (.trans c' c)
  | app h h' c'=>exact .app h h' (.trans c' c)
  | gen h h' c'=>exact .gen h h' (.trans c' c)
  | spec h h' c'=>exact .spec h h' (.trans c' c)
  | ask h c'=>exact .ask h (.trans c' c)

theorem GTyped.head {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {A : Ty}
    (h : GTyped g Δ Γ t A) (hc : ContextOK g Δ) : HeadTyped g Δ Γ t A := by
  induction h with
  | var h ha=>exact .var h (.refl ha)
  | lam ha hm ih=>exact .lam ha hm (.refl (.arr ha (hm.result hc)))
  | app hf hx iff ia=>
    have hk:=hf.result hc
    cases hk with | arr _ hB=>exact .app hf hx (.refl hB)
  | gen hk hm ih=>exact .gen hk hm (.refl (.all hk (hm.result (hc.cons hk))))
  | spec hf ha ih=>
    have hk:=hf.result hc
    cases hk with | all _ hb=>exact .spec hf ha (.refl (gradedPlug hc hb ha))
  | ask hf ih=>
    have hk:=hf.result hc
    cases hk with | arr _ hb=>exact .ask hf (.refl hb)
  | conv hm c ih=>exact (ih hc).convert c

theorem GTyped.termPlug {g : Nat} {Δ : List Kind} {Γ : List Ty} {a b : Ty} {m x : Term}
    (hm : GTyped g Δ (a::Γ) m b) (hx : GTyped g Δ Γ x a) (hΓ : ContextTypes g Δ Γ) :
    GTyped g Δ Γ (m.plug x) b := by
  apply hm.sub
  intro i A h
  cases i with
  | zero=>simp at h;subst A;exact hx
  | succ i=>exact .var h (hΓ _ _ h)

theorem GTyped.typePlug {g : Nat} {Δ : List Kind} {Γ : List Ty} {k : Kind} {a b : Ty} {m : Term}
    (hm : GTyped g (k::Δ) (Γ.map (fun a=>a.ren (·+1))) m b)
    (ha : Graded g Δ a k) (hc : ContextOK g Δ) :
    GTyped g Δ Γ (m.tyPlug a) (b.plug a) := by
  let σ : Nat→Ty := fun | 0=>a | i+1=>.var i
  have hs : ∀ i l,(k::Δ)[i]?=some l→Graded g Δ (σ i) l := by
    intro i l h
    cases i with
    | zero=>simp at h;subst l;exact ha
    | succ i=>exact .var h (hc i l h)
  have q := hm.tySub σ hs
  have eq : (Γ.map (fun a=>a.ren (·+1))).map (fun t=>t.sub σ)=Γ := by
    rw [List.map_map]
    have e : (fun t : Ty=>(t.ren (·+1)).sub σ)=id := funext (fun t=>Ty.plug_lift t a)
    change List.map (fun t=> (t.ren (·+1)).sub σ) Γ=Γ
    rw [e]
    exact List.map_id _
  rw [eq] at q
  exact q

/-- Selected source reduction preserves the original finite kind
grade; the proof uses genuine conversion inversion, not ungraded
type equality. -/
theorem GTyped.selected {g : Nat} {t u : Term} {o : Option Nat} (hs : NativeLongAsk.Selected t o u)
    {Δ : List Kind} {Γ : List Ty} {A : Ty}
    (ht : GTyped g Δ Γ t A) (hc : ContextOK g Δ) (hΓ : ContextTypes g Δ Γ) :
    GTyped g Δ Γ u A := by
  induction hs generalizing A with
  | beta hx =>
    cases ht.head hc with
    | app hf hx' c =>
      cases hf.head hc with
      | lam ha hm cf =>
        obtain ⟨c₁,c₂⟩ := cf.arrInv hc
        exact .conv (.conv (hm.termPlug (.conv hx' (.symm c₁)) hΓ) c₂) c
  | typeBeta k b a =>
    cases ht.head hc with
    | spec hf ha c =>
      cases hf.head hc with
      | gen hk hm cf =>
        obtain ⟨e,cb⟩ := cf.allInv hc
        subst_vars
        exact .conv ((.conv hm cb : GTyped _ _ _ _ _).typePlug ha hc) c
  | reply n hf =>
    cases ht.head hc with
    | ask hf' c=>exact .conv (.app hf' (NativeLongAsk.OrderTraversal.numeralG _ _ _ _)) c
  | appL hs ih =>
    cases ht.head hc with
    | app hf hx c=>exact .conv (.app (ih hf) hx) c
  | appR hf hs ih =>
    cases ht.head hc with
    | app hf hx c=>exact .conv (.app hf (ih hx)) c
  | spec hs ih =>
    cases ht.head hc with
    | spec hf ha c=>exact .conv (.spec (ih hf) ha) c
  | ask hs ih =>
    cases ht.head hc with
    | ask hf c=>exact .conv (.ask (ih hf)) c

#print axioms GTyped.selected
end NativeLongAsk.OrderGradedTyping