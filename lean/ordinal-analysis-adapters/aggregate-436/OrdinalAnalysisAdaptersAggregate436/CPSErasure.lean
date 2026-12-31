import OrderCPSShape
import OrdinalAnalysisAdaptersAggregate436.CPSAskRuntime
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderCPS

theorem TermMatch.ofShape {t u : Term} (h : shape t=shape u) : TermMatch id t u := by
  induction t generalizing u with
  | var i =>
    cases u <;> simp [shape] at h
    subst_vars
    exact .var _
  | lam a b ih =>
    cases u <;> simp [shape] at h
    apply TermMatch.lam
    have eq : upRen id=id := by funext i; cases i <;> rfl
    rw [eq]
    exact ih h
  | app f x iff ix =>
    cases u <;> simp [shape] at h
    exact .app (iff h.1) (ix h.2)
  | gen k b ih =>
    cases u <;> simp [shape] at h
    exact .gen (ih h)
  | spec f a ih =>
    cases u <;> simp [shape] at h
    exact .spec (ih h)
  | ask f ih =>
    cases u <;> simp [shape] at h
    exact .ask (ih h)

def quoteShape : Shape → Term
  | .var i => .var i
  | .lam b => .lam (.var 0) (quoteShape b)
  | .app f x => .app (quoteShape f) (quoteShape x)
  | .gen b => .gen .star (quoteShape b)
  | .spec f => .spec (quoteShape f) (.var 0)
  | .ask f => .ask (quoteShape f)

theorem shapeQuote (s : Shape) : shape (quoteShape s)=s := by
  induction s <;> simp_all [shape,quoteShape]

theorem Compiles.sameErasure {R A : Ty} {t p : Term} (h : Compiles R (.var 1) (.var 2) (.var 5) A t p)
    {e : List Value} {v : Value} (he : Eval p e v) :
    ∃ u, Eval (quoteShape (compileShape 1 2 5 (shape t))) e u ∧ RenVal v u := by
  have hs := h.shapeExact (o:=1) (p:=2) (s:=5) rfl rfl rfl
  have hm : TermMatch id p (quoteShape (compileShape 1 2 5 (shape t))) :=
    .ofShape (hs.trans (shapeQuote _).symm)
  exact he.forward (.eval hm (EnvMatch.refl _))

theorem Compiles.sameErasureMeaning {R A : Ty} {t p : Term}
    (h : Compiles R (.var 1) (.var 2) (.var 5) A t p)
    {e : List Value} {v : Value} {O : OrdinalAnalysis.RelationalOrder.{0}}
    (he : Eval p e v) (hm : Meaning v O) :
    ∃ u, Eval (quoteShape (compileShape 1 2 5 (shape t))) e u ∧ Meaning u O ∧
      (∀ a, Admits v a ↔ Admits u a) := by
  obtain ⟨u,hu,hr⟩ := Compiles.sameErasure h he
  exact ⟨u,hu,hm.forward hr,fun a=>⟨fun h=>h.forward hr,fun h=>h.backward hr⟩⟩

#print axioms TermMatch.ofShape
#print axioms Compiles.sameErasureMeaning
end NativeLongAsk.OrderSemantic