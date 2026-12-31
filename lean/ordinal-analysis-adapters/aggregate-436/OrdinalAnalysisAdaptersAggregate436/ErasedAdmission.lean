import OrdinalAnalysisAdaptersAggregate436.ErasedRuntime
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure

theorem lookupQuoteErase (e : List Value) (i : Nat) :
    (quoteEnv (eraseEnv e))[i]?=e[i]?.map (quoteVal∘eraseVal) := by
  rw [lookupQuoteEnv,lookupEraseEnv,Option.map_map]

mutual
theorem quoteEraseRen (v : Value) : RenVal v (quoteVal (eraseVal v)) := by
  cases v with
  | closure b e =>
    change RenVal (.closure b e) (.closure (quoteShape (shape b)) (quoteEnv (eraseEnv e)))
    apply RenVal.closure (r:=id) (fun i=>((e[i]?).map (quoteVal∘eraseVal)).getD .zero)
    · have h : upRen id=id := by funext i; cases i <;> rfl
      rw [h]
      exact TermMatch.ofShape (shapeQuote _).symm
    · intro i
      rw [id_eq,lookupQuoteErase]
      cases e[i]? <;> simp
    · intro i w hw
      rw [id_eq,lookupQuoteErase,hw]
      rfl
    · intro i w hw
      rw [hw]
      exact quoteEraseEnvRen e i w hw
  | poly b e =>
    change RenVal (.poly b e) (.poly (quoteShape (shape b)) (quoteEnv (eraseEnv e)))
    apply RenVal.poly (r:=id) (fun i=>((e[i]?).map (quoteVal∘eraseVal)).getD .zero)
    · exact TermMatch.ofShape (shapeQuote _).symm
    · intro i
      rw [id_eq,lookupQuoteErase]
      cases e[i]? <;> simp
    · intro i w hw
      rw [id_eq,lookupQuoteErase,hw]
      rfl
    · intro i w hw
      rw [hw]
      exact quoteEraseEnvRen e i w hw
  | plusLeft a=>exact .plusLeft (quoteEraseRen a)
  | timesLeft a=>exact .timesLeft (quoteEraseRen a)
  | add a b=>exact .add (quoteEraseRen a) (quoteEraseRen b)
  | product a b=>exact .product (quoteEraseRen a) (quoteEraseRen b)
  | exp a=>exact .exp (quoteEraseRen a)
  | indexed f=>exact .indexed (quoteEraseRen f)
  | _=>exact .refl _
theorem quoteEraseEnvRen (e : List Value) (i : Nat) (v : Value) (h : e[i]?=some v) :
    RenVal v (quoteVal (eraseVal v)) := by
  cases e with
  | nil=>simp at h
  | cons a e =>
    cases i with
    | zero =>
      simp at h
      subst v
      exact quoteEraseRen a
    | succ i=>exact quoteEraseEnvRen e i v h
end

theorem admitsQuoteErase (v : Value) (a : Address) :
    Admits v a ↔ Admits (quoteVal (eraseVal v)) a :=
  ⟨fun h=>h.forward (quoteEraseRen v),fun h=>h.backward (quoteEraseRen v)⟩

#print axioms admitsQuoteErase
end NativeLongAsk.OrderSemantic