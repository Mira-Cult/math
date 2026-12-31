import OrdinalAnalysisAdaptersAggregate436.ErasedAdmission
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure

def sNumeral (n : Nat) : SValue := eraseVal (numeral n)

inductive SAdmits : SValue → Address → Prop where
  | one : SAdmits .one .unit
  | left {a b : SValue} {u : Address} : SAdmits a u → SAdmits (.add a b) (.left u)
  | right {a b : SValue} {u : Address} : SAdmits b u → SAdmits (.add a b) (.right u)
  | product {a b : SValue} {u v : Address} : SAdmits b u → SAdmits a v → SAdmits (.product a b) (.product u v)
  | exponent {a : SValue} {xs : List Address} :
      (∀ x∈xs, SAdmits a x) → xs.Pairwise (fun x y=>Address.before x y=false) →
      SAdmits (.exp a) (Address.exponent xs)
  | indexed {f v : SValue} {n : Nat} {a : Address} :
      SRun (.app f (sNumeral n)) v → SAdmits v a → SAdmits (.indexed f) (.indexed n a)

theorem Admits.erases {v : Value} {a : Address} (h : Admits v a) : SAdmits (eraseVal v) a := by
  induction h with
  | one => exact .one
  | left _ ih=>exact .left ih
  | right _ ih=>exact .right ih
  | product _ _ ih ig=>exact .product ih ig
  | exponent _ hs ih=>exact .exponent ih hs
  | indexed hv _ ih=>exact .indexed hv.erases ih

theorem SAdmits.quotes {v : SValue} {a : Address} (h : SAdmits v a) : Admits (quoteVal v) a := by
  induction h with
  | one => exact .one
  | left _ ih=>exact .left ih
  | right _ ih=>exact .right ih
  | product _ _ ih ig=>exact .product ih ig
  | exponent _ hs ih=>exact .exponent ih hs
  | @indexed f v n a hv _ ih =>
    have hq := hv.quotes
    change Apply (quoteVal f) (quoteVal (eraseVal (numeral n))) (quoteVal v) at hq
    obtain ⟨w,hw,hr⟩ := hq.backward (.app (.refl _) (quoteEraseRen (numeral n)))
    exact .indexed hw (ih.backward hr)

theorem sAdmitsExact (v : Value) (a : Address) :
    SAdmits (eraseVal v) a ↔ Admits v a :=
  ⟨fun h=>h.quotes.backward (quoteEraseRen v),Admits.erases⟩

theorem SAdmits.expInv {a : SValue} {u : Address} (h : SAdmits (.exp a) u) :
    ∃ xs, u=Address.exponent xs ∧ (∀ x∈xs,SAdmits a x) ∧
      xs.Pairwise (fun x y=>Address.before x y=false) := by
  cases h with
  | exponent hv hs=>exact ⟨_,rfl,hv,hs⟩

theorem sAdmitsTail {a : SValue} {x : Address} {xs : List Address}
    (h : SAdmits (.exp a) (Address.exponent (x::xs))) :
    SAdmits a x ∧ SAdmits (.exp a) (Address.exponent xs) ∧
      ∀ y∈xs,Address.before x y=false := by
  obtain ⟨ys,e,hv,hs⟩ := h.expInv
  have h := Address.exponentInj e
  subst ys
  rw [List.pairwise_cons] at hs
  exact ⟨hv x (by simp),.exponent (fun y hy=>hv y (by simp [hy])) hs.2,hs.1⟩

#print axioms sAdmitsExact
end NativeLongAsk.OrderSemantic