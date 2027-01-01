import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTypePool

/-! Canonical finite formation shape encoding, with exact PR
constructors and destructor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev ShapeCode := Nat ⊕ ((Ty×Ty) ⊕ (Ty ⊕ ((Kind×Ty) ⊕ ((Kind×Ty×Ty) ⊕ Ty))))

def shapeEquiv : Shape ≃ ShapeCode where
  toFun
    | .var i=>.inl i
    | .lam a b=>.inr (.inl (a,b))
    | .app a=>.inr (.inr (.inl a))
    | .gen k b=>.inr (.inr (.inr (.inl (k,b))))
    | .spec k b a=>.inr (.inr (.inr (.inr (.inl (k,b,a)))))
    | .conv a=>.inr (.inr (.inr (.inr (.inr a))))
  invFun
    | .inl i=>.var i
    | .inr (.inl (a,b))=>.lam a b
    | .inr (.inr (.inl a))=>.app a
    | .inr (.inr (.inr (.inl (k,b))))=>.gen k b
    | .inr (.inr (.inr (.inr (.inl (k,b,a)))))=>.spec k b a
    | .inr (.inr (.inr (.inr (.inr a))))=>.conv a
  left_inv x:=by cases x <;> rfl
  right_inv x:=by rcases x with i|p|a|kb|kba|a <;> rfl

instance : Primcodable Shape := Primcodable.ofEquiv _ shapeEquiv

theorem shapeVarPrim : Primrec Shape.var :=
  Primrec.of_equiv_symm.comp (Primrec.sumInl : Primrec (Sum.inl : Nat→ShapeCode))

theorem shapeLamPrim : Primrec₂ Shape.lam :=
  Primrec.of_equiv_symm.comp (Primrec.sumInr.comp Primrec.sumInl : Primrec (fun p : Ty×Ty=>(.inr (.inl p) : ShapeCode)))

theorem shapeAppPrim : Primrec Shape.app :=
  Primrec.of_equiv_symm.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl) : Primrec (fun p : Ty=>(.inr (.inr (.inl p)) : ShapeCode)))

theorem shapeGenPrim : Primrec₂ Shape.gen :=
  Primrec.of_equiv_symm.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)) : Primrec (fun p : Kind×Ty=>(.inr (.inr (.inr (.inl p))) : ShapeCode)))

theorem shapeSpecPrim : Primrec (fun p : Kind×Ty×Ty=>Shape.spec p.1 p.2.1 p.2.2) :=
  Primrec.of_equiv_symm.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))) : Primrec (fun p : Kind×Ty×Ty=>(.inr (.inr (.inr (.inr (.inl p)))) : ShapeCode)))

theorem shapeConvPrim : Primrec Shape.conv :=
  Primrec.of_equiv_symm.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr))) : Primrec (fun p : Ty=>(.inr (.inr (.inr (.inr (.inr p)))) : ShapeCode)))

def ruleFields : Shape → TyFields
  | .var i=>(0,i,.star,.var 0,.var 0)
  | .lam a b=>(1,0,.star,a,b)
  | .app a=>(2,0,.star,a,.var 0)
  | .gen k b=>(3,0,k,b,.var 0)
  | .spec k b a=>(4,0,k,b,a)
  | .conv a=>(5,0,.star,a,.var 0)

theorem ruleFieldsPrim : Primrec ruleFields := by
  let c5 : Ty→TyFields := fun a=>(5,0,.star,a,.var 0)
  have h5 : Primrec c5 := (Primrec.const 5).pair ((Primrec.const 0).pair ((Primrec.const Kind.star).pair (Primrec.id.pair (Primrec.const (Ty.var 0)))))
  let c4 : (Kind×Ty×Ty) ⊕ Ty → TyFields := fun
    | .inl (k,b,a)=>(4,0,k,b,a)
    | .inr a=>c5 a
  have h4 : Primrec c4 := (Primrec.sumCasesOn Primrec.id
    ((Primrec.const 4).pair ((Primrec.const 0).pair Primrec.snd)).to₂ (h5.comp Primrec.snd).to₂).of_eq fun x=>by cases x <;> rfl
  let c3 : (Kind×Ty) ⊕ ((Kind×Ty×Ty) ⊕ Ty) → TyFields := fun
    | .inl (k,b)=>(3,0,k,b,.var 0)
    | .inr p=>c4 p
  have h3 : Primrec c3 := (Primrec.sumCasesOn Primrec.id
    ((Primrec.const 3).pair ((Primrec.const 0).pair ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.const (Ty.var 0)))))).to₂
    (h4.comp Primrec.snd).to₂).of_eq fun x=>by cases x <;> rfl
  let c2 : Ty ⊕ ((Kind×Ty) ⊕ ((Kind×Ty×Ty) ⊕ Ty)) → TyFields := fun
    | .inl a=>(2,0,.star,a,.var 0)
    | .inr p=>c3 p
  have h2 : Primrec c2 := (Primrec.sumCasesOn Primrec.id
    ((Primrec.const 2).pair ((Primrec.const 0).pair ((Primrec.const Kind.star).pair (Primrec.snd.pair (Primrec.const (Ty.var 0)))))).to₂
    (h3.comp Primrec.snd).to₂).of_eq fun x=>by cases x <;> rfl
  let c1 : (Ty×Ty) ⊕ (Ty ⊕ ((Kind×Ty) ⊕ ((Kind×Ty×Ty) ⊕ Ty))) → TyFields := fun
    | .inl (a,b)=>(1,0,.star,a,b)
    | .inr p=>c2 p
  have h1 : Primrec c1 := (Primrec.sumCasesOn Primrec.id
    ((Primrec.const 1).pair ((Primrec.const 0).pair ((Primrec.const Kind.star).pair Primrec.snd))).to₂
    (h2.comp Primrec.snd).to₂).of_eq fun x=>by cases x <;> rfl
  let c0 : ShapeCode→TyFields := fun
    | .inl i=>(0,i,.star,.var 0,.var 0)
    | .inr p=>c1 p
  have h0 : Primrec c0 := (Primrec.sumCasesOn Primrec.id
    ((Primrec.const 0).pair (Primrec.snd.pair (Primrec.const (Kind.star,Ty.var 0,Ty.var 0)))).to₂
    (h1.comp Primrec.snd).to₂).of_eq fun x=>by cases x <;> rfl
  exact (h0.comp (Primrec.of_equiv (e:=shapeEquiv))).of_eq fun p=>by cases p <;> rfl

#print axioms ruleFieldsPrim
end NativeLongAsk.OrderSemantic.ErasedSynthesis
