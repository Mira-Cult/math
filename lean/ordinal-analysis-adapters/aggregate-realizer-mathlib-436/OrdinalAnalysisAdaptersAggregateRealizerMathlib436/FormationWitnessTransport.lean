import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationWitnessCode

/-! The original selected-member proof transport through the
right-associated aggregate join, with all absent alternatives
retained as Boolean slots. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open OrdinalAnalysis NativeLongAsk
open Nat.Partrec.Code
open scoped NativeQuery.NativeSyntaxPrimcodable

def transportWitness (t : Ty) : List Bool→Nat→RCode→RCode
  | [],_,c=>c
  | _x::xs,0,c=>if xs.any id then joinWitnessWith K false t c else c
  | x::xs,n+1,c=>let d:=transportWitness t xs n c
      if x then joinWitnessWith K true t d else d

def optionCode {A : Type} {W : A→Type} (c : ∀ a,W a→RCode) (x : Option A) :
    Aggregate.AtOption W x→RCode :=
  match x with
  | none=>fun h=>PEmpty.elim h
  | some a=>c a

theorem foldAny {A : Type} (j : A→A→A) (xs : List (Option A)) :
    (Aggregate.fold j xs).isSome = (xs.map Option.isSome).any id := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [Aggregate.fold,List.map_cons,List.any_cons,←ih,id_eq]
    cases x <;> cases Aggregate.fold j xs <;> rfl

theorem mergeLeftCode {A : Type} {W : A→Type}
    (join : A→A→A) (lft : ∀ a b,W a→W (join a b))
    (t : Ty) (c : ∀ a,W a→RCode)
    (hL : ∀ a b w,c (join a b) (lft a b w)=joinWitnessWith K false t (c a w))
    (x y : Option A) (h : Aggregate.AtOption W x) :
    optionCode c (Aggregate.merge join x y) (Aggregate.mergeLeft join lft h) =
      if y.isSome then joinWitnessWith K false t (optionCode c x h) else optionCode c x h := by
  cases x with
  | none=>exact PEmpty.elim h
  | some a=>cases y with
    | none=>rfl
    | some b=>exact hL a b h

theorem mergeRightCode {A : Type} {W : A→Type}
    (join : A→A→A) (rgt : ∀ a b,W b→W (join a b))
    (t : Ty) (c : ∀ a,W a→RCode)
    (hR : ∀ a b w,c (join a b) (rgt a b w)=joinWitnessWith K true t (c b w))
    (x y : Option A) (h : Aggregate.AtOption W y) :
    optionCode c (Aggregate.merge join x y) (Aggregate.mergeRight join rgt h) =
      if x.isSome then joinWitnessWith K true t (optionCode c y h) else optionCode c y h := by
  cases y with
  | none=>exact PEmpty.elim h
  | some b=>cases x with
    | none=>rfl
    | some a=>exact hR a b h

theorem transportWitnessExact {A : Type} {W : A→Type}
    (join : A→A→A) (lft : ∀ a b,W a→W (join a b)) (rgt : ∀ a b,W b→W (join a b))
    (t : Ty) (c : ∀ a,W a→RCode)
    (hL : ∀ a b w,c (join a b) (lft a b w)=joinWitnessWith K false t (c a w))
    (hR : ∀ a b w,c (join a b) (rgt a b w)=joinWitnessWith K true t (c b w))
    (xs : List (Option A)) (i : Fin xs.length) (h : Aggregate.AtOption W (xs.get i)) :
    optionCode c (Aggregate.fold join xs) (Aggregate.foldWitness join lft rgt xs i h) =
      transportWitness t (xs.map Option.isSome) i.val (optionCode c (xs.get i) h) := by
  induction xs with
  | nil=>exact i.elim0
  | cons x xs ih=>
    refine Fin.cases ?_ (fun j=>?_) i h
    · intro h
      change optionCode c (Aggregate.merge join x (Aggregate.fold join xs))
        (Aggregate.mergeLeft join lft h) = transportWitness t (x.isSome::xs.map Option.isSome) 0 (optionCode c x h)
      rw [mergeLeftCode join lft t c hL,foldAny]
      rfl
    · intro h
      change optionCode c (Aggregate.merge join x (Aggregate.fold join xs))
        (Aggregate.mergeRight join rgt (Aggregate.foldWitness join lft rgt xs j h)) =
          transportWitness t (x.isSome::xs.map Option.isSome) (j.val+1) (optionCode c (xs.get j) h)
      rw [mergeRightCode join rgt t c hR,ih j h]
      rfl

def witnessPrefixStep (t : Ty) (c : RCode) (b : Bool) : RCode :=
  if b then joinWitnessWith K true t c else c

theorem witnessPrefixStepComputable : Computable (fun p:Ty×RCode×Bool=>witnessPrefixStep p.1 p.2.1 p.2.2) :=
  (Computable.cond (Computable.snd.comp Computable.snd)
    (joinWitnessComputable.comp ((Computable.const true).pair
      (Computable.fst.pair (Computable.fst.comp Computable.snd))))
    (Computable.fst.comp Computable.snd)).of_eq fun _=>by rw [witnessPrefixStep,Bool.cond_eq_ite]

def transportBase (p : Ty×List Bool×Nat×RCode) : RCode :=
  if (p.2.1.drop (p.2.2.1+1)).any id then joinWitnessWith K false p.1 p.2.2.2 else p.2.2.2

def transportFold (p : Ty×List Bool×Nat×RCode) : RCode :=
  (p.2.1.take p.2.2.1).reverse.foldl (witnessPrefixStep p.1) (transportBase p)

theorem transportFoldExact (t : Ty) (xs : List Bool) (i : Nat) (c : RCode)
    (hi : i<xs.length) : transportFold (t,xs,i,c)=transportWitness t xs i c := by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have h : i<xs.length := by simpa using hi
      unfold transportFold transportBase
      simp only [List.take_succ_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.drop_succ_cons,transportWitness]
      have E := ih i h
      unfold transportFold transportBase at E
      rw [E]
      rfl

theorem transportFoldComputable : Computable transportFold := by
  let T := Ty×List Bool×Nat×RCode
  have ht : Computable (fun p:T=>p.1) := Computable.fst
  have hx : Computable (fun p:T=>p.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun p:T=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hc : Computable (fun p:T=>p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hdrop := Primrec.list_drop.to_comp.comp (Computable.succ.comp hi) hx
  have ha := (Primrec.list_any Primrec.id ((Primrec.snd : Primrec (fun p:List Bool×Bool=>p.2)).to₂)).to_comp.comp hdrop
  have hb : Computable transportBase := (Computable.cond ha
    (joinWitnessComputable.comp ((Computable.const false).pair (ht.pair hc))) hc).of_eq fun _=>by rw [transportBase,Bool.cond_eq_ite]; rfl
  have hl := Primrec.list_reverse.to_comp.comp (Primrec.list_take.to_comp.comp hi hx)
  exact Computable.listFoldl (fun p:T=>(p.2.1.take p.2.2.1).reverse) transportBase
    (fun p=>witnessPrefixStep p.1) hl hb
    (witnessPrefixStepComputable.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))

#print axioms transportFoldComputable
#print axioms transportWitnessExact
end NativeLongAsk.OrderSemantic.ErasedSynthesis
