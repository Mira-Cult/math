import L2Logic.ArithmeticMultiple

/-! An object-proof normalizer for concrete commutative-semiring
polynomial identities. It instantiates template variables with arbitrary
literal arithmetic terms. All equality steps are original ACA0
derivations; the normal forms are only finite syntactic data. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.Polynomial
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
open L2Logic.ACA0.Context
variable {T : L2.Form→Prop} {Γ : List L2.Form}

abbrev Monomial := List Nat
abbrev Poly := List Monomial

def monValue (atom : Nat→Term) : Monomial→Term
  | []=>.num 1
  | x::xs=>.mul (atom x) (monValue atom xs)

def polyValue (atom : Nat→Term) : Poly→Term
  | []=>.zero
  | m::ms=>.add (monValue atom m) (polyValue atom ms)

def polyMul (p q : Poly) : Poly := p.flatMap fun m=>q.map (m++·)

def raw : Term→Poly
  | .zero=>[]
  | .var x=>[[x]]
  | .succ p=>[]::raw p
  | .add p q=>raw p++raw q
  | .mul p q=>polyMul (raw p) (raw q)

def instantiate (atom : Nat→Term) : Term→Term
  | .zero=>.zero
  | .var x=>atom x
  | .succ p=>.succ (instantiate atom p)
  | .add p q=>.add (instantiate atom p) (instantiate atom q)
  | .mul p q=>.mul (instantiate atom p) (instantiate atom q)

theorem oneMul (a : Term) : D T Γ (.eq (.mul (.num 1) a) a) :=
  eqTrans (eqTrans (lift (succMul .zero a)) (congrAddLeft a (liftPA (zero_mul a)))) (liftPA (zero_add a))

theorem mulOne (a : Term) : D T Γ (.eq (.mul a (.num 1)) a) :=
  eqTrans (lift (mulComm a (.num 1))) (oneMul a)

theorem monAppend (atom : Nat→Term) (a b : Monomial) :
    D T Γ (.eq (monValue atom (a++b)) (.mul (monValue atom a) (monValue atom b))) := by
  induction a with
  | nil=>exact eqSymm (oneMul (monValue atom b))
  | cons x xs ih =>
    exact eqTrans (congrMulRight (atom x) ih) (eqSymm (lift (mulAssoc (atom x) (monValue atom xs) (monValue atom b))))

theorem polyAppend (atom : Nat→Term) (a b : Poly) :
    D T Γ (.eq (polyValue atom (a++b)) (.add (polyValue atom a) (polyValue atom b))) := by
  induction a with
  | nil=>exact eqSymm (liftPA (zero_add (polyValue atom b)))
  | cons x xs ih =>
    exact eqTrans (congrAddRight (monValue atom x) ih) (eqSymm (lift (addAssoc (monValue atom x) (polyValue atom xs) (polyValue atom b))))

theorem polyMulRow (atom : Nat→Term) (m : Monomial) (b : Poly) :
    D T Γ (.eq (polyValue atom (b.map (m++·))) (.mul (monValue atom m) (polyValue atom b))) := by
  induction b with
  | nil=>exact eqSymm (lift (.ax (.pa5 (monValue atom m))))
  | cons x xs ih =>
    exact eqTrans (congrAdd (monAppend atom m x) ih)
      (eqSymm (lift (mulAdd (monValue atom m) (monValue atom x) (polyValue atom xs))))

theorem polyMulProof (atom : Nat→Term) (a b : Poly) :
    D T Γ (.eq (polyValue atom (polyMul a b)) (.mul (polyValue atom a) (polyValue atom b))) := by
  induction a with
  | nil=>exact eqSymm (liftPA (zero_mul (polyValue atom b)))
  | cons x xs ih=>
    have e := polyAppend (T:=T) (Γ:=Γ) atom (b.map (x++·)) (polyMul xs b)
    exact eqTrans (eqTrans e (congrAdd (polyMulRow atom x b) ih))
      (eqSymm (lift (addMul (monValue atom x) (polyValue atom xs) (polyValue atom b))))

theorem rawProof (atom : Nat→Term) (t : Term) :
    D T Γ (.eq (instantiate atom t) (polyValue atom (raw t))) := by
  induction t with
  | zero=>exact eqRefl _
  | var x=>exact eqSymm (eqTrans (lift (.ax (.pa3 (.mul (atom x) (.num 1))))) (mulOne (atom x)))
  | succ t ih=>
    exact eqTrans (congrSucc ih)
      (eqSymm (eqTrans (liftPA (succ_add .zero (polyValue atom (raw t)))) (congrSucc (liftPA (zero_add (polyValue atom (raw t)))))))
  | add t u ih jh=>exact eqTrans (congrAdd ih jh) (eqSymm (polyAppend atom (raw t) (raw u)))
  | mul t u ih jh=>exact eqTrans (congrMul ih jh) (eqSymm (polyMulProof atom (raw t) (raw u)))

theorem monPerm (atom : Nat→Term) {a b : Monomial} (h : a.Perm b) :
    D T Γ (.eq (monValue atom a) (monValue atom b)) := by
  induction h with
  | nil=>exact eqRefl _
  | cons x h ih=>exact congrMulRight (atom x) ih
  | swap x y l =>
    exact eqTrans (eqTrans (eqSymm (lift (mulAssoc (atom y) (atom x) (monValue atom l))))
      (congrMulLeft (monValue atom l) (lift (mulComm (atom y) (atom x)))))
      (lift (mulAssoc (atom x) (atom y) (monValue atom l)))
  | trans h k ih jh=>exact eqTrans ih jh

theorem polyPerm (atom : Nat→Term) {a b : Poly} (h : a.Perm b) :
    D T Γ (.eq (polyValue atom a) (polyValue atom b)) := by
  induction h with
  | nil=>exact eqRefl _
  | cons x h ih=>exact congrAddRight (monValue atom x) ih
  | swap x y l =>
    exact eqTrans (eqTrans (eqSymm (lift (addAssoc (monValue atom y) (monValue atom x) (polyValue atom l))))
      (congrAddLeft (polyValue atom l) (lift (addComm (monValue atom y) (monValue atom x)))))
      (lift (addAssoc (monValue atom x) (monValue atom y) (polyValue atom l)))
  | trans h k ih jh=>exact eqTrans ih jh

def insertBy {α : Type} (key : α→Nat) (x : α) : List α→List α
  | []=>[x]
  | y::ys=>if key x≤key y then x::y::ys else y::insertBy key x ys

theorem insertBy_perm {α : Type} (key : α→Nat) (x : α) (xs : List α) :
    (x::xs).Perm (insertBy key x xs) := by
  induction xs with
  | nil=>exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertBy
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (List.Perm.cons y ih)

def sortBy {α : Type} (key : α→Nat) : List α→List α
  | []=>[]
  | x::xs=>insertBy key x (sortBy key xs)

theorem sortBy_perm {α : Type} (key : α→Nat) (xs : List α) :
    xs.Perm (sortBy key xs) := by
  induction xs with
  | nil=>exact List.Perm.nil
  | cons x xs ih=>exact (List.Perm.cons x ih).trans (insertBy_perm key x _)

/-- Direct lexicographic comparison avoids evaluating large packed
codes solely to sort polynomial monomials. -/
def lexLE : Monomial→Monomial→Bool
  | [],_=>true
  | _::_,[]=>false
  | x::xs,y::ys=>if x<y then true else if x=y then lexLE xs ys else false

def insertCmp {α : Type} (le : α→α→Bool) (x : α) : List α→List α
  | []=>[x]
  | y::ys=>if le x y then x::y::ys else y::insertCmp le x ys

theorem insertCmp_perm {α : Type} (le : α→α→Bool) (x : α) (xs : List α) :
    (x::xs).Perm (insertCmp le x xs) := by
  induction xs with
  | nil=>exact List.Perm.refl _
  | cons y ys ih=>
    unfold insertCmp
    split
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (List.Perm.cons y ih)

def sortCmp {α : Type} (le : α→α→Bool) : List α→List α
  | []=>[]
  | x::xs=>insertCmp le x (sortCmp le xs)

theorem sortCmp_perm {α : Type} (le : α→α→Bool) (xs : List α) :
    xs.Perm (sortCmp le xs) := by
  induction xs with
  | nil=>exact List.Perm.nil
  | cons x xs ih=>exact (List.Perm.cons x ih).trans (insertCmp_perm le x _)

def normal (t : Term) : Poly :=
  sortCmp lexLE ((raw t).map (sortBy id))

theorem monSortMap (atom : Nat→Term) (p : Poly) :
    D T Γ (.eq (polyValue atom p) (polyValue atom (p.map (sortBy id)))) := by
  induction p with
  | nil=>exact eqRefl _
  | cons x xs ih=>exact congrAdd (monPerm atom (sortBy_perm id x)) ih

theorem normalProof (atom : Nat→Term) (t : Term) :
    D T Γ (.eq (instantiate atom t) (polyValue atom (normal t))) :=
  eqTrans (eqTrans (rawProof atom t) (monSortMap atom (raw t)))
    (polyPerm atom (sortCmp_perm lexLE ((raw t).map (sortBy id))))

/-- Prove any exact finite polynomial normalization identity for
arbitrary object terms assigned to the template variables. -/
theorem ring (p q : Term) (atom : Nat→Term) (h : normal p=normal q) :
    D T Γ (.eq (instantiate atom p) (instantiate atom q)) := by
  have a := normalProof (T:=T) (Γ:=Γ) atom p
  rw [h] at a
  exact eqTrans a (eqSymm (normalProof atom q))

#print axioms ring
end L2Logic.ACA0.Context.Polynomial
