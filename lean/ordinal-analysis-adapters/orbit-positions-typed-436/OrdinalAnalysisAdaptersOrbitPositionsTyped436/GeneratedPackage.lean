import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageFold
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR.Typed (cn)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

abbrev ValidTy := Ty.arr CN CN
abbrev BeforeTy := arrows [CN,CN] CN
abbrev ChildTy := Ty.arr CN U

def validContains (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag b : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  chooseNumeral (valid.app b) (cn 0)
    (chooseNumeral (numericEqualZero b tag) (cn 1) ((before.app b).app tag) (cnGraded _ _)) (cnGraded _ _)

/-- A dummy lexical package for invalid coordinates only. This is not a
recursively defined package and all field results are fixed terms. -/
def dummyPackage : Tm g Δ Γ U := by
  have h := cnGraded g Δ
  let n0 : Tm g Δ Γ CN := cn 0
  let n1 : Tm g Δ Γ CN := cn 1
  let idn : Tm g Δ Γ (.arr CN CN) := Tm.lam h (Tm.var 0 rfl h)
  let idx : Tm g Δ Γ (.arr CN J) := Tm.lam h (jLeaf (cn 0))
  let f : Tm g Δ Γ (foldType CN CN) := by
    let r := Ty.var 0
    let v := varZeroG g Δ
    let q := cnGraded g (.star::Δ)
    let hs := Graded.arr v v
    let hn := Graded.arr (.arr q v) v
    let hh := Graded.arr q (.arr (.arr q v) v)
    exact Tm.gen (Tm.lam v (Tm.lam hs (Tm.lam hn (Tm.lam hh (Tm.lam q (Tm.var 4 rfl v))))))
  let p : Package g Δ Γ CN CN := {
    tag := n0
    contains := Tm.lam h (cn 0)
    index := idx
    zero := n0
    succ := idn
    num := Tm.lam (.arr h h) (cn 0)
    add := Tm.lam h (Tm.lam h (cn 0))
    fold := f
    high := Tm.lam h (Tm.lam (.arr h h) (cn 0))
    vec := idn
    extract := Tm.lam h (Tm.lam h (cn 0))
    seed := Tm.lam h (n1.weak CN) }
  exact uPack (p.pack h h) h h

def dummyChild : Tm g Δ Γ ChildTy := Tm.lam (cnGraded _ _) dummyPackage

/-- Build one finite proper record with its concrete hidden types PL,L.
The strictly smaller child family is already folded and lexical. -/
def nodeFields (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L)
    (child : Tm g Δ Γ ChildTy) : Package g Δ Γ PL L := by
  let b : Tm g Δ (CN::Γ) CN := Tm.var 0 rfl (cnGraded _ _)
  let contains : Tm g Δ Γ ValidTy := Tm.lam (cnGraded _ _)
    (validContains (valid.weak CN) (before.weak CN) (tag.weak CN) b)
  let idx : Tm g Δ Γ (.arr CN J) := Tm.lam (cnGraded _ _)
    (chooseNumeral ((contains.weak CN).app b) (jLeaf (cn 0))
      (chooseNumeral (numericEqualZero b (tag.weak CN)) (root.weak CN) (childIndex ((child.weak CN).app b) b) (JG _ _)) (JG _ _))
  let seedFn : Tm g Δ Γ (.arr CN L) := Tm.lam (cnGraded _ _)
    (chooseNumeral ((contains.weak CN).app b) lZero
      (chooseNumeral (numericEqualZero b (tag.weak CN)) (seed.weak CN) (childSeed ((child.weak CN).app b) b) (LG _ _)) (LG _ _))
  let extract : Tm g Δ Γ (arrows [CN,PL] L) := by
    let p : Tm g Δ (PL::CN::Γ) PL := Tm.var 0 rfl (PLG _ _)
    let y := b.weak PL
    let c := weakenPrefix contains [PL,CN]
    let low := weakenPrefix child [PL,CN]
    let a := weakenPrefix tag [PL,CN]
    exact Tm.lam (cnGraded _ _) (Tm.lam (PLG _ _)
      (chooseNumeral (c.app y) lZero
        (chooseNumeral (numericEqualZero y a) (plTop p) (childExtract (low.app y) y p) (LG _ _)) (LG _ _)))
  let p : Package g Δ Γ PL L := {
    tag := tag
    contains := contains
    index := idx
    zero := lZero
    succ := lSuccFn
    num := lNumFn
    add := lAddFn
    fold := nodeFold child
    high := nodeHighFn
    vec := vectorFn
    extract := extract
    seed := seedFn }
  exact p

def nodePackage (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L)
    (child : Tm g Δ Γ ChildTy) : Tm g Δ Γ U :=
  uPack ((nodeFields valid before tag root seed child).pack (PLG _ _) (LG _ _)) (PLG _ _) (LG _ _)

/-- The complete J fold at the fixed answer U. A limit's child package
family is represented by a lambda selecting the designated covered child. -/
def generatedPackage (tree : Tm g Δ Γ J) (valid : Tm g Δ Γ ValidTy)
    (before : Tm g Δ Γ BeforeTy) : Tm g Δ Γ U := by
  have n := cnGraded g Δ
  have u := UG g Δ
  let z : Tm g Δ Γ (.arr CN U) := Tm.lam n
    (nodePackage (valid.weak CN) (before.weak CN) (Tm.var 0 rfl n)
      (jLeaf (Tm.var 0 rfl n)) (lSucc lZero) dummyChild)
  let s : Tm g Δ Γ (arrows [CN,U] U) := by
    let C := U::CN::Γ
    let a : Tm g Δ C CN := Tm.var 1 rfl n
    let c : Tm g Δ C U := Tm.var 0 rfl u
    let root := jSucc a (childIndex c (childTag c))
    let child := Tm.lam n (c.weak CN)
    exact Tm.lam n (Tm.lam u (nodePackage (weakenPrefix valid [U,CN]) (weakenPrefix before [U,CN]) a root (childHighIdentity c) child))
  let lim : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN U] U) := by
    let K := Ty.arr CN CN
    let F := Ty.arr CN U
    have hk : Graded g Δ K .star := .arr n n
    have hf : Graded g Δ F .star := .arr n u
    let C := F::K::CN::Γ
    let a : Tm g Δ C CN := Tm.var 2 rfl n
    let k : Tm g Δ C K := Tm.var 1 rfl hk
    let cs : Tm g Δ C F := Tm.var 0 rfl hf
    let i : Tm g Δ (CN::C) CN := Tm.var 0 rfl n
    let ci := (cs.weak CN).app i
    let jChildren := Tm.lam n (childIndex ci (childTag ci))
    let seed := lNum (Tm.lam n (childSeed ci (childTag ci)))
    let child := Tm.lam n ((cs.weak CN).app ((k.weak CN).app i))
    exact Tm.lam n (Tm.lam hk (Tm.lam hf (nodePackage (weakenPrefix valid [F,K,CN])
      (weakenPrefix before [F,K,CN]) a (jLimit a k jChildren) seed child)))
  exact jFold tree u (.cons z (.cons s (.cons lim .nil)))

#print axioms dummyPackage
#print axioms nodePackage
#print axioms generatedPackage
end NativeLongAsk.IterativeCollapseTerms
