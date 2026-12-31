import L2LogicMathlib436.SyntaxChecks
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0
open L2Logic.CodedOmega PALogic.Spec.PA ArithmeticCodingMathlib Aperture.KB

/-- The numbers in a successful row are the exact structural height
and exact original conclusion code. -/
abbrev RawInfo := Option (Nat × Nat)

structure AxRow where
  arity : Nat
  heights : List Nat → List Nat
  guard : List Nat → Bool
  conclusion : List Nat → Nat

structure AxRow.PR (r : AxRow) : Prop where
  heights : Primrec r.heights
  guard : Primrec r.guard
  conclusion : Primrec r.conclusion

def AxRow.run (r : AxRow) (ls : List Nat) : RawInfo :=
  if ls.length=r.arity ∧ (r.heights ls).all (·>0)=true ∧ r.guard ls=true then
    some ((r.heights ls).foldr max 1,r.conclusion ls)
  else none

theorem AxRow.run_prim (r : AxRow) (h : r.PR) : Primrec r.run := by
  let hh := Primrec.list_all h.heights ((Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.snd).to₂)
  let hm := Primrec.list_foldr h.heights (Primrec.const 1)
    ((Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  exact Primrec.ite ((Primrec.eq.comp Primrec.list_length (Primrec.const r.arity)).and
    ((Primrec.eq.comp hh (Primrec.const true)).and (Primrec.eq.comp h.guard (Primrec.const true))))
    (Primrec.option_some.comp (hm.pair h.conclusion)) (Primrec.const none)

def runRows : List AxRow → Nat → List Nat → RawInfo
  | [],_,_ => none
  | r::_rs,0,ls => r.run ls
  | _::rs,n+1,ls => runRows rs n ls

theorem runRows_prim (rows : List AxRow) (h : ∀ r∈rows, r.PR) :
    Primrec₂ (runRows rows) := by
  induction rows with
  | nil => exact Primrec.const none
  | cons r rs ih =>
    have hr:=r.run_prim (h r (by simp))
    have hs:=ih (fun q hq=>h q (by simp [hq]))
    exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (hr.comp Primrec.snd)
      (hs.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd)).of_eq (fun p=>by
        rcases p with ⟨n,l⟩; cases n <;> simp [runRows])

/-- All schema formulas use literal existing tags, not guessed semantics. -/
def eqC (t u : Nat) := pair 0 (pair t u)
def ltC (t u : Nat) := pair 1 (pair t u)
def memC (t X : Nat) := pair 2 (pair t X)
def impC (p q : Nat) := pair 3 (pair p q)
def negC (p : Nat) := pair 4 p
def all0C (x p : Nat) := pair 5 (pair x p)
def all1C (X p : Nat) := pair 6 (pair X p)
def iffC (p q : Nat) := negC (impC (impC p q) (negC (impC q p)))
def orC (p q : Nat) := impC (negC p) q
def ex1C (X p : Nat) := negC (all1C X (negC p))
def varC (x : Nat) := pair 0 x
def zeroC := pair 1 0
def succC (t : Nat) := pair 2 t
def addC (t u : Nat) := pair 3 (pair t u)
def mulC (t u : Nat) := pair 4 (pair t u)
def s0 (x t p : Nat) := sub0Raw (x,t) p
def s1 (X Y p : Nat) := sub1Raw (X,Y) p
def safe0C (x t p : Nat) := safeNum (x,t) p
def safe1C (X Y p : Nat) := safeSet (X,Y) p
def arithC (p : Nat) := arithRaw () p

def arg (i : Nat) (ls : List Nat) := ls.getD i 0
theorem arg_prim (i : Nat) : Primrec (arg i) :=
  (Primrec.list_getD 0).comp Primrec.id (Primrec.const i)

def row0 : AxRow := ⟨2,fun ls=>[(formHeightCode (arg 0 ls)),(formHeightCode (arg 1 ls))],fun _ls=>true,fun ls=>(impC (arg 0 ls) (impC (arg 1 ls) (arg 0 ls)))⟩
theorem row0_prim : row0.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (arg_prim 0)))))⟩
def row1 : AxRow := ⟨3,fun ls=>[(formHeightCode (arg 0 ls)),(formHeightCode (arg 1 ls)),(formHeightCode (arg 2 ls))],fun _ls=>true,fun ls=>(impC (impC (arg 0 ls) (impC (arg 1 ls) (arg 2 ls))) (impC (impC (arg 0 ls) (arg 1 ls)) (impC (arg 0 ls) (arg 2 ls))))⟩
theorem row1_prim : row1.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 2)) (Primrec.const [])))),(Primrec.const true),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (arg_prim 2))))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (arg_prim 1))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (arg_prim 2)))))))⟩
def row2 : AxRow := ⟨2,fun ls=>[(formHeightCode (arg 0 ls)),(formHeightCode (arg 1 ls))],fun _ls=>true,fun ls=>(impC (impC (negC (arg 1 ls)) (negC (arg 0 ls))) (impC (arg 0 ls) (arg 1 ls)))⟩
theorem row2_prim : row2.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 4) (arg_prim 1)) (pair_prim.comp (Primrec.const 4) (arg_prim 0)))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (arg_prim 1)))))⟩
def row3 : AxRow := ⟨3,fun ls=>[(formHeightCode (arg 1 ls)),(formHeightCode (arg 2 ls))],fun _ls=>true,fun ls=>(impC (all0C (arg 0 ls) (impC (arg 1 ls) (arg 2 ls))) (impC (all0C (arg 0 ls) (arg 1 ls)) (all0C (arg 0 ls) (arg 2 ls))))⟩
theorem row3_prim : row3.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 2)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (arg_prim 2))))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (arg_prim 1))) (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (arg_prim 2)))))))⟩
def row4 : AxRow := ⟨2,fun ls=>[(formHeightCode (arg 1 ls))],fun ls=>(!(numFree (arg 0 ls) (arg 1 ls))),fun ls=>(impC (arg 1 ls) (all0C (arg 0 ls) (arg 1 ls)))⟩
theorem row4_prim : row4.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.const [])),(Primrec.not.comp (numFree_prim.comp (arg_prim 0) (arg_prim 1))),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (arg_prim 1)))))⟩
def row5 : AxRow := ⟨3,fun ls=>[(termHeightCode (arg 1 ls)),(formHeightCode (arg 2 ls))],fun ls=>(safe0C (arg 0 ls) (arg 1 ls) (arg 2 ls)),fun ls=>(impC (all0C (arg 0 ls) (arg 2 ls)) (s0 (arg 0 ls) (arg 1 ls) (arg 2 ls)))⟩
theorem row5_prim : row5.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 1)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 2)) (Primrec.const []))),(safeNum_prim.comp ((arg_prim 0).pair (arg_prim 1)) (arg_prim 2)),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (arg_prim 2))) (sub0Raw_prim.comp ((arg_prim 0).pair (arg_prim 1)) (arg_prim 2))))⟩
def row6 : AxRow := ⟨3,fun ls=>[(formHeightCode (arg 1 ls)),(formHeightCode (arg 2 ls))],fun _ls=>true,fun ls=>(impC (all1C (arg 0 ls) (impC (arg 1 ls) (arg 2 ls))) (impC (all1C (arg 0 ls) (arg 1 ls)) (all1C (arg 0 ls) (arg 2 ls))))⟩
theorem row6_prim : row6.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 2)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 6) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (arg_prim 2))))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 6) (pair_prim.comp (arg_prim 0) (arg_prim 1))) (pair_prim.comp (Primrec.const 6) (pair_prim.comp (arg_prim 0) (arg_prim 2)))))))⟩
def row7 : AxRow := ⟨2,fun ls=>[(formHeightCode (arg 1 ls))],fun ls=>(!(setFree (arg 0 ls) (arg 1 ls))),fun ls=>(impC (arg 1 ls) (all1C (arg 0 ls) (arg 1 ls)))⟩
theorem row7_prim : row7.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.const [])),(Primrec.not.comp (setFree_prim.comp (arg_prim 0) (arg_prim 1))),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (pair_prim.comp (Primrec.const 6) (pair_prim.comp (arg_prim 0) (arg_prim 1)))))⟩
def row8 : AxRow := ⟨3,fun ls=>[(formHeightCode (arg 2 ls))],fun ls=>(safe1C (arg 0 ls) (arg 1 ls) (arg 2 ls)),fun ls=>(impC (all1C (arg 0 ls) (arg 2 ls)) (s1 (arg 0 ls) (arg 1 ls) (arg 2 ls)))⟩
theorem row8_prim : row8.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 2)) (Primrec.const [])),(safeSet_prim.comp ((arg_prim 0).pair (arg_prim 1)) (arg_prim 2)),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 6) (pair_prim.comp (arg_prim 0) (arg_prim 2))) (sub1Raw_prim.comp ((arg_prim 0).pair (arg_prim 1)) (arg_prim 2))))⟩
def row9 : AxRow := ⟨1,fun ls=>[(termHeightCode (arg 0 ls))],fun _ls=>true,fun ls=>(eqC (arg 0 ls) (arg 0 ls))⟩
theorem row9_prim : row9.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.const [])),(Primrec.const true),(pair_prim.comp (Primrec.const 0) (pair_prim.comp (arg_prim 0) (arg_prim 0)))⟩
def row10 : AxRow := ⟨4,fun ls=>[(termHeightCode (arg 1 ls)),(termHeightCode (arg 2 ls)),(formHeightCode (arg 3 ls))],fun ls=>((safe0C (arg 0 ls) (arg 1 ls) (arg 3 ls)) && (safe0C (arg 0 ls) (arg 2 ls) (arg 3 ls))),fun ls=>(impC (eqC (arg 1 ls) (arg 2 ls)) (impC (s0 (arg 0 ls) (arg 1 ls) (arg 3 ls)) (s0 (arg 0 ls) (arg 2 ls) (arg 3 ls))))⟩
theorem row10_prim : row10.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 1)) (Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 2)) (Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 3)) (Primrec.const [])))),(Primrec.and.comp (safeNum_prim.comp ((arg_prim 0).pair (arg_prim 1)) (arg_prim 3)) (safeNum_prim.comp ((arg_prim 0).pair (arg_prim 2)) (arg_prim 3))),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 0) (pair_prim.comp (arg_prim 1) (arg_prim 2))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (sub0Raw_prim.comp ((arg_prim 0).pair (arg_prim 1)) (arg_prim 3)) (sub0Raw_prim.comp ((arg_prim 0).pair (arg_prim 2)) (arg_prim 3))))))⟩
def row11 : AxRow := ⟨1,fun ls=>[(termHeightCode (arg 0 ls))],fun _ls=>true,fun ls=>(negC (eqC (succC (arg 0 ls)) zeroC))⟩
theorem row11_prim : row11.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.const [])),(Primrec.const true),(pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 0) (pair_prim.comp (pair_prim.comp (Primrec.const 2) (arg_prim 0)) (Primrec.const (pair 1 0)))))⟩
def row12 : AxRow := ⟨2,fun ls=>[(termHeightCode (arg 0 ls)),(termHeightCode (arg 1 ls))],fun _ls=>true,fun ls=>(impC (eqC (succC (arg 0 ls)) (succC (arg 1 ls))) (eqC (arg 0 ls) (arg 1 ls)))⟩
theorem row12_prim : row12.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 1)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 0) (pair_prim.comp (pair_prim.comp (Primrec.const 2) (arg_prim 0)) (pair_prim.comp (Primrec.const 2) (arg_prim 1)))) (pair_prim.comp (Primrec.const 0) (pair_prim.comp (arg_prim 0) (arg_prim 1)))))⟩
def row13 : AxRow := ⟨1,fun ls=>[(termHeightCode (arg 0 ls))],fun _ls=>true,fun ls=>(eqC (addC (arg 0 ls) zeroC) (arg 0 ls))⟩
theorem row13_prim : row13.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.const [])),(Primrec.const true),(pair_prim.comp (Primrec.const 0) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (Primrec.const (pair 1 0)))) (arg_prim 0)))⟩
def row14 : AxRow := ⟨2,fun ls=>[(termHeightCode (arg 0 ls)),(termHeightCode (arg 1 ls))],fun _ls=>true,fun ls=>(eqC (addC (arg 0 ls) (succC (arg 1 ls))) (succC (addC (arg 0 ls) (arg 1 ls))))⟩
theorem row14_prim : row14.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 1)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 0) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 2) (arg_prim 1)))) (pair_prim.comp (Primrec.const 2) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 0) (arg_prim 1))))))⟩
def row15 : AxRow := ⟨1,fun ls=>[(termHeightCode (arg 0 ls))],fun _ls=>true,fun ls=>(eqC (mulC (arg 0 ls) zeroC) zeroC)⟩
theorem row15_prim : row15.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.const [])),(Primrec.const true),(pair_prim.comp (Primrec.const 0) (pair_prim.comp (pair_prim.comp (Primrec.const 4) (pair_prim.comp (arg_prim 0) (Primrec.const (pair 1 0)))) (Primrec.const (pair 1 0))))⟩
def row16 : AxRow := ⟨2,fun ls=>[(termHeightCode (arg 0 ls)),(termHeightCode (arg 1 ls))],fun _ls=>true,fun ls=>(eqC (mulC (arg 0 ls) (succC (arg 1 ls))) (addC (mulC (arg 0 ls) (arg 1 ls)) (arg 0 ls)))⟩
theorem row16_prim : row16.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 1)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 0) (pair_prim.comp (pair_prim.comp (Primrec.const 4) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 2) (arg_prim 1)))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 4) (pair_prim.comp (arg_prim 0) (arg_prim 1))) (arg_prim 0)))))⟩
def row17 : AxRow := ⟨1,fun ls=>[(termHeightCode (arg 0 ls))],fun _ls=>true,fun ls=>(negC (ltC (arg 0 ls) zeroC))⟩
theorem row17_prim : row17.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.const [])),(Primrec.const true),(pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 1) (pair_prim.comp (arg_prim 0) (Primrec.const (pair 1 0)))))⟩
def row18 : AxRow := ⟨2,fun ls=>[(termHeightCode (arg 0 ls)),(termHeightCode (arg 1 ls))],fun _ls=>true,fun ls=>(iffC (ltC (arg 0 ls) (succC (arg 1 ls))) (orC (ltC (arg 0 ls) (arg 1 ls)) (eqC (arg 0 ls) (arg 1 ls))))⟩
theorem row18_prim : row18.PR := ⟨(Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 0)) (Primrec.list_cons.comp (termHeightCode_prim.comp (arg_prim 1)) (Primrec.const []))),(Primrec.const true),(pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 1) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 2) (arg_prim 1)))) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 1) (pair_prim.comp (arg_prim 0) (arg_prim 1)))) (pair_prim.comp (Primrec.const 0) (pair_prim.comp (arg_prim 0) (arg_prim 1))))))) (pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 1) (pair_prim.comp (arg_prim 0) (arg_prim 1)))) (pair_prim.comp (Primrec.const 0) (pair_prim.comp (arg_prim 0) (arg_prim 1))))) (pair_prim.comp (Primrec.const 1) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 2) (arg_prim 1))))))))))⟩
def row19 : AxRow := ⟨2,fun ls=>[(formHeightCode (arg 1 ls))],fun ls=>(((arithC (arg 1 ls)) && (safe0C (arg 0 ls) zeroC (arg 1 ls))) && (safe0C (arg 0 ls) (succC (varC (arg 0 ls))) (arg 1 ls))),fun ls=>(impC (s0 (arg 0 ls) zeroC (arg 1 ls)) (impC (all0C (arg 0 ls) (impC (arg 1 ls) (s0 (arg 0 ls) (succC (varC (arg 0 ls))) (arg 1 ls)))) (all0C (arg 0 ls) (arg 1 ls))))⟩
theorem row19_prim : row19.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 1)) (Primrec.const [])),(Primrec.and.comp (Primrec.and.comp (arithRaw_prim.comp (Primrec.const ()) (arg_prim 1)) (safeNum_prim.comp ((arg_prim 0).pair (Primrec.const (pair 1 0))) (arg_prim 1))) (safeNum_prim.comp ((arg_prim 0).pair (pair_prim.comp (Primrec.const 2) (pair_prim.comp (Primrec.const 0) (arg_prim 0)))) (arg_prim 1))),(pair_prim.comp (Primrec.const 3) (pair_prim.comp (sub0Raw_prim.comp ((arg_prim 0).pair (Primrec.const (pair 1 0))) (arg_prim 1)) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 1) (sub0Raw_prim.comp ((arg_prim 0).pair (pair_prim.comp (Primrec.const 2) (pair_prim.comp (Primrec.const 0) (arg_prim 0)))) (arg_prim 1)))))) (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (arg_prim 1)))))))⟩
def row20 : AxRow := ⟨3,fun ls=>[(formHeightCode (arg 2 ls))],fun ls=>((arithC (arg 2 ls)) && (!(setFree (arg 1 ls) (arg 2 ls)))),fun ls=>(ex1C (arg 1 ls) (all0C (arg 0 ls) (iffC (memC (varC (arg 0 ls)) (arg 1 ls)) (arg 2 ls))))⟩
theorem row20_prim : row20.PR := ⟨(Primrec.list_cons.comp (formHeightCode_prim.comp (arg_prim 2)) (Primrec.const [])),(Primrec.and.comp (arithRaw_prim.comp (Primrec.const ()) (arg_prim 2)) (Primrec.not.comp (setFree_prim.comp (arg_prim 1) (arg_prim 2)))),(pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 6) (pair_prim.comp (arg_prim 1) (pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 5) (pair_prim.comp (arg_prim 0) (pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 3) (pair_prim.comp (pair_prim.comp (Primrec.const 2) (pair_prim.comp (pair_prim.comp (Primrec.const 0) (arg_prim 0)) (arg_prim 1))) (arg_prim 2))) (pair_prim.comp (Primrec.const 4) (pair_prim.comp (Primrec.const 3) (pair_prim.comp (arg_prim 2) (pair_prim.comp (Primrec.const 2) (pair_prim.comp (pair_prim.comp (Primrec.const 0) (arg_prim 0)) (arg_prim 1)))))))))))))))⟩
def axRows : List AxRow := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20]
theorem axRows_prim : ∀ r∈axRows,r.PR := by
  intro r h
  simp [axRows] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0_prim
  · exact row1_prim
  · exact row2_prim
  · exact row3_prim
  · exact row4_prim
  · exact row5_prim
  · exact row6_prim
  · exact row7_prim
  · exact row8_prim
  · exact row9_prim
  · exact row10_prim
  · exact row11_prim
  · exact row12_prim
  · exact row13_prim
  · exact row14_prim
  · exact row15_prim
  · exact row16_prim
  · exact row17_prim
  · exact row18_prim
  · exact row19_prim
  · exact row20_prim
def axRaw (n : Nat) := runRows axRows (unpair n).1 (unpack (unpair n).2)
theorem axRaw_prim : Primrec axRaw := (runRows_prim axRows axRows_prim).comp (Primrec.fst.comp unpair_prim) (unpack_prim.comp (Primrec.snd.comp unpair_prim))
#print axioms axRaw_prim

end L2Logic.ACA0
