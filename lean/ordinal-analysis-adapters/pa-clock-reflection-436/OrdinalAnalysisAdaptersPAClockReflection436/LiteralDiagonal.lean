import PAAnalysis.OrdinalCoding
import PAAnalysis.OrdinalCutoffs
import ArithmeticCoding.ParametricCourse
import ArithmeticCoding.IndexedCourse
import PRALogic.ModelArithmetic
import PRALogic.ModelAutomation.PackedArithmetic

/-! Explicit PR syntax for the original CNF stack's fundamental-sequence
course table. Unlike selecting a code by its standard graph, its primitive
recursion equations are fixed and available in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.LiteralDiagonal
open Bridge Code Batch KB
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding BeeperPA.Ordinal.E0

variable {k : Nat}
def pushPR (a r : PR k) := inc (pair a r)
def copiesPR : PR 3 := .recN (.proj 1) (pushPR (.proj 2) (.proj 0))
def copies : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n+1, a, r => encode a (copies n a r)+1

theorem copiesExact (n a r : Nat) :
    step3 copiesPR n a r = copies n a r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pushPR (.proj (2:Fin 4)) (.proj 0)).eval
      (cons (step3 copiesPR n a r) (cons n (cons a (cons r Fin.elim0)))) = _
    rw [pushPR,runInc,runPair]
    change encode a (step3 copiesPR n a r)+1 = _
    rw [ih]
    rfl

def bits (b : Bool) : Nat := if b then 1 else 0

def info (n : Nat) (a : RawE0) := encode (bits (isSuccRaw a)) (code (rawFund n a))

def nodePR {k : Nat} (n e r l t : PR k) : PR k :=
  chooseZero r
    (chooseZero e (pair (constant 1) .zero)
      (pair .zero (chooseZero (one first l)
        (pushPR (one second l) .zero)
        (three copiesPR (inc n) (one second l) .zero))))
    (pair (one first t) (pushPR e (one second t)))

def node (n e r l t : Nat) : Nat :=
  if r=0 then
    if e=0 then encode 1 0 else
      encode 0 (if (decode l).1=0 then encode (decode l).2 0+1 else copies (n+1) (decode l).2 0)
  else encode (decode t).1 (encode e (decode t).2+1)

theorem nodeExact (n e r l t : PR k) (xs : Fin k → Nat) :
    (nodePR n e r l t).eval xs = node (n.eval xs) (e.eval xs) (r.eval xs) (l.eval xs) (t.eval xs) := by
  unfold nodePR node pushPR
  simp only [runChoose,runPair,runConstant,runOne,runFirst,runSecond,runInc,runThree]
  change (if r.eval xs = 0 then if e.eval xs = 0 then encode 1 0 else
    encode 0 (if (decode (l.eval xs)).1=0 then encode (decode (l.eval xs)).2 0+1 else
      step3 copiesPR (n.eval xs+1) (decode (l.eval xs)).2 0) else
      encode (decode (t.eval xs)).1 (encode (e.eval xs) (decode (t.eval xs)).2+1)) = _
  rw [copiesExact]

private theorem repeatExact (n : Nat) (a : RawE0) : copies n (code a) 0 = code (repeatOmega a n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,repeatOmega,code_cons]

private theorem predExact (n : Nat) (a : RawE0) :
    predSuccRaw a = if isSuccRaw a then some (rawFund n a) else none := by
  induction a with
  | zero => rfl
  | cons e r _ ih =>
    cases r with
    | zero => cases e <;> rfl
    | cons f s =>
      rw [predSuccRaw,ih]
      cases hs : isSuccRaw (.cons f s) <;> simp [isSuccRaw,rawFund,hs]

private theorem nodeRaw (n : Nat) (e r : RawE0) :
    node n (code e) (code r) (info n e) (info n r) = info n (.cons e r) := by
  cases r with
  | cons f s =>
    simp only [node,code_cons,Nat.succ_ne_zero,↓reduceIte,info,decoded]
    cases e <;> simp [bits,isSuccRaw,rawFund,code_cons] <;> rfl
  | zero =>
    cases e with
    | zero => rfl
    | cons f s =>
      simp only [node,code_zero,code_cons,Nat.succ_ne_zero,↓reduceIte,info,decoded]
      rw [rawFund,predExact n]
      cases hs : isSuccRaw (.cons f s) <;> simp [bits,isSuccRaw,code_cons,repeatExact]

def tabStep : PR 3 :=
  let n := PR.proj (0:Fin 3)
  let i := PR.proj (1:Fin 3)
  let v := PR.proj (2:Fin 3)
  let e := one first (one pred i)
  let r := one second (one pred i)
  chooseZero i .zero (nodePR n e r (lookupPrev v i e) (lookupPrev v i r))

def dataPR : PR 2 := paramCoursePR tabStep

private theorem dataCons (n e r : Nat) :
    test dataPR (encode e r+1) n =
      node n e r (test dataPR e n) (test dataPR r n) := by
  rw [dataPR,paramCoursePR_exact]
  let v := pack (paramTable tabStep n (encode e r+1))
  change step3 tabStep n (encode e r+1) v = _
  unfold step3
  conv => lhs; arg 1; unfold tabStep
  rw [runChoose,nodeExact]
  change (if encode e r+1=0 then 0 else node n
    ((one first (one pred (.proj 1:PR 3))).eval (cons n (cons (encode e r+1) (cons v Fin.elim0))))
    ((one second (one pred (.proj 1:PR 3))).eval (cons n (cons (encode e r+1) (cons v Fin.elim0)))) _ _) = _
  rw [ite_eq_right (Nat.succ_ne_zero _),lookupPrevExact,lookupPrevExact]
  simp only [runOne,runFirst,runSecond,runPred]
  change node n (decode ((encode e r+1)-1)).1 (decode ((encode e r+1)-1)).2
    (((unpack v)[encode e r+1-1-(decode ((encode e r+1)-1)).1]?).getD 0)
    (((unpack v)[encode e r+1-1-(decode ((encode e r+1)-1)).2]?).getD 0) = _
  have he : e < encode e r+1 := Nat.lt_succ_of_le (pair_le_left e r)
  have hr : r < encode e r+1 := Nat.lt_succ_of_le (pair_le_right e r)
  simp only [Nat.add_sub_cancel,decoded,v,unpack_pack]
  change node n e r (((paramTable tabStep n (encode e r+1))[encode e r+1-1-e]?).getD 0) (((paramTable tabStep n (encode e r+1))[encode e r+1-1-r]?).getD 0) = _
  rw [paramPrevious _ _ _ _ he,paramPrevious _ _ _ _ hr]
  rfl

theorem dataRaw (n : Nat) (a : RawE0) : test dataPR (code a) n = info n a := by
  induction a with
  | zero => rw [code_zero,dataPR,paramCoursePR_exact]; rfl
  | cons e r ih jh => rw [code_cons,dataCons,ih,jh,nodeRaw]

/-- Every natural is a raw CNF tree code. -/
theorem dataRead (n a : Nat) : test dataPR a n = info n (read a) := by
  simpa only [code_read] using dataRaw n (read a)

def movePR : PR 1 :=
  let s := PR.proj (0:Fin 1)
  let w := one first s
  let x := one second s
  let a := one first (one pred w)
  let r := one second (one pred w)
  let d := two dataPR a x
  chooseZero w s
    (chooseZero a (pair r (inc x))
      (pair (chooseZero (one first d) (pushPR (one second d) r)
        (three copiesPR (inc x) (one second d) r)) x))

def rawMove (w x : Nat) : Nat × Nat :=
  let a := (decode (w-1)).1
  let r := (decode (w-1)).2
  let d := info x (read a)
  if w=0 then (w,x)
  else if a=0 then (r,x+1)
  else (if (decode d).1=0 then encode (decode d).2 r+1 else copies (x+1) (decode d).2 r, x)

theorem moveExact (w x : Nat) : unary movePR (encode w x) = encode (rawMove w x).1 (rawMove w x).2 := by
  have pr (i : Fin 1) : (PR.proj i).eval (cons (encode w x) Fin.elim0) = encode w x := by
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  unfold unary movePR pushPR
  simp only [runChoose,runPair,runOne,runFirst,runSecond,runPred,runInc,runThree,runTwo,pr,decoded,dataRead]
  change (if w=0 then encode w x else if (decode (w-1)).1=0 then encode (decode (w-1)).2 (x+1) else
    encode (if (decode (info x (read (decode (w-1)).1))).1=0 then
      encode (decode (info x (read (decode (w-1)).1))).2 (decode (w-1)).2+1 else
      step3 copiesPR (x+1) (decode (info x (read (decode (w-1)).1))).2 (decode (w-1)).2) x) = _
  rw [copiesExact]
  unfold rawMove
  by_cases hw : w=0
  · simp [hw]
  · by_cases ha : (decode (w-1)).1=0 <;> simp [hw,ha]

def towerPR : PR 1 := .recN (pushPR .zero .zero) (pushPR (.proj 0) .zero)

theorem towerExact (n : Nat) : unary towerPR n = code (tower n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pushPR (.proj (0:Fin 2)) .zero).eval (cons (unary towerPR n) (cons n Fin.elim0)) = _
    rw [pushPR,runInc,runPair]
    change encode (unary towerPR n) 0+1 = _
    rw [ih,tower,code_cons,code_zero]

def startPR : PR 1 := pair (pushPR (one towerPR (inc (.proj 0))) .zero) (.proj 0)

theorem startExact (n : Nat) : unary startPR n = encode (encode (code (tower (n+1))) 0+1) n := by
  unfold unary startPR pushPR
  rw [runPair,runInc,runPair,runOne,runInc,towerExact]
  rfl

def runPR : PR 2 := .recN startPR (one movePR (.proj 0))
def remainingPR : PR 2 := one first (two runPR (.proj 1) (.proj 0))

def runRaw (n : Nat) : Nat → Nat × Nat
  | 0 => (encode (code (tower (n+1))) 0+1,n)
  | t+1 => let s := runRaw n t; rawMove s.1 s.2

section Models
variable {M : Type} [Ops M] [Model M]

/-- In every PRA model the exact authored stack code follows its single
literal primitive recursion; no standard-correct representation choice. -/
theorem runModelZero (n : M) : at2 runPR Z n = at1 startPR n := by
  unfold at2 runPR at1
  rw [Equations.recZ]

theorem runModelSucc (n t : M) : at2 runPR (S t) n = at1 movePR (at2 runPR t n) := by
  unfold at2 runPR
  rw [Equations.recS,oneE,Equations.proj]
  rfl

end Models

theorem runExact (n t : Nat) : test runPR t n = encode (runRaw n t).1 (runRaw n t).2 := by
  induction t with
  | zero =>
    change @at2 Nat natOps runPR Z n = _
    rw [runModelZero]
    exact startExact n
  | succ t ih =>
    change @at2 Nat natOps runPR (S t) n = _
    rw [runModelSucc]
    change unary movePR (test runPR t n) = _
    rw [ih,moveExact]
    rfl

theorem remainingExact (n t : Nat) : test remainingPR n t = (runRaw n t).1 := by
  unfold remainingPR test
  rw [runOne,runFirst,runTwo]
  change (decode (test runPR t n)).1 = _
  rw [runExact,decoded]


/-- Original typed E0 stack, with exactly the source controller rule. -/
abbrev State := List E0 × Nat

def step : State → State
  | ([], x) => ([], x)
  | (a::tail,x) => if a=0 then (tail,x+1)
    else if a.isSucc then (List.replicate (x+1) (fund a 0) ++ tail,x)
    else (fund a x::tail,x)

def run : Nat → State → State
  | 0,s => s
  | t+1,s => run t (step s)

def stack : List E0 → Nat
  | [] => 0
  | a::r => encode (code a.val) (stack r)+1

def quote (s : State) := (stack s.1,s.2)

theorem copiesStack (k : Nat) (a : E0) (r : List E0) :
    copies k (code a.val) (stack r) = stack (List.replicate k a ++ r) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,ih,List.replicate_succ,List.cons_append,stack]

private theorem rawSuccFund (a : RawE0) (h : isSuccRaw a = true) (x : Nat) :
    rawFund x a = rawFund 0 a := by
  have e := predExact x a
  have f := predExact 0 a
  rw [h,ite_eq_left rfl] at e f
  exact Option.some.inj (e.symm.trans f)

theorem quoteStep (s : State) : rawMove (quote s).1 (quote s).2 = quote (step s) := by
  rcases s with ⟨_|⟨a,r⟩,x⟩
  · rfl
  simp only [quote,stack,rawMove,Nat.add_sub_cancel,decoded,read_code,
    Nat.succ_ne_zero,↓reduceIte,step,info]
  by_cases h : a=0
  · subst a; rfl
  · have nz : code a.val ≠ 0 := fun e => h (Subtype.ext (code_inj (b := .zero) e))
    rw [ite_eq_right nz,ite_eq_right h]
    have f (n : Nat) : (fund a n).val = rawFund n a.val := by simp [fund,h]
    cases hs : a.isSucc with
    | false =>
      have e : isSuccRaw a.val = false := hs
      simp only [bits,e,Bool.false_eq_true,↓reduceIte,f,stack]
    | true =>
      have e : isSuccRaw a.val = true := hs
      simp only [bits,e,↓reduceIte,Nat.one_ne_zero]
      rw [rawSuccFund a.val e x,← f 0,copiesStack]

theorem runSucc (t : Nat) (s : State) : run (t+1) s = step (run t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [run,ih,run]

def originalStart (n : Nat) : State := ([⟨tower (n+1),tower_cnf (n+1)⟩],n)

theorem originalRun (n t : Nat) : runRaw n t = quote (run t (originalStart n)) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runRaw,ih,quoteStep,runSucc]

theorem originalRemaining (n t : Nat) : test remainingPR n t = stack (run t (originalStart n)).1 := by
  rw [remainingExact,originalRun]
  rfl

section Models2
open Packed
variable {M : Type} [Ops M] [Model M]

theorem remainingModel (n t : M) : at2 remainingPR n t = F (at2 runPR t n) := by
  unfold remainingPR at2
  rw [oneE,twoE,Equations.proj,Equations.proj]
  rfl

theorem moveEmptyModel (s : M) (h : F s = Z) : at1 movePR s = s := by
  unfold movePR at1
  rw [chooseE,oneE,Equations.proj,fE]
  change cond (F s) s _ = s
  rw [h,condZ]

theorem stableModel (n t d : M) (h : at2 remainingPR n t = Z) :
    at2 remainingPR n (t ⊕ₚ d) = Z := by
  rw [remainingModel] at h
  have eq : ∀ d : M, at2 runPR (t ⊕ₚ d) n = at2 runPR t n := by
    apply Model.induction (fun d => at2 runPR (t ⊕ₚ d) n = at2 runPR t n)
      (.eq (.bin _ (.bin _ .arg (.par t)) (.par n)) (.par (at2 runPR t n)))
    · rw [addZ]
    · intro d ih
      rw [addS,runModelSucc,ih,moveEmptyModel _ h]
  rw [remainingModel,eq]
  exact h
end Models2


#print axioms dataRaw
#print axioms remainingExact
#print axioms runModelSucc
#print axioms originalRemaining
#print axioms stableModel
end Aperture.PRA.LiteralDiagonal
