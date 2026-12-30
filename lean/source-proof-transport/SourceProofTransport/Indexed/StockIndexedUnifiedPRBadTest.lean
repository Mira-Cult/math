import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRBadTest
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen
open StockArithmeticTerminal (bad value)
open StockIndexedUnifiedPRScaffold (vec valuePR valueExact tailPR tailVec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec valueRun)

def times : PR 2 := .recN .zero (two plus (.proj 2) (.proj 0))

theorem runTimes (a b : Nat) : test times a b = a*b := by
  induction a with
  | zero => exact (Nat.zero_mul b).symm
  | succ a ih =>
    change test plus b (test times a b) = (a+1)*b
    rw [runPlus,ih,Nat.add_mul,Nat.one_mul]

inductive Op where
  | zero | bot | succ | add | mul | eq | conj

def Op.tag : Op → Nat
  | .zero => 0
  | .bot => 1
  | .succ => 2
  | .add => 3
  | .mul => 4
  | .eq => 5
  | .conj => 6

abbrev Info := Nat × Bool

def Info.word (z : Info) : Nat := encode z.1 z.2.toNat

def Op.act : Op → List Info → List Info
  | .zero, t => (0,false)::t
  | .bot, t => (0,true)::t
  | .succ, x::t => (x.1+1,false)::t
  | .add, y::x::t => (x.1+y.1,false)::t
  | .mul, y::x::t => (x.1*y.1,false)::t
  | .eq, y::x::t => (0,decide (x.1 ≠ y.1))::t
  | .conj, y::x::t => (0,x.2 || y.2)::t
  | _,t => t

def program : E → List Op
  | .bot => [.bot]
  | .succ a => program a ++ [.succ]
  | .add a b => program a ++ program b ++ [.add]
  | .mul a b => program a ++ program b ++ [.mul]
  | .eq a b => program a ++ program b ++ [.eq]
  | .conj a b => program a ++ program b ++ [.conj]
  | _ => [.zero]

def interpret (p : List Op) (t : List Info) : List Info := p.foldl (fun xs o => o.act xs) t

theorem programCorrect (a : E) (s : List Info) :
    interpret (program a) s = (value a,bad a)::s := by
  induction a generalizing s <;>
    simp_all [program,interpret,List.foldl_append,Op.act,value,bad]

def select {n : Nat} (w : PR n) (tag : Nat) (yes no : PR n) : PR n :=
  eqIf w (constant tag) yes no

theorem selectEval {n : Nat} (w : PR n) (tag : Nat) (yes no : PR n) (args : Fin n → Nat) :
    (select w tag yes no).eval args = if w.eval args = tag then yes.eval args else no.eval args := by
  rw [select,runEq,constantExact]

def opPR {n : Nat} (o s : PR n) : PR n :=
  let top := valuePR .zero s
  let below := valuePR (inc .zero) s
  let pop := one tailPR s
  let rest := one tailPR pop
  let x := one first below
  let y := one first top
  let xb := one second below
  let yb := one second top
  let unary := pushPR (pair (inc y) .zero) pop
  let binary := fun f => pushPR (pair (two f y x) .zero) rest
  let eql := pushPR (pair .zero (eqIf x y .zero (inc .zero))) rest
  let con := pushPR (pair .zero (chooseZero xb yb (inc .zero))) rest
  select o 0 (pushPR (pair .zero .zero) s)
    (select o 1 (pushPR (pair .zero (inc .zero)) s)
    (select o 2 (chooseZero s s unary)
    (chooseZero pop s
      (select o 3 (binary plus)
      (select o 4 (binary times)
      (select o 5 eql (select o 6 con s)))))))

theorem orBit (x y : Bool) : (if x.toNat = 0 then y.toNat else 1) = (x || y).toNat := by
  cases x <;> rfl

theorem neqBit (x y : Nat) : (if x = y then 0 else 1) = (decide (x ≠ y)).toNat := by
  by_cases e : x = y <;> simp [e]

set_option linter.unusedSimpArgs false in
theorem opCorrect {n : Nat} (o : Op) (s : List Info) (w v : PR n)
    (args : Fin n → Nat) (hw : w.eval args = o.tag) (hv : v.eval args = vec (s.map Info.word)) :
    (opPR w v).eval args = vec ((o.act s).map Info.word) := by
  have pop : (one tailPR v).eval args = vec ((s.drop 1).map Info.word) := by
    rw [runOne,hv,tailVec,← List.map_drop]
  have rest : (one tailPR (one tailPR v)).eval args = vec ((s.drop 2).map Info.word) := by
    rw [runOne,pop,tailVec,← List.map_drop,List.drop_drop]
  have top : (valuePR (.zero : PR n) v).eval args = ((s.map Info.word)[0]?).getD 0 :=
    valueExact _ _ _ _ hv
  have below : (valuePR (inc (.zero : PR n)) v).eval args = ((s.map Info.word)[1]?).getD 0 :=
    valueExact _ _ _ _ hv
  simp only [opPR,selectEval,hw]
  cases o with
  | zero => simp [Op.tag,runPush,runPair,PR.eval,hv,Op.act,Info.word,vec]
  | bot => simp [Op.tag,runPush,runPair,PR.eval,runInc,hv,Op.act,Info.word,vec]
  | succ =>
    cases s with
    | nil => simp [Op.tag,runChoose,hv,vec,Op.act]
    | cons y s =>
      have non : vec ((y::s).map Info.word) ≠ 0 := by simp [vec]
      simp [Op.tag,runChoose,non,hv,runPush,runPair,runInc,runOne,runFirst,PR.eval,
        top,pop,Info.word,decoded,vec,Op.act]

  | _ =>
    cases s with
    | nil =>
      simp [Op.tag,runChoose,pop,hv,vec,Op.act]
    | cons y s =>
      cases s with
      | nil => simp [Op.tag,runChoose,pop,hv,vec,Op.act]
      | cons x t =>
        have non : vec (((y::x::t).drop 1).map Info.word) ≠ 0 := by simp [vec]
        simp [Op.tag,selectEval,hw,runChoose,pop,non,rest,Op.act,vec,Info.word,
          runPush,runPair,runInc,runTwo,runPlus,runTimes,runOne,runFirst,runSecond,
          runEq,PR.eval,top,below,decoded,orBit,neqBit,Nat.mul_comm]
        all_goals cases h : x.2 <;> simp [h]

def foldBad : PR 3 := .recN (.proj 1) (opPR (valuePR (.proj 1) (.proj 2)) (.proj 0))

def run (fuel table stack : Nat) : Nat :=
  foldBad.eval (cons fuel (cons table (cons stack Fin.elim0)))

theorem bounded (p : List Op) (s : List Info) (i : Nat) (ok : i ≤ p.length) :
    run i (vec (p.map Op.tag)) (vec (s.map Info.word)) =
      vec ((interpret (p.take i) s).map Info.word) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < p.length := by omega
    let table := vec (p.map Op.tag)
    let start := vec (s.map Info.word)
    let args := cons (run i table start) (cons i (cons table (cons start Fin.elim0)))
    change (opPR (valuePR (.proj 1) (.proj 2)) (.proj 0)).eval args = _
    have w : (valuePR (.proj 1) (.proj 2)).eval args = p[i].tag := by
      rw [valueExact _ _ _ (p.map Op.tag) rfl]
      change ((p.map Op.tag)[i]?).getD 0 = _
      rw [List.getElem?_map,List.getElem?_eq_getElem h]
      rfl
    have v : (PR.proj (0 : Fin 4)).eval args = vec ((interpret (p.take i) s).map Info.word) :=
      ih (by omega)
    rw [opCorrect p[i] (interpret (p.take i) s) _ _ _ w v,List.take_succ_eq_append_getElem h]
    unfold interpret
    rw [List.foldl_append]
    rfl

def callFold {n : Nat} (fuel table : PR n) : PR n :=
  .comp foldBad (Fin.cases fuel (Fin.cases table (fun _ => .zero)))

theorem callFoldEval {n : Nat} (fuel table : PR n) (args : Fin n → Nat) :
    (callFold fuel table).eval args = run (fuel.eval args) (table.eval args) 0 := by
  unfold callFold run
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro a
  exact Fin.cases rfl (fun z => Fin.elim0 z) a

def badgePR : PR 2 := one second (valuePR .zero (callFold (.proj 0) (.proj 1)))

theorem exactBad (a : E) :
    test badgePR (program a).length (vec ((program a).map Op.tag)) = (bad a).toNat := by
  let p := program a
  let args := cons p.length (cons (vec (p.map Op.tag)) Fin.elim0)
  change (one second (valuePR .zero (callFold (.proj 0) (.proj 1)))).eval args = _
  rw [runOne,valueRun,callFoldEval]
  change Aperture.Code.unary second (inspectWord (run p.length (vec (p.map Op.tag)) 0) 0) = _
  have h := bounded p [] p.length (Nat.le_refl _)
  rw [List.take_length] at h
  change run p.length (vec (p.map Op.tag)) 0 = _ at h
  rw [h]
  change Aperture.Code.unary second (inspectWord (vec ((interpret (program a) []).map Info.word)) 0) = _
  rw [programCorrect,inspectVec]
  change Aperture.Code.unary second (Info.word (value a,bad a)) = _
  rw [Info.word,runSecond,decoded]

#print axioms exactBad
end StockIndexedUnifiedPRBadTest
