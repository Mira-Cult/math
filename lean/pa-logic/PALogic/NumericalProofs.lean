import PALogic.CertificateCode
import ArithmeticCoding.ProgramDecode
import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.Numeric

/-! Search terms · Hilbert PA proof encoder | course-of-values primitive recursion |
height-free syntax | data reification | all-input proof family

The proof wire format omits heights and puts child references first.
The other input format is a pair of schematic arithmetic rules with numerical
parameters. Neither input carries a target proof or a correctness oracle. -/
set_option autoImplicit false

namespace PALogic.Spec.PA.NumericalProofs
open PALogic.Spec.PA.NumericSyntax (encodeTerm encodeFormula)
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Index (encode_le_left encode_le_right)

/-- The three kinds of tagged records have respectively two, one or no
subtrees. The payload of an axiom is its ordinary word of syntax fields. -/
def record (tag payload : Nat) := encode payload tag + 1

def tree : Certificate → Nat
  | .mp p q a b => record 0 (encode (encode (tree a) (tree b)) (encode (encodeFormula p) (encodeFormula q)))
  | .gen x p a => record 1 (encode (tree a) (encode x (encodeFormula p)))
  | .k1 p q => record 2 (pack [encodeFormula p, encodeFormula q])
  | .k2 p q r => record 3 (pack [encodeFormula p, encodeFormula q, encodeFormula r])
  | .k3 p q => record 4 (pack [encodeFormula p, encodeFormula q])
  | .allDist x p q => record 5 (pack [x, encodeFormula p, encodeFormula q])
  | .allVacuous x p => record 6 (pack [x, encodeFormula p])
  | .allElim x t p => record 7 (pack [x, encodeTerm t, encodeFormula p])
  | .eqRefl t => record 8 (pack [encodeTerm t])
  | .eqSubst x t u p => record 9 (pack [x, encodeTerm t, encodeTerm u, encodeFormula p])
  | .pa1 t => record 10 (pack [encodeTerm t])
  | .pa2 t u => record 11 (pack [encodeTerm t, encodeTerm u])
  | .pa3 t => record 12 (pack [encodeTerm t])
  | .pa4 t u => record 13 (pack [encodeTerm t, encodeTerm u])
  | .pa5 t => record 14 (pack [encodeTerm t])
  | .pa6 t u => record 15 (pack [encodeTerm t, encodeTerm u])
  | .ltZero t => record 16 (pack [encodeTerm t])
  | .ltSucc t u => record 17 (pack [encodeTerm t, encodeTerm u])
  | .ind x p => record 18 (pack [x, encodeFormula p])

variable {n : Nat}

def fields : List (PR n) → PR n
  | [] => .zero
  | t :: ts => inc (pair t (fields ts))

theorem fieldsValue (ts : List (PR n)) (xs) :
    (fields ts).eval xs = pack (ts.map fun t => t.eval xs) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [fields, runInc, runPair, ih, List.map_cons, pack]

def bigger (x y : PR n) := ltIf x y y x

theorem biggerValue (x y : PR n) (xs) :
    (bigger x y).eval xs = max (x.eval xs) (y.eval xs) := by
  rw [bigger,runLt]
  split <;> omega

def joinMP (p q a b : PR n) :=
  pair (inc (bigger (one first a) (one first b)))
    (pair (constant 0) (fields [p,q,one second a,one second b]))

def joinGen (x p a : PR n) :=
  pair (inc (one first a)) (pair (constant 1) (fields [x,p,one second a]))

theorem joinMPValue (p q a b : PR n) (xs) :
    (joinMP p q a b).eval xs =
      encode (max (decode (a.eval xs)).1 (decode (b.eval xs)).1 + 1)
        (encode 0 (pack [p.eval xs,q.eval xs,(decode (a.eval xs)).2,(decode (b.eval xs)).2])) := by
  simp only [joinMP,runPair,runInc,biggerValue,runOne,runFirst,fieldsValue,runConstant,
    List.map_cons,List.map_nil,runSecond]

theorem joinGenValue (x p a : PR n) (xs) :
    (joinGen x p a).eval xs =
      encode ((decode (a.eval xs)).1 + 1)
        (encode 1 (pack [x.eval xs,p.eval xs,(decode (a.eval xs)).2])) := by
  simp only [joinGen,runPair,runInc,runOne,runFirst,fieldsValue,runConstant,
    List.map_cons,List.map_nil,runSecond]

/-- Recursively recover both the exact height and full certificate
body from the already computed translations of earlier records. -/
def step : PR 2 :=
  let i := PR.proj (0 : Fin 2)
  let s := PR.proj (1 : Fin 2)
  let z := one pred i
  let t := one second z
  let d := one first z
  let kids := one first d
  let args := one second d
  let x := one first args
  let y := one second args
  eqIf t (constant 0) (joinMP x y (lookupPrev s i (one first kids)) (lookupPrev s i (one second kids)))
    (eqIf t (constant 1) (joinGen x y (lookupPrev s i kids))
      (pair (constant 1) (pair t d)))

def recode : PR 1 := coursePR step

def prior (s : PR 2) (i k : Nat) :=
  ((valueTable s i)[i-1-k]?).getD 0

theorem prior_value (s : PR 2) {k i : Nat} (h : k < i) :
    prior s i k = unary (coursePR s) k := by
  rw [prior, valueTableLookup _ _ _ h, coursePRExact]
  rfl

private theorem rightEntry (x y : Nat) :
    Fin.cases x (cons y Fin.elim0) (1 : Fin 2) = y := rfl

private theorem runRecord (tag payload : Nat) :
    unary recode (record tag payload) =
    let i := record tag payload
    let c := (decode payload).1
    let x := (decode (decode payload).2).1
    let y := (decode (decode payload).2).2
    let a := prior step i (decode c).1
    let b := prior step i (decode c).2
    let u := prior step i c
    if tag = 0 then
      encode (max (decode a).1 (decode b).1 + 1)
        (encode 0 (pack [x,y,(decode a).2,(decode b).2]))
    else if tag = 1 then
      encode ((decode u).1 + 1) (encode 1 (pack [x,y,(decode u).2]))
    else encode 1 (encode tag payload) := by
  rw [recode,coursePRExact]
  unfold test
  conv => lhs; arg 1; unfold step
  simp only [runEq,joinMPValue,joinGenValue,runConstant,runPair,lookupPrevExact,runOne,runPred,
    runFirst,runSecond, PR.eval,cons,Fin.cases_zero,rightEntry,unpack_pack,record,
    Nat.add_sub_cancel,decoded,prior]

theorem recode_tree (c : Certificate) : unary recode (tree c) = c.encode := by
  induction c with
  | mp p q a b ha hb =>
    let k := encode (tree a) (tree b)
    let d := encode k (encode (encodeFormula p) (encodeFormula q))
    have upper : k < record 0 d := Nat.lt_succ_of_le
      (Nat.le_trans (encode_le_left k _) (encode_le_left d _))
    have h₁ := prior_value step (Nat.lt_of_le_of_lt (encode_le_left (tree a) (tree b)) upper)
    have h₂ := prior_value step (Nat.lt_of_le_of_lt (encode_le_right (tree a) (tree b)) upper)
    dsimp only [d,k] at h₁ h₂
    unfold recode at ha hb
    simp only [tree,runRecord,decoded,ite_true,h₁,h₂,ha,hb,Certificate.encode,
      Certificate.height,Certificate.code,NumericSyntax.pair]
  | gen x p a ha =>
    let d := encode (tree a) (encode x (encodeFormula p))
    have upper : tree a < record 1 d := Nat.lt_succ_of_le
      (Nat.le_trans (encode_le_left (tree a) _) (encode_le_left d _))
    dsimp only [d] at upper
    unfold recode at ha
    simp only [tree,runRecord,decoded,prior_value step upper,ha,Certificate.encode,
      Certificate.height,Certificate.code,NumericSyntax.pair,Nat.reduceEqDiff,ite_false,ite_true]
  | _ => simp [tree,runRecord,Certificate.encode,Certificate.height,Certificate.code,NumericSyntax.pair]

def parse (n : Nat) : Option Certificate := do
  let c ← Certificate.decode (unary recode n)
  if tree c = n then some c else none

theorem parse_tree (c : Certificate) : parse (tree c) = some c := by
  simp [parse,recode_tree]

theorem tree_of_parse {n : Nat} {c : Certificate} (h : parse n = some c) : tree c = n := by
  unfold parse at h
  cases e : Certificate.decode (unary recode n) with
  | none => simp [e] at h
  | some a =>
    by_cases ha : tree a = n
    · simp [e,ha] at h
      exact h ▸ ha
    · simp [e,ha] at h

/- The compact derivation language below has no formula annotations, target
rule tags or proof heights. Its variables need not be closed at the root.
For example closing variable x in the first rule gives the PA proof of
∀ x, x + S(n) = S(x + n), for arbitrary numerals n. -/
inductive Script where
  | plus (x m : Nat)
  | times (x m : Nat)
  | bind (x : Nat) (child : Script)

namespace Script

def goal : Script → Form
  | .plus x m => .eq (.add (.var x) (.succ (.num m))) (.succ (.add (.var x) (.num m)))
  | .times x m => .eq (.mul (.var x) (.succ (.num m))) (.add (.mul (.var x) (.num m)) (.var x))
  | .bind x s => .all x s.goal

def proof : Script → Certificate
  | .plus x m => .pa4 (.var x) (.num m)
  | .times x m => .pa6 (.var x) (.num m)
  | .bind x s => .gen x s.goal s.proof

theorem sound (s : Script) : s.proof.Accepts s.goal := by
  induction s with
  | plus | times => exact ⟨trivial,rfl⟩
  | bind x s h => exact ⟨h,rfl⟩

def code : Script → Nat
  | .plus x m => record 0 (encode x m)
  | .times x m => record 1 (encode x m)
  | .bind x s => record 2 (encode x s.code)

theorem childLess (x m : Nat) : m < record 2 (encode x m) :=
  Nat.lt_succ_of_le (Nat.le_trans (encode_le_right x m) (encode_le_left _ _))

private theorem smaller (i : Nat) : (decode (decode i).1).2 < i+1 := by
  have h := encode_le_right (decode (decode i).1).1 (decode (decode i).1).2
  have k := encode_le_left (decode i).1 (decode i).2
  rw [encoded] at h k
  exact Nat.lt_succ_of_le (Nat.le_trans h k)

def read : Nat → Option Script
  | 0 => none
  | i+1 =>
    let x := (decode (decode i).1).1
    let m := (decode (decode i).1).2
    let k := (decode i).2
    if k=0 then some (.plus x m) else
    if k=1 then some (.times x m) else
    if k=2 then (read m).map (.bind x) else none
termination_by j => j
decreasing_by exact smaller _

theorem readRecord (k x m : Nat) :
    read (record k (encode x m)) =
      (if k=0 then some (.plus x m) else
       if k=1 then some (.times x m) else
       if k=2 then (read m).map (.bind x) else none) := by
  rw [record,read]
  simp only [decoded]

theorem readCode (s : Script) : read s.code = some s := by
  induction s <;> simp_all [code,readRecord]

theorem decompose (n : Nat) : ∃ k x m, n+1 = record k (encode x m) :=
  ⟨(decode n).2, (decode (decode n).1).1, (decode (decode n).1).2, by rw [record,encoded,encoded]⟩

theorem canonical (n : Nat) (s : Script) (h : read n = some s) : s.code = n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [read] at h
    | succ n =>
      obtain ⟨k,x,m,e⟩ := decompose n
      rw [e,readRecord] at h
      rw [e]
      split at h
      · next eq => subst k; cases h; rfl
      · split at h
        · next eq => subst k; cases h; rfl
        · split at h
          · next eq =>
            subst k
            obtain ⟨a,h₁,h₂⟩ := Option.map_eq_some_iff.mp h
            rw [← h₂,code,ih m (e.symm ▸ childLess x m) a h₁]
          · contradiction

end Script

/- Primitive-recursive syntax constructors for exact-height numerals, terms
and formulas. Each input to a constructor carries its own local height. -/
open PALogic.Spec.PA.NumericSyntax (termCode termHeight formCode formHeight)

def numeralBody : PR 1 := .recN (pair (constant 1) (constant 0))
  (pair (constant 2) (.proj 0))

theorem numeralBodyExact (m : Nat) : unary numeralBody m = termCode (.num m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pair (constant 2) (.proj 0) : PR 2).eval
      (cons (unary numeralBody m) (cons m Fin.elim0)) = _
    rw [runPair, runConstant, ih]
    rfl

theorem numeralHeight (m : Nat) : termHeight (.num m) = m + 1 := by
  induction m <;> simp_all [Term.num,termHeight]

def numeral (m : PR n) := pair (inc m) (one numeralBody m)

theorem numeralExact (m : PR n) (xs) :
    (numeral m).eval xs = encodeTerm (.num (m.eval xs)) := by
  rw [numeral,runPair,runInc,runOne,numeralBodyExact,encodeTerm,numeralHeight]

def variableTerm (x : PR n) := pair (constant 1) (pair (constant 0) x)

theorem variableExact (x : PR n) (xs) :
    (variableTerm x).eval xs = encodeTerm (.var (x.eval xs)) := by
  rw [variableTerm,runPair,runPair,runConstant,runConstant]
  rfl

def successor (a : PR n) := pair (inc (one first a)) (pair (constant 2) (one second a))

theorem successorExact (a : PR n) (xs) (t : Term) (h : a.eval xs = encodeTerm t) :
    (successor a).eval xs = encodeTerm (.succ t) := by
  simp only [successor,runPair,runInc,runConstant,runOne,runFirst,runSecond,h,
    encodeTerm,NumericSyntax.pair,decoded,termCode,termHeight]

def binary (k : Nat) (a b : PR n) :=
  pair (inc (bigger (one first a) (one first b)))
    (pair (constant k) (pair (one second a) (one second b)))

private theorem binaryExact (k : Nat) (a b : PR n) (xs) (t u : Term)
    (h : a.eval xs = encodeTerm t) (g : b.eval xs = encodeTerm u) :
    (binary k a b).eval xs = encode (max (termHeight t) (termHeight u)+1)
      (encode k (encode (termCode t) (termCode u))) := by
  simp only [binary,runPair,runInc,biggerValue,runOne,runFirst,runSecond,h,g,
    encodeTerm,NumericSyntax.pair,decoded,runConstant]

private theorem addExact (a b : PR n) (xs) (t u : Term)
    (h : a.eval xs = encodeTerm t) (g : b.eval xs = encodeTerm u) :
    (binary 3 a b).eval xs = encodeTerm (.add t u) := binaryExact 3 a b xs t u h g

private theorem mulExact (a b : PR n) (xs) (t u : Term)
    (h : a.eval xs = encodeTerm t) (g : b.eval xs = encodeTerm u) :
    (binary 4 a b).eval xs = encodeTerm (.mul t u) := binaryExact 4 a b xs t u h g

private theorem equalityExact (a b : PR n) (xs) (t u : Term)
    (h : a.eval xs = encodeTerm t) (g : b.eval xs = encodeTerm u) :
    (binary 0 a b).eval xs = encodeFormula (.eq t u) := binaryExact 0 a b xs t u h g

def entry (s : Script) := encode (encodeFormula s.goal) s.proof.encode + 1

def baseInstruction (mul : Bool) (x m : PR n) :=
  let t := variableTerm x
  let u := numeral m
  let k := if mul then 4 else 3
  let lhs := binary k t (successor u)
  let rhs := if mul then binary 3 (binary k t u) t else successor (binary k t u)
  let ax := pair (constant 1) (pair (constant (if mul then 15 else 13)) (fields [t,u]))
  inc (pair (binary 0 lhs rhs) ax)

theorem plusExact (x m : PR n) (xs) :
    (baseInstruction false x m).eval xs = entry (.plus (x.eval xs) (m.eval xs)) := by
  have h := variableExact x xs
  have g := numeralExact m xs
  have hn := successorExact _ _ _ g
  have hc := addExact _ _ _ _ _ h g
  have hf := equalityExact _ _ _ _ _ (addExact _ _ _ _ _ h hn) (successorExact _ _ _ hc)
  simp only [baseInstruction,Bool.false_eq_true,ite_false,runInc,runPair,hf,runConstant,
    fieldsValue,List.map_cons,List.map_nil,h,g]
  rfl

theorem timesExact (x m : PR n) (xs) :
    (baseInstruction true x m).eval xs = entry (.times (x.eval xs) (m.eval xs)) := by
  have h := variableExact x xs
  have g := numeralExact m xs
  have hn := successorExact _ _ _ g
  have hc := mulExact _ _ _ _ _ h g
  have hf := equalityExact _ _ _ _ _ (mulExact _ _ _ _ _ h hn) (addExact _ _ _ _ _ hc h)
  simp only [baseInstruction,ite_true,runInc,runPair,hf,runConstant,
    fieldsValue,List.map_cons,List.map_nil,h,g]
  rfl

/-- Propagate a malformed child or bind its exact computed judgment. -/
def extend (x r : Nat) :=
  let g := (decode (r-1)).1
  let c := (decode (r-1)).2
  if r = 0 then 0 else encode
    (encode ((decode g).1+1) (encode 5 (encode x (decode g).2)))
    (encode ((decode c).1+1) (encode 1 (pack [x,g,(decode c).2]))) + 1

theorem extendExact (x : Nat) (s : Script) : extend x (entry s) = entry (.bind x s) := by
  simp only [extend,entry,Nat.add_sub_cancel,decoded,Nat.succ_ne_zero,ite_false,
    Script.goal,Script.proof,encodeFormula,NumericSyntax.pair,formHeight,formCode,
    Certificate.encode,Certificate.height,Certificate.code]

def applyBinder (x r : PR n) :=
  let g := one first (one pred r)
  let c := one second (one pred r)
  let f := pair (inc (one first g)) (pair (constant 5) (pair x (one second g)))
  chooseZero r (constant 0) (inc (pair f (joinGen x g c)))

theorem applyBinderValue (x r : PR n) (xs) :
    (applyBinder x r).eval xs = extend (x.eval xs) (r.eval xs) := by
  simp only [applyBinder,runChoose,runConstant,runInc,runPair,joinGenValue,
    runOne,runFirst,runSecond,runPred,extend]

def produceStep : PR 2 :=
  let i := PR.proj (0 : Fin 2)
  let t := one second (one pred i)
  let d := one first (one pred i)
  let x := one first d
  let m := one second d
  chooseZero i (constant 0)
    (eqIf t (constant 0) (baseInstruction false x m)
      (eqIf t (constant 1) (baseInstruction true x m)
        (eqIf t (constant 2) (applyBinder x (lookupPrev (.proj 1) i m)) (constant 0))))

def output : Option Script → Nat
  | none => 0
  | some s => entry s

theorem emitZero : unary (coursePR produceStep) 0 = 0 := by
  rw [coursePRExact]
  unfold test
  conv => lhs; arg 1; unfold produceStep
  rw [runChoose,runConstant]
  rfl

theorem emitRecord (k x m : Nat) :
    unary (coursePR produceStep) (record k (encode x m)) =
      if k=0 then entry (.plus x m) else
      if k=1 then entry (.times x m) else
      if k=2 then extend x (prior produceStep (record k (encode x m)) m) else 0 := by
  rw [coursePRExact]
  unfold test
  conv => lhs; arg 1; unfold produceStep
  simp only [runChoose,runEq,runConstant,plusExact,timesExact,applyBinderValue,
    lookupPrevExact,runOne,runPred,runFirst,runSecond, PR.eval,cons,Fin.cases_zero,
    rightEntry,unpack_pack,record,Nat.add_sub_cancel,decoded,prior,Nat.succ_ne_zero,ite_false]

theorem produceAll (i : Nat) :
    unary (coursePR produceStep) i = output (Script.read i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rw [emitZero, Script.read]; rfl
    | succ i =>
      obtain ⟨k,x,m,e⟩ := Script.decompose i
      rw [e,emitRecord,Script.readRecord]
      by_cases h₀ : k = 0
      · rw [ite_eq_left h₀,ite_eq_left h₀]; rfl
      rw [ite_eq_right h₀,ite_eq_right h₀]
      by_cases h₁ : k = 1
      · rw [ite_eq_left h₁,ite_eq_left h₁]; rfl
      rw [ite_eq_right h₁,ite_eq_right h₁]
      by_cases h₂ : k = 2
      · rw [ite_eq_left h₂,ite_eq_left h₂]
        subst k
        rw [prior_value _ (Script.childLess x m), ih m (e.symm ▸ Script.childLess x m)]
        cases Script.read m with
        | none => rfl
        | some s => exact extendExact x s
      · rw [ite_eq_right h₂,ite_eq_right h₂]; rfl

/-- Discard the auxiliary judgment, but preserve the failure tag. -/
def program : PR 1 :=
  let r := coursePR produceStep
  chooseZero r (constant 0) (inc (one second (one pred r)))

theorem programExact (i : Nat) : unary program i =
    ((Script.read i).map fun s => s.proof.encode + 1).getD 0 := by
  unfold unary program
  rw [runChoose,runConstant,runInc,runOne,runSecond,runOne,runPred]
  change (if unary (coursePR produceStep) i = 0 then 0 else
    (decode (unary (coursePR produceStep) i - 1)).2 + 1) = _
  rw [produceAll]
  cases Script.read i with
  | none => rfl
  | some s =>
    simp only [output,entry,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,decoded]
    rfl

end PALogic.Spec.PA.NumericalProofs
