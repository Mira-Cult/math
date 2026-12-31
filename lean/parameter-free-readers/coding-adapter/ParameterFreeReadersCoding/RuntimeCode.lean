import ParameterFreeReadersCoding.WordCompare

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.KB

/-- Tagged words, with payloads containing codes of immediate subobjects. -/
def termCode : Term → Nat
  | .var i => pack [0,i]
  | .num n => pack [1,n]
  | .lam t => pack [2,termCode t]
  | .app f x => pack [3,termCode f,termCode x]
  | .gen t => pack [4,termCode t]
  | .spec t => pack [5,termCode t]
  | .draw => pack [6]
  | .recur n z s => pack [7,termCode n,termCode z,termCode s]
  | .prim c t u => pack [8,c,termCode t,termCode u]

mutual
def valueCode : Value → Nat
  | .num n => pack [0,n]
  | .lam t e => pack [1,termCode t,envCode e]
  | .poly t e => pack [2,termCode t,envCode e]
termination_by v => sizeOf v

def envCode : List Value → Nat
  | [] => 0
  | v::e => Aperture.Batch.encode (valueCode v) (envCode e) + 1
termination_by e => sizeOf e
end

def stackCode : Stack → Nat
  | .done => pack [0]
  | .arg t e k => pack [1,termCode t,envCode e,stackCode k]
  | .fn v k => pack [2,valueCode v,stackCode k]
  | .opening k => pack [3,stackCode k]
  | .recN z s e k => pack [4,termCode z,termCode s,envCode e,stackCode k]
  | .recZ n s e k => pack [5,n,termCode s,envCode e,stackCode k]
  | .recS n z k => pack [6,n,valueCode z,stackCode k]
  | .recAt i n z f k => pack [7,i,n,valueCode z,valueCode f,stackCode k]
  | .recNext i n f k => pack [8,i,n,valueCode f,stackCode k]
  | .primL c u e k => pack [9,c,termCode u,envCode e,stackCode k]
  | .primR c a k => pack [10,c,a,stackCode k]

def configCode : Config → Nat
  | .eval t e k => pack [0,termCode t,envCode e,stackCode k]
  | .ret v k => pack [1,valueCode v,stackCode k]
  | .call f v k => pack [2,valueCode f,valueCode v,stackCode k]
  | .loop i n z f k => pack [3,i,n,valueCode z,valueCode f,stackCode k]

def optionCode (c : Option Config) : Nat :=
  match c with
  | none => 0
  | some c => configCode c+1

theorem envCode_nil : envCode []=0 := by rw [envCode]

theorem envCode_cons (v : Value) (e : List Value) :
    envCode (v::e)=Aperture.Batch.encode (valueCode v) (envCode e)+1 := by
  rw [envCode]

theorem envCode_eq_pack (e : List Value) : envCode e=pack (e.map valueCode) := by
  induction e with
  | nil => rw [envCode,List.map_nil,pack]
  | cons v e ih => rw [envCode,List.map_cons,pack,ih]

def constant {n : Nat} : Nat → PR n
  | 0 => .zero
  | k+1 => inc (constant k)

@[simp] theorem constantEval {n : Nat} (k : Nat) (xs : Fin n → Nat) :
    (constant k).eval xs=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constant,runInc,ih]

/-- Build a packed list of PR-expression results. -/
def word {n : Nat} : List (PR n) → PR n
  | [] => .zero
  | x::xs => inc (pair x (word xs))

@[simp] theorem wordEval {n : Nat} (ps : List (PR n)) (xs : Fin n → Nat) :
    (word ps).eval xs=pack (ps.map (fun p => p.eval xs)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [word,pack,runInc,runPair,ih]

def field {n : Nat} (i : Nat) (z : PR n) : PR n := hd (two (iterate tails) (constant i) z)

theorem fieldEval {n : Nat} (i : Nat) (z : PR n) (xs : Fin n → Nat) :
    (field i z).eval xs=((unpack (z.eval xs))[i]?).getD 0 := by
  unfold field
  rw [runHd,runTwo,constantEval]
  rw [← pack_unpack (z.eval xs),dropCode]
  have h (l : List Nat) :
      (Aperture.Batch.decode (pack l - 1)).1 = l.headD 0 := by
    cases l <;> simp [pack,Aperture.Batch.decoded,Aperture.Batch.decode]
  rw [h]
  rw [unpack_pack]
  generalize unpack (z.eval xs) = l
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons a l => exact ih l

end ParameterFreeReaders.Numeric

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.KB

def tag {n} (z : PR n) := field 0 z

def mk {n} (i : Nat) (xs : List (PR n)) : PR n := word (constant i::xs)

@[simp] theorem mkEval {n} (i : Nat) (ps : List (PR n)) (xs : Fin n → Nat) :
    (mk i ps).eval xs=pack (i::ps.map (fun p => p.eval xs)) := by simp [mk]

def switch {n} (t : PR n) : Nat → List (PR n) → PR n
  | _, [] => .zero
  | i, x::xs => eqIf t (constant i) x (switch t (i+1) xs)

theorem switchEval {n} (t : PR n) (i : Nat) (ps : List (PR n)) (xs : Fin n → Nat) :
    (switch t i ps).eval xs =
      if t.eval xs<i then 0 else
        ((ps[t.eval xs-i]?).map (fun p => p.eval xs)).getD 0 := by
  induction ps generalizing i with
  | nil => simp [switch,PR.eval]
  | cons p ps ih =>
    rw [switch,runEq,constantEval,ih]
    by_cases h : t.eval xs=i
    · simp [h]
    · by_cases hl : t.eval xs<i
      · simp [h,hl,show t.eval xs<i+1 by omega]
      · have he : t.eval xs-i=(t.eval xs-(i+1))+1 := by omega
        simp [h,hl,show ¬ t.eval xs<i+1 by omega,he]

def three {n} (f : PR 3) (a b c : PR n) : PR n :=
  .comp f (Fin.cases a (Fin.cases b (fun _ => c)))

theorem runThree {n} (f : PR 3) (a b c : PR n) (xs : Fin n → Nat) :
    (three f a b c).eval xs =
      f.eval (cons (a.eval xs) (cons (b.eval xs) (cons (c.eval xs) Fin.elim0))) := by
  unfold three
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) i <;> rfl

def dispatch (p : PR 3) : Op := fun c a b =>
  p.eval (cons c (cons a (cons b Fin.elim0)))

def evalPR {n} (t e k : PR n) := inc (mk 0 [t,e,k])
def retPR {n} (v k : PR n) := inc (mk 1 [v,k])
def callPR {n} (f v k : PR n) := inc (mk 2 [f,v,k])
def loopPR {n} (i n' z f k : PR n) := inc (mk 3 [i,n',z,f,k])
def numPR {n} (v : PR n) := mk 0 [v]

/-- All private/draw cases of the actual reader evaluator as literal
primitive-recursive expressions. State *input* is the raw configuration
code, and output is the option code (zero or successor of configuration).
The primitive family is supplied by one literal PR3 dispatcher. -/
def runtimePR (p : PR 3) : PR 2 :=
  let c : PR 2 := .proj 0
  let d : PR 2 := .proj 1
  let t := field 1 c
  let e := field 2 c
  let k := field 3 c
  let f1 := field 1 t
  let f2 := field 2 t
  let f3 := field 3 t
  let tail := two (iterate tails) f1 e
  let evaluation := switch (tag t) 0 [
    chooseZero tail .zero (retPR (hd tail) k),
    retPR (numPR f1) k,
    retPR (mk 1 [f1,e]) k,
    evalPR f1 e (mk 1 [f2,e,k]),
    retPR (mk 2 [f1,e]) k,
    evalPR f1 e (mk 3 [k]),
    retPR (numPR d) k,
    evalPR f1 e (mk 4 [f2,f3,e,k]),
    evalPR f2 e (mk 9 [f1,f3,e,k])]
  let v := t
  let q := e
  let q1 := field 1 q
  let q2 := field 2 q
  let q3 := field 3 q
  let q4 := field 4 q
  let q5 := field 5 q
  let guard := fun (a : Nat) (z : PR 2) => eqIf (tag v) (constant a) z .zero
  let returning := switch (tag q) 0 [
    .zero,
    evalPR q1 q2 (mk 2 [v,q3]),
    callPR q1 v q2,
    guard 2 (evalPR f1 f2 q1),
    guard 0 (evalPR q1 q3 (mk 5 [f1,q2,q3,q4])),
    evalPR q2 q3 (mk 6 [q1,v,q4]),
    loopPR .zero q1 q2 v q3,
    callPR v q3 (mk 8 [q1,q2,q4,q5]),
    loopPR (inc q1) q2 v q3 q4,
    guard 0 (evalPR q2 q3 (mk 10 [q1,f1,q4])),
    guard 0 (retPR (numPR (three p q1 q2 f1)) q3)]
  let calling := guard 1 (evalPR f1 (inc (pair e f2)) k)
  let looping :=
    let z := field 3 c
    let f := field 4 c
    let k' := field 5 c
    chooseZero e (retPR z k') (callPR f (numPR t) (mk 7 [t,one pred e,z,f,k']))
  let privateResult := switch (tag c) 0 [evaluation,returning,calling,looping]
  eqIf (tag c) .zero (eqIf (tag t) (constant 6) evaluation (chooseZero d privateResult .zero))
    (chooseZero d privateResult .zero)

end ParameterFreeReaders.Numeric

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code Aperture.KB

@[simp] theorem evalProj0 (n i : Nat) :
    (PR.proj (0 : Fin 2)).eval (cons n (cons i Fin.elim0))=n := rfl
@[simp] theorem evalProj1 (n i : Nat) :
    (PR.proj (1 : Fin 2)).eval (cons n (cons i Fin.elim0))=i := rfl
@[simp] theorem evalZero {n} (xs : Fin n → Nat) :
    (PR.zero : PR n).eval xs=0 := rfl

theorem envLookupCode (e : List Value) (j : Nat) (k : Stack) :
    (if pack (List.drop j (List.map valueCode e))=0 then 0
    else pack [1,(Aperture.Batch.decode (pack (List.drop j (List.map valueCode e))-1)).1,stackCode k]+1) =
    optionCode ((e[j]?).map (fun v => Config.ret v k)) := by
  induction j generalizing e with
  | zero =>
    cases e with
    | nil => simp [pack,optionCode]
    | cons v vs =>
      simp [pack,Aperture.Batch.decoded,optionCode,configCode]
  | succ j ih =>
    cases e with
    | nil => simp [pack,optionCode]
    | cons v vs => exact ih vs

macro "runtime_simp" : tactic => `(tactic|
  (simp [configCode,termCode,valueCode,stackCode,unpack_pack,next,privateNext,optionCode,
    evalPR,retPR,callPR,loopPR,numPR,runInc,switchEval,fieldEval,runChoose,runEq,
    runTwo,runThree,constantEval,dispatch,tag,envCode_eq_pack,dropCode,runHd,runPair,runOne,runPred]
   <;> try split <;> simp_all [valueCode,stackCode,envCode_eq_pack,pack,configCode]))

theorem runtimeExact (p : PR 3) (c : Config) (i : Nat) :
    test (runtimePR p) (configCode c) i = optionCode (next (dispatch p) c i) := by
  change (runtimePR p).eval (cons (configCode c) (cons i Fin.elim0)) = _
  unfold runtimePR
  cases c with
  | eval t e k =>
    cases t with
    | var j =>
      simp [configCode,termCode,unpack_pack,next,privateNext,evalPR,retPR,runInc,
        switchEval,fieldEval,runChoose,runEq,runTwo,tag,envCode_eq_pack,dropCode,runHd]
      by_cases hi : i=0
      · simpa [hi] using envLookupCode e j k
      · simp [hi,optionCode]
    | _ => runtime_simp
  | ret v k => cases v <;> cases k <;> runtime_simp
  | call f v k => cases f <;> runtime_simp
  | loop j n z f k => cases n <;> runtime_simp

end ParameterFreeReaders.Numeric
