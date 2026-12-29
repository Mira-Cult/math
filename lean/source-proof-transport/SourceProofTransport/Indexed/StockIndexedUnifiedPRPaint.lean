import SourceProofTransport.Indexed.StockIndexedUnifiedPRScope

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRPaint
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Internal
open StockIndexedUnifiedPRScaffold (vec nodeCode tailPR dropPR lookupPR valuePR valueExact tailVec)
open StockIndexedUnifiedPRScope (scopePR run5 boundWords bindSerial scopeLookupExact)

/-- Canonical finite constructor words. The binder sort and a bound slot
are explicit payload, never a lookup key for a nominal scope. -/
def termWord : E → Nat
  | .p s n => nodeCode 0 [s,n]
  | .slot i => nodeCode 1 [i]
  | .zero => nodeCode 2 []
  | .succ a => nodeCode 3 [termWord a]
  | .add a b => nodeCode 4 [termWord a,termWord b]
  | .mul a b => nodeCode 5 [termWord a,termWord b]
  | .abs s a => nodeCode 6 [s,termWord a]
  | .bot => nodeCode 7 []
  | .eq a b => nodeCode 8 [termWord a,termWord b]
  | .ap a b => nodeCode 9 [termWord a,termWord b]
  | .neg a => nodeCode 10 [termWord a]
  | .conj a b => nodeCode 11 [termWord a,termWord b]
  | .all s a => nodeCode 12 [s,termWord a]

inductive Op where
  | literal (word : Nat)
  | nominal (sort key : Nat)
  | unary (tag : Nat)
  | binder (tag sort : Nat)
  | binary (tag : Nat)

def Op.word : Op → Nat
  | .literal z => encode 0 z
  | .nominal s n => encode 1 (encode (encode s n) (termWord (.p s n)))
  | .unary t => encode 2 t
  | .binder t s => encode 3 (encode t s)
  | .binary t => encode 4 t

def compile : E → List Op
  | .p s n => [.nominal s n]
  | .slot i => [.literal (termWord (.slot i))]
  | .zero => [.literal (termWord .zero)]
  | .succ a => compile a ++ [.unary 3]
  | .add a b => compile a ++ compile b ++ [.binary 4]
  | .mul a b => compile a ++ compile b ++ [.binary 5]
  | .abs s a => compile a ++ [.binder 6 s]
  | .bot => [.literal (termWord .bot)]
  | .eq a b => compile a ++ compile b ++ [.binary 8]
  | .ap a b => compile a ++ compile b ++ [.binary 9]
  | .neg a => compile a ++ [.unary 10]
  | .conj a b => compile a ++ compile b ++ [.binary 11]
  | .all s a => compile a ++ [.binder 12 s]

def Op.perform {k : Nat} (rho : StockScopeReady.Ren k) (op : Op)
    (stk : List Nat) : Option (List Nat) :=
  match op,stk with
  | .literal z, xs => some (z::xs)
  | .nominal s n, xs => some (termWord (StockScopeReady.lookup rho s n)::xs)
  | .unary t, x::xs => some (nodeCode t [x]::xs)
  | .binder t s, x::xs => some (nodeCode t [s,x]::xs)
  | .binary t, y::x::xs => some (nodeCode t [x,y]::xs)
  | _,_ => none

def play {k : Nat} (rho : StockScopeReady.Ren k) (ops : List Op) (stk : List Nat) :
    Option (List Nat) :=
  ops.foldlM (fun xs op => op.perform rho xs) stk

theorem playAppend {k : Nat} (rho : StockScopeReady.Ren k) (xs ys : List Op) (stk : List Nat) :
    play rho (xs++ys) stk = (play rho xs stk).bind (play rho ys) := by
  unfold play
  exact List.foldlM_append

theorem actualPaint {k : Nat} (rho : StockScopeReady.Ren k) (a : E) (stk : List Nat) :
    play rho (compile a) stk = some (termWord (paint (StockScopeReady.lookup rho) a)::stk) := by
  induction a generalizing stk <;>
    simp_all only [compile,paint,termWord,playAppend,Option.bind_some]
  all_goals rfl

def stackWord : Option (List Nat) → Nat
  | none => 0
  | some xs => vec xs + 1

def callScope {n : Nat} (width rho key fallback : PR n) : PR n :=
  .comp scopePR (Fin.cases width (Fin.cases width (Fin.cases rho (Fin.cases key (fun _ => fallback)))))

theorem runScope {n : Nat} (width rho key fallback : PR n) (args : Fin n → Nat) :
    (callScope width rho key fallback).eval args =
      run5 scopePR (width.eval args) (width.eval args) (rho.eval args) (key.eval args) (fallback.eval args) := by
  unfold callScope run5
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro f
  refine Fin.cases rfl ?_ f
  intro z
  refine Fin.cases rfl ?_ z
  intro w
  exact Fin.cases rfl (fun q => Fin.elim0 q) w

def pushPR {n : Nat} (x xs : PR n) : PR n := inc (pair x xs)
def nodePR1 {n : Nat} (tag x : PR n) : PR n := pushPR tag (pushPR x .zero)
def nodePR2 {n : Nat} (tag x y : PR n) : PR n := pushPR tag (pushPR x (pushPR y .zero))
def okPush {n : Nat} (value rest : PR n) : PR n := inc (pushPR value rest)

theorem runPush {n : Nat} (x xs : PR n) (args : Fin n → Nat) :
    (pushPR x xs).eval args = encode (x.eval args) (xs.eval args)+1 := by rw [pushPR,runInc,runPair]

/-- 0 is absent stack, positive words are an actual stack (including
the empty stack). Incorrect arity cannot create a fabricated result. -/
def atomPR {n : Nat} (inst state width roster : PR n) : PR n :=
  let raw := one pred state
  let tag := one first inst
  let data := one second inst
  let top := valuePR .zero raw
  let pop := one tailPR raw
  let next := valuePR (inc .zero) raw
  let rest := one tailPR pop
  let un := chooseZero raw .zero (okPush (nodePR1 data top) pop)
  let bindOne := chooseZero raw .zero (okPush (nodePR2 (one first data) (one second data) top) pop)
  let binary := chooseZero pop .zero (okPush (nodePR2 data next top) rest)
  chooseZero state .zero
    (eqIf tag .zero (okPush data raw)
    (eqIf tag (inc .zero)
      (okPush (callScope width roster (one first data) (one second data)) raw)
    (eqIf tag (inc (inc .zero)) un
    (eqIf tag (inc (inc (inc .zero))) bindOne
    (eqIf tag (inc (inc (inc (inc .zero)))) binary .zero)))))

def Op.tag : Op → Nat
  | .literal _ => 0
  | .nominal _ _ => 1
  | .unary _ => 2
  | .binder _ _ => 3
  | .binary _ => 4

def Op.payload : Op → Nat
  | .literal z => z
  | .nominal s n => encode (encode s n) (termWord (.p s n))
  | .unary t => t
  | .binder t s => encode t s
  | .binary t => t

theorem opEncoded (o : Op) : o.word = encode o.tag o.payload := by cases o <;> rfl

set_option linter.unusedSimpArgs false in
theorem atomExact {k n : Nat} (rho : StockScopeReady.Ren k) (op : Op)
    (stack : Option (List Nat)) (inst state width roster : PR n) (args : Fin n → Nat)
    (a : inst.eval args = op.word) (b : state.eval args = stackWord stack)
    (c : width.eval args = (boundWords termWord rho).length)
    (d : roster.eval args = vec ((boundWords termWord rho).map bindSerial)) :
    (atomPR inst state width roster).eval args =
      stackWord (stack.bind (op.perform rho)) := by
  have tagEq : (one first inst).eval args = op.tag := by
    rw [runOne,runFirst,a,opEncoded,decoded]
  have dataEq : (one second inst).eval args = op.payload := by
    rw [runOne,runSecond,a,opEncoded,decoded]
  have dataL : (one first (one second inst)).eval args = (decode op.payload).1 := by
    rw [runOne,runFirst,dataEq]
  have dataR : (one second (one second inst)).eval args = (decode op.payload).2 := by
    rw [runOne,runSecond,dataEq]
  cases stack with
  | none =>
    unfold atomPR
    rw [runChoose,b]
    rfl
  | some xs =>
    have rawEq : (one pred state).eval args = vec xs := by
      rw [runOne,b,stackWord,runPred,Nat.add_sub_cancel]
    have popEq : (one tailPR (one pred state)).eval args = vec (xs.drop 1) := by
      rw [runOne,rawEq,tailVec]
    have tailEq : (one tailPR (one tailPR (one pred state))).eval args = vec (xs.drop 2) := by
      rw [runOne,popEq,tailVec,List.drop_drop]
    have topEq := valueExact (.zero : PR n) (one pred state) args xs rawEq
    have nextEq := valueExact (inc (.zero : PR n)) (one pred state) args xs rawEq
    change (valuePR (.zero : PR n) (one pred state)).eval args = (xs[0]?).getD 0 at topEq
    have nextEq' : (valuePR (inc (.zero : PR n)) (one pred state)).eval args = (xs[1]?).getD 0 := by
      simpa only [runInc,PR.eval,Nat.zero_add] using nextEq
    unfold atomPR
    dsimp only
    rw [runChoose,b,stackWord,ite_eq_right (by omega)]
    cases op with
    | literal z =>
      simp [runEq,tagEq,Op.tag,runInc,PR.eval,okPush,runPush,dataEq,Op.payload,rawEq,vec,stackWord,Op.perform]
    | nominal s key =>
      simp [runEq,tagEq,Op.tag,runInc,PR.eval,okPush,runPush,runScope,rawEq,c,d,dataL,dataR,Op.payload,
        decoded,StockIndexedUnifiedPRScope.scopeLookupExact,vec,stackWord,Op.perform]
    | unary t =>
      cases xs <;>
        simp [runEq,tagEq,Op.tag,runInc,PR.eval,runChoose,rawEq,vec,Op.perform,stackWord,
          okPush,runPush,nodePR1,dataEq,Op.payload,topEq,popEq,nodeCode]
    | binder t s =>
      cases xs <;>
        simp [runEq,tagEq,Op.tag,runInc,PR.eval,runChoose,rawEq,vec,Op.perform,stackWord,
          okPush,runPush,nodePR2,dataL,dataR,Op.payload,decoded,topEq,popEq,nodeCode]
    | binary t =>
      cases xs with
      | nil => simp [runEq,tagEq,Op.tag,runInc,PR.eval,runChoose,popEq,vec,Op.perform,stackWord]
      | cons y xs =>
        cases xs <;>
          simp [runEq,tagEq,Op.tag,runInc,PR.eval,runChoose,popEq,vec,Op.perform,stackWord,
            okPush,runPush,nodePR2,dataEq,Op.payload,topEq,nextEq',tailEq,nodeCode]

def advancePR : PR 6 :=
  atomPR (valuePR (.proj 1) (.proj 2)) (.proj 0) (.proj 3) (.proj 4)

def paintTapePR : PR 5 := .recN (.proj 3) advancePR

def encodedRoster {k : Nat} (rho : StockScopeReady.Ren k) : Nat :=
  vec ((boundWords termWord rho).map bindSerial)

theorem tapePrefix {k : Nat} (rho : StockScopeReady.Ren k) (ops : List Op) (stk : List Nat)
    (fuel : Nat) (room : fuel ≤ ops.length) :
    run5 paintTapePR fuel (vec (ops.map Op.word)) (boundWords termWord rho).length
        (encodedRoster rho) (stackWord (some stk)) =
      stackWord (play rho (ops.take fuel) stk) := by
  induction fuel with
  | zero => rfl
  | succ f ih =>
    have inRange : f < ops.length := by omega
    let table := vec (ops.map Op.word)
    let width := (boundWords termWord rho).length
    let roster := encodedRoster rho
    let seed := stackWord (some stk)
    let before := run5 paintTapePR f table width roster seed
    let args := cons before (cons f (cons table (cons width (cons roster (cons seed Fin.elim0)))))
    change advancePR.eval args = _
    have opcode : (valuePR (.proj 1) (.proj 2) : PR 6).eval args = (ops[f]).word := by
      rw [valueExact _ _ _ (ops.map Op.word) rfl]
      change ((ops.map Op.word)[f]?).getD 0 = _
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange]
      rfl
    have state : (PR.proj 0 : PR 6).eval args = stackWord (play rho (ops.take f) stk) := ih (by omega)
    rw [advancePR,atomExact rho (ops[f]) (play rho (ops.take f) stk) _ _ _ _ args opcode state rfl rfl]
    rw [List.take_succ_eq_append_getElem inRange,playAppend]
    cases play rho (ops.take f) stk with
    | none => rfl
    | some xs =>
      change stackWord (Op.perform rho ops[f] xs) = stackWord (play rho [ops[f]] xs)
      unfold play
      rw [List.foldlM_cons]
      cases Op.perform rho ops[f] xs <;> rfl

theorem paintPRExact {k : Nat} (rho : StockScopeReady.Ren k) (a : E)
    {G : List Nat} {t : Kind} (checked : a.kind k G = some t) :
    let ops := compile a
    run5 paintTapePR ops.length (vec (ops.map Op.word)) (boundWords termWord rho).length
        (encodedRoster rho) (stackWord (some [])) =
      stackWord (some [termWord (paint (StockScopeReady.lookup rho) a)]) ∧
    (paint (StockScopeReady.lookup rho) a).kind k G = some t := by
  dsimp only
  rw [tapePrefix _ _ _ _ (Nat.le_refl _),List.take_length,actualPaint]
  exact ⟨rfl,StockScopeReady.paint_kind rho checked⟩

#print axioms actualPaint
#print axioms paintPRExact
end StockIndexedUnifiedPRPaint
