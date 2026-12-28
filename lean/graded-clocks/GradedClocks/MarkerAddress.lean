import GradedClocks.Internal.ApertureKB

namespace Aperture.MarkerAddress
open Bridge

/-- The accepted macro status is zero on rejection, otherwise successor
    of the numerical quiet endpoint. The schedule is itself PR. -/
structure Interface where
  macroCode : PR 3
  schedule : PR 1

def status (M : Interface) (q i c : Nat) : Nat :=
  M.macroCode.eval (cons q (cons (M.schedule.eval (cons i Fin.elim0))
    (cons c Fin.elim0)))

abbrev Receipt := Nat × Nat
abbrev Path := List Receipt

def indexWord (p : Path) : KB.Word := p.map Prod.fst

/-- Canonicality adds only a bounded test on smaller receipt codes. -/
def accepts (M : Interface) (q : Nat) (r : Receipt) : Bool :=
  status M q r.1 r.2 != 0 &&
    (List.range r.2).all (fun c => status M q r.1 c == 0)

def check (M : Interface) (q : Nat) : Path → Option Nat
  | [] => some q
  | r :: rs => if accepts M q r then
      check M (status M q r.1 r.2 - 1) rs else none

theorem check_append (M : Interface) (q : Nat) (p s : Path) :
    check M q (p ++ s) =
      (check M q p).bind (fun t => check M t s) := by
  induction p generalizing q with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, check]
    split <;> simp_all

def valid (M : Interface) (q : Nat) (p : Path) : Bool :=
  (check M q p).isSome

def before (M : Interface) (q : Nat) (p s : Path) : Bool :=
  valid M q p && valid M q s &&
    KB.before (indexWord p) (indexWord s)

theorem step (M : Interface) (q t : Nat) (p : Path) (r : Receipt)
    (h : check M q p = some t)
    (hr : accepts M t r = true) :
    check M q (p ++ [r]) = some (status M t r.1 r.2 - 1) ∧
    before M q (p ++ [r]) p = true := by
  have hs : check M q (p ++ [r]) =
      some (status M t r.1 r.2 - 1) := by
    rw [check_append,h]
    simp [check, hr]
  refine ⟨hs, ?_⟩
  simp [before,valid,h,hs,indexWord,KB.earlierExtension]

/-- The least accepted receipt for a specified index, if it exists,
    is unique, independently of any normalization or WF premise. -/
theorem canonicalReceipt (M : Interface) (q i a b : Nat)
    (ha : accepts M q (i,a) = true)
    (hb : accepts M q (i,b) = true) : a = b := by
  simp [accepts,List.all_eq_true] at ha hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim (ha.1 (hb.2 a h))
  · exact h
  · exact False.elim (hb.1 (ha.2 b h))

/-- The entire canonical receipt path is uniquely determined by the
    index address, among successfully checked paths. -/
theorem canonicalPath (M : Interface) (q : Nat) (p s : Path)
    (hp : valid M q p = true) (hs : valid M q s = true)
    (hi : indexWord p = indexWord s) : p = s := by
  induction p generalizing q s with
  | nil => cases s <;> simp_all [indexWord]
  | cons r p ih =>
    cases s with
    | nil => simp [indexWord] at hi
    | cons v s =>
      rcases r with ⟨i,a⟩
      rcases v with ⟨j,b⟩
      simp [indexWord] at hi
      obtain ⟨rfl,ht⟩ := hi
      have ha : accepts M q (i,a) = true := by
        cases h : accepts M q (i,a) <;> simp_all [valid,check]
      have hb : accepts M q (i,b) = true := by
        cases h : accepts M q (i,b) <;> simp_all [valid,check]
      have e := canonicalReceipt M q i a b ha hb
      subst b
      have hp' : valid M (status M q i a - 1) p = true := by
        simpa [valid,check,ha] using hp
      have hs' : valid M (status M q i a - 1) s = true := by
        simpa [valid,check,ha] using hs
      rw [ih _ _ hp' hs' ht]

/-- The shared bijective word coding is used without any custom
    decoder or serialization library. Two codes below 2 name the seed. -/
def encodePath (p : Path) : Nat :=
  KB.pack (p.map (fun r => Batch.encode r.1 r.2)) + 2

def decodePath (n : Nat) : Path :=
  (KB.unpack (n-2)).map Batch.decode

theorem pathRoundtrip (p : Path) : decodePath (encodePath p) = p := by
  simp only [decodePath,encodePath,Nat.add_sub_cancel,KB.unpack_pack,List.map_map]
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp [Function.comp_def,Batch.decoded]

def validCode (M : Interface) (q n : Nat) : Bool :=
  n < 2 || valid M q (decodePath n)

def beforeCode (M : Interface) (q a b : Nat) : Bool :=
  if validCode M q a then
    if validCode M q b then
      if a < 2 then a < b
      else if b < 2 then false
      else KB.before (indexWord (decodePath a)) (indexWord (decodePath b))
    else false
  else validCode M q b || a < b

theorem numericStep (M : Interface) (q t : Nat) (p : Path) (r : Receipt)
    (h : check M q p = some t) (hr : accepts M t r = true) :
    beforeCode M q (encodePath (p ++ [r])) (encodePath p) = true := by
  obtain ⟨hs,hb⟩ := step M q t p r h hr
  have e (v : Path) : ¬ encodePath v < 2 := by simp [encodePath]
  simp only [beforeCode,validCode,pathRoundtrip,e,decide_false, Bool.false_or,
    valid,h,hs,Option.isSome_some,ite_true,ite_false]
  simp [indexWord,KB.earlierExtension]

theorem numberRoundtrip (n : Nat) (h : 2 ≤ n) :
    encodePath (decodePath n) = n := by
  unfold encodePath decodePath
  have e (w : KB.Word) :
      ((w.map Batch.decode).map (fun r => Batch.encode r.1 r.2)) = w := by
    induction w <;> simp_all [Batch.encoded]
  rw [e,KB.pack_unpack]
  omega

theorem beforeCode_irrefl (M : Interface) (q a : Nat) :
    beforeCode M q a a = false := by
  cases h : validCode M q a <;> simp [beforeCode,h,KB.irr]

theorem validCode_seed (M : Interface) (q a : Nat) (h : a < 2) :
    validCode M q a = true := by simp [validCode,h]

theorem codeEq_of_index (M : Interface) (q a b : Nat)
    (ha : validCode M q a = true) (hb : validCode M q b = true)
    (hca : ¬ a < 2) (hcb : ¬ b < 2)
    (hi : indexWord (decodePath a) = indexWord (decodePath b)) :
    a = b := by
  have hpa : valid M q (decodePath a) = true := by simpa [validCode,hca] using ha
  have hpb : valid M q (decodePath b) = true := by simpa [validCode,hcb] using hb
  have e := canonicalPath M q _ _ hpa hpb hi
  simpa [numberRoundtrip a (by omega),numberRoundtrip b (by omega)] using congrArg encodePath e

theorem beforeCode_linear (M : Interface) (q a b : Nat) :
    a = b ∨ beforeCode M q a b = true ∨ beforeCode M q b a = true := by
  cases ha : validCode M q a <;> cases hb : validCode M q b <;>
    simp [beforeCode,ha,hb]
  · omega
  · by_cases hca : a < 2 <;> by_cases hcb : b < 2 <;>
      simp [hca,hcb] <;> try omega
    exact KB.linear _ _ |>.elim
      (fun h => Or.inl (codeEq_of_index M q a b ha hb hca hcb h))
      (fun h => h.elim (fun h => Or.inr (Or.inl ⟨by omega,h⟩))
        (fun h => Or.inr (Or.inr ⟨by omega,h⟩)))

theorem beforeCode_trans (M : Interface) (q a b c : Nat)
    (hab : beforeCode M q a b = true)
    (hbc : beforeCode M q b c = true) :
    beforeCode M q a c = true := by
  cases ha : validCode M q a <;> cases hb : validCode M q b <;>
    cases hc : validCode M q c <;> simp_all [beforeCode]
  · omega
  · by_cases hca : a < 2 <;> by_cases hcb : b < 2 <;>
      by_cases hcc : c < 2 <;> simp only [hca,hcb,ite_true,ite_false] at hab hbc ⊢
    all_goals try omega
    all_goals exact ⟨hbc.1,KB.chain hab.2 hbc.2⟩


open Code Batch

/-- Packed pair: (left remaining word, (right remaining word, status)).
    Status 0 continues, 1 means less, 2 means not less. -/
def scanState (a b k : Nat) := Batch.encode a (Batch.encode b k)

def scanStep (s : Nat) : Nat :=
  let a := (decode s).1
  let b := (decode (decode s).2).1
  let k := (decode (decode s).2).2
  let i := (decode (decode (a-1)).1).1
  let j := (decode (decode (b-1)).1).1
  if k ≠ 0 then s
  else if a = 0 then scanState a b 2
  else if b = 0 then scanState a b 1
  else if i < j then scanState a b 1
  else if j < i then scanState a b 2
  else scanState (decode (a-1)).2 (decode (b-1)).2 0

def scanStepPR : PR 1 :=
  let s : PR 1 := .proj 0
  let a := one first s
  let b := one first (one second s)
  let k := one second (one second s)
  let i := one first (hd a)
  let j := one first (hd b)
  let yes := pair a (pair b (inc .zero))
  let no := pair a (pair b (inc (inc .zero)))
  chooseZero k
    (chooseZero a no (chooseZero b yes
      (ltIf i j yes (ltIf j i no (pair (tl a) (pair (tl b) .zero)))))) s

theorem scanStepExact (s : Nat) : unary scanStepPR s = scanStep s := by
  change scanStepPR.eval (cons s Fin.elim0) = scanStep s
  unfold scanStepPR scanStep
  simp only [runChoose,runPair,runLt,runOne,runFirst,runSecond,runInc,runHd,runTl,
    scanState]
  simp only [PR.eval,cons]
  by_cases h : (decode (decode s).2).2 = 0 <;> simp [h]



def rawWord (p : Path) : Nat := KB.pack (p.map (fun r => encode r.1 r.2))

def scanResult (s : Nat) : Nat := (decode (decode s).2).2

theorem scanFrozen (a b k : Nat) (hk : k ≠ 0) :
    scanStep (scanState a b k) = scanState a b k := by simp [scanStep,scanState,decoded,hk]

theorem rawLength (p : Path) : p.length ≤ rawWord p := by
  induction p with
  | nil => simp [rawWord,KB.pack]
  | cons r rs ih =>
    simp only [List.length_cons,rawWord,List.map_cons,KB.pack,encode] at *
    omega

theorem scanLoopCorrect (p s : Path) (fuel : Nat) (hf : p.length < fuel) :
    scanResult (loop scanStep fuel (scanState (rawWord p) (rawWord s) 0)) =
      if KB.before (indexWord p) (indexWord s) then 1 else 2 := by
  induction p generalizing s fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep]
      simp [rawWord,KB.pack,scanStep,scanState,decoded,indexWord,KB.before]
      change scanResult (loop scanStep fuel (scanState 0 (rawWord s) 2)) = 2
      rw [frozen (scanFrozen 0 (rawWord s) 2 (by decide))]
      simp [scanResult,scanState,decoded]
  | cons r p ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep]
      cases s with
      | nil =>
        have h : scanStep (scanState (rawWord (r::p)) (rawWord []) 0) =
            scanState (rawWord (r::p)) 0 1 := by
          simp [scanStep,scanState,decoded,rawWord,KB.pack]
        rw [h,frozen (scanFrozen _ _ 1 (by decide))]
        simp [scanResult,scanState,decoded,indexWord,KB.before]
      | cons v s =>
        have e : scanStep (scanState (rawWord (r::p)) (rawWord (v::s)) 0) =
            if r.1 < v.1 then scanState (rawWord (r::p)) (rawWord (v::s)) 1
            else if v.1 < r.1 then scanState (rawWord (r::p)) (rawWord (v::s)) 2
            else scanState (rawWord p) (rawWord s) 0 := by
          simp [scanStep,scanState,decoded,rawWord,KB.pack]
        rw [e]
        by_cases h : r.1 < v.1
        · rw [ite_eq_left h,frozen (scanFrozen _ _ 1 (by decide))]
          simp [scanResult,scanState,decoded,indexWord,KB.before,h]
        · rw [ite_eq_right h]
          by_cases k : v.1 < r.1
          · rw [ite_eq_left k,frozen (scanFrozen _ _ 2 (by decide))]
            have ne : r.1 ≠ v.1 := by omega
            simp [scanResult,scanState,decoded,indexWord,KB.before,h,ne]
          · rw [ite_eq_right k]
            have eq : r.1 = v.1 := by omega
            rw [ih s fuel (by simp at hf; omega)]
            simp [indexWord,KB.before,eq]
            rfl

def indexComparePR : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let out := two (iterate scanStepPR) (inc a) (pair a (pair b .zero))
  eqIf (one second (one second out)) (inc .zero) (inc .zero) .zero

theorem indexCompareExact (p s : Path) :
    test indexComparePR (rawWord p) (rawWord s) =
      if KB.before (indexWord p) (indexWord s) then 1 else 0 := by
  unfold test indexComparePR
  simp only [runEq,runOne,runSecond,runTwo,runInc,runPair]
  change (if (decode (decode (test (iterate scanStepPR) (rawWord p+1)
    (scanState (rawWord p) (rawWord s) 0))).2).2 = 1 then 1 else 0) = _
  rw [runIterate]
  have e : unary scanStepPR = scanStep := funext scanStepExact
  rw [e]
  change (if scanResult (loop scanStep (rawWord p+1)
    (scanState (rawWord p) (rawWord s) 0)) = 1 then 1 else 0) = _
  rw [scanLoopCorrect p s _ (by have := rawLength p; omega)]
  cases KB.before (indexWord p) (indexWord s) <;> rfl



def statusPR (M : Interface) : PR 3 :=
  .comp M.macroCode (Fin.cases (.proj 0) (Fin.cases (one M.schedule (.proj 1)) (fun _ => .proj 2)))

theorem statusExact (M : Interface) (q i c : Nat) :
    (statusPR M).eval (cons q (cons i (cons c Fin.elim0))) = status M q i c := by
  unfold statusPR status
  rw [PR.eval]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j <;> simp only [Fin.cases_succ,Fin.cases_zero,runOne] <;> rfl

def three {n} (f : PR 3) (a b c : PR n) : PR n :=
  .comp f (Fin.cases a (Fin.cases b (fun _ => c)))

theorem runThree {n} (f : PR 3) (a b c : PR n) (xs) :
    (three f a b c).eval xs = f.eval (cons (a.eval xs) (cons (b.eval xs) (cons (c.eval xs) Fin.elim0))) := by
  unfold three
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) i <;> rfl

/-- Argument order count, state, index. All smaller receipts reject. -/
def leastPR (M : Interface) : PR 3 :=
  .recN (inc .zero)
    (chooseZero (.proj 0) .zero
      (chooseZero (three (statusPR M) (.proj 2) (.proj 3) (.proj 1)) (inc .zero) .zero))

def leastStatus (M : Interface) (c q i : Nat) :=
  (leastPR M).eval (cons c (cons q (cons i Fin.elim0)))

theorem leastExact (M : Interface) (c q i : Nat) :
    leastStatus M c q i = if (List.range c).all (fun k => status M q i k == 0) then 1 else 0 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (chooseZero (.proj 0 : PR 4) .zero
      (chooseZero (three (statusPR M) (.proj 2) (.proj 3) (.proj 1)) (inc .zero) .zero)).eval
        (cons (leastStatus M c q i) (cons c (cons q (cons i Fin.elim0)))) = _
    simp only [runChoose,runThree,runInc]
    change (if leastStatus M c q i = 0 then 0 else if
      (statusPR M).eval (cons q (cons i (cons c Fin.elim0))) = 0 then 1 else 0) = _
    rw [ih,statusExact]
    rw [List.range_succ,List.all_append]
    cases h : (List.range c).all (fun k => status M q i k == 0) <;>
      by_cases e : status M q i c = 0 <;> simp [e]

def acceptedStatusPR (M : Interface) : PR 3 :=
  chooseZero (three (leastPR M) (.proj 2) (.proj 0) (.proj 1)) .zero (statusPR M)

theorem acceptedStatusExact (M : Interface) (q i c : Nat) :
    (acceptedStatusPR M).eval (cons q (cons i (cons c Fin.elim0))) =
      if accepts M q (i,c) then status M q i c else 0 := by
  unfold acceptedStatusPR
  simp only [runChoose,runThree]
  change (if leastStatus M c q i = 0 then 0 else
    (statusPR M).eval (cons q (cons i (cons c Fin.elim0)))) = _
  rw [leastExact,statusExact]
  unfold accepts
  cases h : (List.range c).all (fun k => status M q i k == 0) <;>
    by_cases e : status M q i c = 0 <;> simp [e]

def checkState (a k : Nat) := encode a k

def checkStep (M : Interface) (s : Nat) : Nat :=
  let a := (decode s).1
  let k := (decode s).2
  let r := decode (decode (a-1)).1
  if a=0 ∨ k=0 then s
  else checkState (decode (a-1)).2 (if accepts M (k-1) r then status M (k-1) r.1 r.2 else 0)

def checkStepPR (M : Interface) : PR 1 :=
  let s : PR 1 := .proj 0
  let a := one first s
  let k := one second s
  let r := hd a
  chooseZero a s (chooseZero k s (pair (tl a)
    (three (acceptedStatusPR M) (one pred k) (one first r) (one second r))))

theorem checkStepExact (M : Interface) (s : Nat) :
    unary (checkStepPR M) s = checkStep M s := by
  change (checkStepPR M).eval (cons s Fin.elim0) = _
  unfold checkStepPR checkStep
  simp only [runChoose,runOne,runFirst,runSecond,runPair,runTl,runThree,runPred,runHd,acceptedStatusExact]
  simp only [PR.eval,cons,checkState]
  by_cases h : (decode s).1 = 0 <;> by_cases k : (decode s).2 = 0 <;> simp [h,k]
  rfl

theorem checkLoopCorrect (M : Interface) (q : Nat) (p : Path) (fuel : Nat)
    (hf : p.length ≤ fuel) :
    (decode (loop (checkStep M) fuel (checkState (rawWord p) (q+1)))).2 =
      match check M q p with | some t => t+1 | none => 0 := by
  induction p generalizing q fuel with
  | nil =>
    have e : checkStep M (checkState (rawWord []) (q+1)) =
        checkState (rawWord []) (q+1) := by simp [checkStep,checkState,rawWord,KB.pack,decoded]
    rw [frozen e]
    simp [check,checkState,decoded]
  | cons r p ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [loopStep]
      have e : checkStep M (checkState (rawWord (r::p)) (q+1)) =
          checkState (rawWord p) (if accepts M q r then status M q r.1 r.2 else 0) := by
        simp [checkStep,checkState,rawWord,KB.pack,decoded]
      rw [e]
      cases h : accepts M q r with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        have f : checkStep M (checkState (rawWord p) 0) = checkState (rawWord p) 0 := by
          simp [checkStep,checkState,decoded]
        rw [frozen f]
        simp [check,checkState,decoded,h]
      | true =>
        simp only [ite_true]
        have hpos : status M q r.1 r.2 ≠ 0 := by
          simp [accepts] at h
          exact h.1
        have eq : status M q r.1 r.2 = status M q r.1 r.2 - 1 + 1 := by omega
        rw [eq]
        simpa [check,h] using ih (status M q r.1 r.2 - 1) fuel (by simp at hf; omega)

def checkStatusPR (M : Interface) : PR 2 :=
  let p : PR 2 := .proj 0
  let q : PR 2 := .proj 1
  one second (two (iterate (checkStepPR M)) p (pair p (inc q)))

theorem checkStatusExact (M : Interface) (p : Path) (q : Nat) :
    test (checkStatusPR M) (rawWord p) q =
      match check M q p with | some t => t+1 | none => 0 := by
  unfold test checkStatusPR
  simp only [runOne,runSecond,runTwo,runPair,runInc]
  change (decode (test (iterate (checkStepPR M)) (rawWord p)
    (checkState (rawWord p) (q+1)))).2 = _
  rw [runIterate,show unary (checkStepPR M) = checkStep M from funext (checkStepExact M)]
  exact checkLoopCorrect M q p _ (rawLength p)



def constantPR {n : Nat} : Nat → PR n
  | 0 => .zero
  | k+1 => inc (constantPR k)

theorem constantExact {n : Nat} (k : Nat) (xs : Fin n → Nat) :
    (constantPR k).eval xs = k := by
  induction k <;> simp_all [constantPR,runInc,PR.eval]

theorem rawCode (n : Nat) (h : 2 ≤ n) : rawWord (decodePath n) = n-2 := by
  have e := numberRoundtrip n h
  change rawWord (decodePath n) + 2 = n at e
  omega

def validCodePR (M : Interface) (q : Nat) : PR 1 :=
  let n : PR 1 := .proj 0
  ltIf n (constantPR 2) (constantPR 1)
    (chooseZero (two (checkStatusPR M) (sub n (constantPR 2)) (constantPR q))
      .zero (constantPR 1))

theorem validCodeExact (M : Interface) (q n : Nat) :
    unary (validCodePR M q) n = if validCode M q n then 1 else 0 := by
  change (validCodePR M q).eval (cons n Fin.elim0) = _
  unfold validCodePR
  simp only [runLt,runChoose,runTwo,runSub,constantExact]
  change (if n < 2 then 1 else if test (checkStatusPR M) (n-2) q = 0 then 0 else 1) = _
  by_cases h : n < 2
  · simp [h,validCode]
  · have e := checkStatusExact M (decodePath n) q
    rw [rawCode n (by omega)] at e
    rw [e]
    simp only [h,ite_false,validCode,decide_false,Bool.false_or,valid]
    cases check M q (decodePath n) <;> simp

def beforeCodePR (M : Interface) (q : Nat) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let va := one (validCodePR M q) a
  let vb := one (validCodePR M q) b
  let less := ltIf a b (constantPR 1) .zero
  let idx := two indexComparePR (sub a (constantPR 2)) (sub b (constantPR 2))
  chooseZero va (chooseZero vb less (constantPR 1))
    (chooseZero vb .zero (ltIf a (constantPR 2) less
      (ltIf b (constantPR 2) .zero idx)))

theorem beforeCodeExact (M : Interface) (q a b : Nat) :
    test (beforeCodePR M q) a b = if beforeCode M q a b then 1 else 0 := by
  unfold test beforeCodePR
  simp only [runChoose,runOne,validCodeExact,runLt,runTwo,runSub,constantExact]
  change (if (if validCode M q a then 1 else 0) = 0 then
      (if (if validCode M q b then 1 else 0) = 0 then (if a < b then 1 else 0) else 1)
    else (if (if validCode M q b then 1 else 0) = 0 then 0 else
      if a < 2 then (if a < b then 1 else 0) else
      if b < 2 then 0 else test indexComparePR (a-2) (b-2))) = _
  by_cases ha : validCode M q a = true <;> by_cases hb : validCode M q b = true <;> simp [beforeCode,ha,hb]
  · by_cases hca : a < 2 <;> by_cases hcb : b < 2 <;> simp [hca,hcb] <;> try omega
    have e := indexCompareExact (decodePath a) (decodePath b)
    rw [rawCode a (by omega),rawCode b (by omega)] at e
    have hb2 : 2 ≤ b := by omega
    simpa [hb2] using e

theorem literalNumericStep (M : Interface) (q t : Nat) (p : Path) (r : Receipt)
    (h : check M q p = some t) (hr : accepts M t r = true) :
    test (beforeCodePR M q) (encodePath (p ++ [r])) (encodePath p) = 1 := by
  rw [beforeCodeExact,numericStep M q t p r h hr]
  rfl



/-- Canonical syntax guards are part of the interface, not an assumption
    that arbitrary numeric macro codes decode as genuine finite receipts.
    The native historical diagonal schedule is Batch.decode's second
    projection (historical NativeNumericPrimitive.batch_diag). -/
def canonicalMacro (macroCode : PR 3) (termFlag receiptFlag : PR 1) : PR 3 :=
  eqIf (one termFlag (.proj 0)) (constantPR 1)
    (eqIf (one receiptFlag (.proj 2)) (constantPR 1) macroCode .zero) .zero

def nativeInterface (macroCode : PR 3) (termFlag receiptFlag : PR 1) : Interface :=
  ⟨canonicalMacro macroCode termFlag receiptFlag, second⟩

theorem nativeStatusExact (macroCode : PR 3) (termFlag receiptFlag : PR 1)
    (q i c : Nat) :
    status (nativeInterface macroCode termFlag receiptFlag) q i c =
      if unary termFlag q = 1 ∧ unary receiptFlag c = 1 then
        macroCode.eval (cons q (cons ((decode i).2) (cons c Fin.elim0))) else 0 := by
  unfold status nativeInterface canonicalMacro
  simp only [runEq,runOne,constantExact]
  change (if unary termFlag q = 1 then if unary receiptFlag c = 1 then
    macroCode.eval (cons q (cons (unary second i) (cons c Fin.elim0))) else 0 else 0) = _
  rw [runSecond]
  by_cases h : unary termFlag q = 1 <;> by_cases k : unary receiptFlag c = 1 <;> simp [h,k]

theorem nativeStatusPositive (macroCode : PR 3) (termFlag receiptFlag : PR 1)
    (q i c t : Nat) :
    status (nativeInterface macroCode termFlag receiptFlag) q i c = t+1 ↔
      unary termFlag q = 1 ∧ unary receiptFlag c = 1 ∧
      macroCode.eval (cons q (cons ((decode i).2) (cons c Fin.elim0))) = t+1 := by
  rw [nativeStatusExact]
  by_cases h : unary termFlag q = 1 <;> by_cases k : unary receiptFlag c = 1 <;> simp [h,k]



/-- Reverse a packed prefix onto a packed suffix using a bounded scan.
    This is a reusable PR snoc/append operation, not an evaluator oracle. -/
def reverseStep (s : Nat) : Nat :=
  let a := (decode s).1
  let b := (decode s).2
  if a=0 then s else encode (decode (a-1)).2 (encode (decode (a-1)).1 b + 1)

def reverseStepPR : PR 1 :=
  let r : PR 1 := .proj 0
  let a := one first r
  let b := one second r
  chooseZero a r (pair (tl a) (inc (pair (hd a) b)))

theorem reverseStepExact (s : Nat) :
    unary reverseStepPR s = reverseStep s := by
  change reverseStepPR.eval (cons s Fin.elim0) = _
  unfold reverseStepPR reverseStep
  simp only [runOne,runFirst,runSecond,runChoose,runPair,runInc,runTl,runHd]
  rfl

theorem wordLength (w : KB.Word) : w.length ≤ KB.pack w := by
  induction w with
  | nil => simp [KB.pack]
  | cons i w ih => simp only [List.length_cons,KB.pack,encode]; omega

theorem reverseLoopExact (p s : KB.Word) (fuel : Nat) (h : p.length ≤ fuel) :
    loop reverseStep fuel (encode (KB.pack p) (KB.pack s)) =
      encode 0 (KB.pack (p.reverse ++ s)) := by
  induction p generalizing s fuel with
  | nil =>
    have e : reverseStep (encode (KB.pack []) (KB.pack s)) =
      encode (KB.pack []) (KB.pack s) := by simp [reverseStep,decoded,KB.pack]
    rw [frozen e]
    rfl
  | cons r p ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [loopStep]
      have e : reverseStep (encode (KB.pack (r::p)) (KB.pack s)) =
        encode (KB.pack p) (KB.pack (r::s)) := by
        simp [reverseStep,decoded,KB.pack]
      rw [e,ih (r::s) fuel (by simp at h; omega)]
      simp [List.reverse_cons,List.append_assoc]

def reverseOntoPR : PR 2 :=
  let p : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  one second (two (iterate reverseStepPR) p (pair p s))

theorem reverseOntoExact (p s : KB.Word) :
    test reverseOntoPR (KB.pack p) (KB.pack s) = KB.pack (p.reverse ++ s) := by
  unfold test reverseOntoPR
  simp only [runOne,runSecond,runTwo,runPair]
  change (decode (test (iterate reverseStepPR) (KB.pack p) (encode (KB.pack p) (KB.pack s)))).2 = _
  rw [runIterate,show unary reverseStepPR = reverseStep from funext reverseStepExact,
    reverseLoopExact _ _ _ (wordLength p),decoded]

/-- Existing address code and one paired receipt, producing append code. -/
def appendOnePR : PR 2 :=
  let p : PR 2 := sub (.proj 0) (constantPR 2)
  let r : PR 2 := .proj 1
  add (two reverseOntoPR (two reverseOntoPR p .zero) (inc (pair r .zero))) (constantPR 2)

theorem appendOneExact (p : Path) (r : Receipt) :
    test appendOnePR (encodePath p) (encode r.1 r.2) = encodePath (p ++ [r]) := by
  unfold test appendOnePR
  simp only [runAdd,runTwo,runSub,constantExact,runInc,runPair]
  change test reverseOntoPR (test reverseOntoPR (encodePath p - 2) 0)
    (encode (encode r.1 r.2) 0 + 1) + 2 = _
  have ep : encodePath p - 2 = rawWord p := by simp [encodePath,rawWord]
  rw [ep]
  change test reverseOntoPR (test reverseOntoPR (KB.pack (p.map (fun x => encode x.1 x.2))) (KB.pack []))
    (KB.pack [encode r.1 r.2]) + 2 = _
  rw [reverseOntoExact,List.append_nil,reverseOntoExact,List.reverse_reverse]
  simp [encodePath]

/-- Literal PR formula over the existing numerical path and one paired
    receipt. The hypotheses are the actual finite accepted-path checks. -/
theorem literalAppendStep (M : Interface) (q t : Nat) (p : Path) (r : Receipt)
    (h : check M q p = some t) (hr : accepts M t r = true) :
    test (beforeCodePR M q) (test appendOnePR (encodePath p) (encode r.1 r.2)) (encodePath p) = 1 := by
  rw [appendOneExact]
  exact literalNumericStep M q t p r h hr


/-- A literal numerical acceptance test for local appending. The path
    must be nonseed and valid, and the new receipt least and positive. -/
def appendGuardPR (M : Interface) (q : Nat) : PR 2 :=
  let a : PR 2 := .proj 0
  let r : PR 2 := .proj 1
  let k := two (checkStatusPR M) (sub a (constantPR 2)) (constantPR q)
  ltIf a (constantPR 2) .zero
    (chooseZero k .zero
      (chooseZero (three (acceptedStatusPR M) (one pred k) (one first r) (one second r))
        .zero (constantPR 1)))

theorem appendGuardExact (M : Interface) (q a r : Nat) :
    test (appendGuardPR M q) a r = 1 ↔
      2 ≤ a ∧ ∃ t, check M q (decodePath a) = some t ∧ accepts M t (decode r) = true := by
  unfold test appendGuardPR
  simp only [runLt,runChoose,runTwo,runSub,constantExact,runThree,runOne,runPred,
    runFirst,runSecond,acceptedStatusExact]
  change (if a < 2 then 0 else if test (checkStatusPR M) (a-2) q = 0 then 0 else
    if (if accepts M (test (checkStatusPR M) (a-2) q - 1) ((decode r).1,(decode r).2)
      then status M (test (checkStatusPR M) (a-2) q - 1) (decode r).1 (decode r).2 else 0) = 0 then 0 else 1) = 1 ↔ _
  by_cases h : a < 2
  · have hn : ¬ 2 ≤ a := by omega
    simp [h,hn]
  · have ha : 2 ≤ a := by omega
    have e := checkStatusExact M (decodePath a) q
    rw [rawCode a ha] at e
    rw [e]
    cases hs : check M q (decodePath a) with
    | none => simp [h,ha]
    | some t =>
      simp only [ha,true_and,Option.some.injEq,h,ite_false,
        Nat.add_sub_cancel,Nat.add_one_ne_zero]
      cases hr : accepts M t (decode r) with
      | false => simp [hr]
      | true =>
        have hz : status M t (decode r).1 (decode r).2 ≠ 0 := by
          simp [accepts] at hr
          exact hr.1
        simp [hz,hr]

theorem localLiteralDescent (M : Interface) (q a r : Nat)
    (h : test (appendGuardPR M q) a r = 1) :
    test (beforeCodePR M q) (test appendOnePR a r) a = 1 := by
  obtain ⟨ha,t,ht,hr⟩ := (appendGuardExact M q a r).mp h
  have e := literalAppendStep M q t (decodePath a) (decode r) ht hr
  simpa [numberRoundtrip a ha,encoded] using e

#print axioms localLiteralDescent
#print axioms appendGuardExact

#print axioms literalAppendStep
#print axioms appendOneExact

#print axioms nativeStatusPositive
#print axioms literalNumericStep
#print axioms beforeCodeExact
#print axioms checkStatusExact
#print axioms indexCompareExact
#print axioms scanStepExact
#print axioms beforeCode_trans
#print axioms beforeCode_linear
#print axioms beforeCode_irrefl
#print axioms numberRoundtrip
#print axioms numericStep
#print axioms step
#print axioms canonicalReceipt
#print axioms canonicalPath
end Aperture.MarkerAddress
