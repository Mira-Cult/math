
import ParameterFreeReaders.StreamSemantics
import ParameterFreeReadersCoding.ChronologicalStore

namespace ParameterFreeReaders.CPS
open Aperture.Bridge Aperture.Code

theorem chooseZeroEval {op : Op} {g : Nat → Nat} {e : List Value}
    {condition yes no : Term} {q r s : Nat} {v : Value}
    (hc : Stream.Eval op g condition e q (.num 0) r)
    (hn : Stream.Eval op g no.weaken (.num 0::e) r v s) :
    Stream.Eval op g (choose condition yes no) e q v s := by
  exact .app (.recur hc .lam .lam .zero) .num (.beta hn)

theorem chooseOneEval {op : Op} {g : Nat → Nat} {e : List Value}
    {condition yes no : Term} {q r s : Nat} {v : Value}
    (hc : Stream.Eval op g condition e q (.num 1) r)
    (hy : Stream.Eval op g (yes.rename (fun i => i+3))
      (.num 0::.lam no.weaken e::.num 0::e) r v s) :
    Stream.Eval op g (choose condition yes no) e q v s := by
  exact .app (.recur hc .lam .lam (.succ (.beta .lam) (.beta .lam) .zero)) .num (.beta hy)

def RunComp (op : Op) (g : Nat → Nat) (t : Term) (e : List Value)
    (store : Nat) (k : Value) (q : Nat) (v : Value) (r : Nat) : Prop :=
  ∃ c f, Stream.Eval op g t e q c q ∧
    Stream.Apply op g c (.num store) q f q ∧ Stream.Apply op g f k q v r

theorem neededDispatch (source : List (PR 2)) (p : PR 2) (j : Nat) (xs : List Nat) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).needed j (storeCode xs) =
      j+1-xs.length := by
  change Numeric.dispatch (combinedDispatcher source p) (source.length+0) j (storeCode xs)=_
  rw [dispatcherService]
  exact neededExact j xs

theorem appendDispatch (source : List (PR 2)) (p : PR 2) (xs : List Nat) (a : Nat) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).append (storeCode xs) a =
      storeCode (xs++[a]) := by
  change Numeric.dispatch (combinedDispatcher source p) (source.length+1) (storeCode xs) a=_
  rw [dispatcherService]
  exact appendExact xs a

theorem failureDispatch (source : List (PR 2)) (p : PR 2) (xs : List Nat) (a : Nat) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).failure (storeCode xs) a =
      match xs.getLast? with
      | none => 0
      | some b => if test p a b=1 then 0 else 1 := by
  change Numeric.dispatch (combinedDispatcher source p) (source.length+3) (storeCode xs) a=_
  rw [dispatcherService]
  exact failureExact p xs a

theorem failIndexDispatch (source : List (PR 2)) (p : PR 2) (xs : List Nat) (a : Nat) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).failIndex (storeCode xs) a =
      xs.length-1 := by
  change Numeric.dispatch (combinedDispatcher source p) (source.length+4) (storeCode xs) a=_
  rw [dispatcherService]
  exact failIndexExact xs a

theorem lookupDispatch (source : List (PR 2)) (p : PR 2) (xs : List Nat) (j : Nat)
    (h : j<xs.length) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).lookup (storeCode xs) j =
      (xs[j]?).getD 0 := by
  change Numeric.dispatch (combinedDispatcher source p) (source.length+2) (storeCode xs) j=_
  rw [dispatcherService]
  exact lookupExact xs j h

def Passes (p : PR 2) (xs : List Nat) (a : Nat) : Prop :=
  match xs.getLast? with
  | none => True
  | some b => test p a b=1

theorem passesFlag (source : List (PR 2)) (p : PR 2) (xs : List Nat) (a : Nat)
    (h : Passes p xs a) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).failure (storeCode xs) a=0 := by
  rw [failureDispatch]
  unfold Passes at h
  cases he : xs.getLast? <;> simp_all

theorem failsFlag (source : List (PR 2)) (p : PR 2) (xs : List Nat) (a : Nat)
    (h : ¬Passes p xs a) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).failure (storeCode xs) a=1 := by
  rw [failureDispatch]
  unfold Passes at h
  cases he : xs.getLast? <;> simp_all

/-- Actual one-draw chronological service on a rejected adjacent
pair. The continuation is arbitrary, and not invoked. -/
theorem fillOneAbortIn (E : List Value) (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (xs : List Nat) (k : Value) (q : Nat) (hf : ¬Passes p xs (g q)) :
    RunComp (Numeric.dispatch (combinedDispatcher source p)) g (fillOne (codesAt source.length))
      E (storeCode xs) k q (.num (xs.length-1)) (q+1) := by
  let op := Numeric.dispatch (combinedDispatcher source p)
  let C := codesAt source.length
  let s := storeCode xs
  let a := g q
  let s' := storeCode (xs++[a])
  let env := [Value.num s',.num a,k,.num s]++E
  let yes := Term.prim C.failIndex (.var 3) (.num 0)
  let no := Term.app (.app (.var 2) (.var 0)) (.var 0)
  have hc : Stream.Eval op g (.prim C.failure (.var 3) (.var 1)) env (q+1) (.num 1) (q+1) := by
    have he : op C.failure s a=1 := failsFlag source p xs (g q) hf
    have raw : Stream.Eval op g (.prim C.failure (.var 3) (.var 1)) env
        (q+1) (.num (op C.failure s a)) (q+1) := .prim (.var rfl) (.var rfl)
    rwa [he] at raw
  have hy : Stream.Eval op g (yes.rename (fun i => i+3))
      (.num 0::.lam no.weaken env::.num 0::env) (q+1) (.num (xs.length-1)) (q+1) := by
    rw [← failIndexDispatch source p xs 0]
    exact .prim (.var rfl) .num
  have body := chooseOneEval (yes := yes) (no := no) hc hy
  have happ : Stream.Eval op g (.prim C.append (.var 2) (.var 0))
      ([.num a,k,.num s]++E) (q+1) (.num s') (q+1) := by
    have he : op C.append s a=s' := appendDispatch source p xs a
    have raw : Stream.Eval op g (.prim C.append (.var 2) (.var 0))
        ([.num a,k,.num s]++E) (q+1) (.num (op C.append s a)) (q+1) := .prim (.var rfl) (.var rfl)
    rwa [he] at raw
  unfold RunComp fillOne
  refine ⟨_,_,.lam,.beta .lam,?_⟩
  exact .beta (.app .lam .draw (.beta (.app .lam happ (.beta body))))

/-- Actual successful one-draw service. The same prior continuation
is invoked with precisely the extended store value, and exactly one
fresh draw has occurred before that invocation. -/
theorem fillOnePassIn (E : List Value) (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (xs : List Nat) (k f v : Value) (q r z : Nat) (hp : Passes p xs (g q))
    (hk : Stream.Apply (Numeric.dispatch (combinedDispatcher source p)) g k
      (.num (storeCode (xs++[g q]))) (q+1) f r)
    (hk' : Stream.Apply (Numeric.dispatch (combinedDispatcher source p)) g f
      (.num (storeCode (xs++[g q]))) r v z) :
    RunComp (Numeric.dispatch (combinedDispatcher source p)) g (fillOne (codesAt source.length))
      E (storeCode xs) k q v z := by
  let op := Numeric.dispatch (combinedDispatcher source p)
  let C := codesAt source.length
  let s := storeCode xs
  let a := g q
  let s' := storeCode (xs++[a])
  let env := [Value.num s',.num a,k,.num s]++E
  let yes := Term.prim C.failIndex (.var 3) (.num 0)
  let no := Term.app (.app (.var 2) (.var 0)) (.var 0)
  have hc : Stream.Eval op g (.prim C.failure (.var 3) (.var 1)) env (q+1) (.num 0) (q+1) := by
    have he : op C.failure s a=0 := passesFlag source p xs (g q) hp
    have raw : Stream.Eval op g (.prim C.failure (.var 3) (.var 1)) env
        (q+1) (.num (op C.failure s a)) (q+1) := .prim (.var rfl) (.var rfl)
    rwa [he] at raw
  have hn : Stream.Eval op g no.weaken (.num 0::env) (q+1) v z :=
    .app (.app (.var rfl) (.var rfl) hk) (.var rfl) hk'
  have body := chooseZeroEval (yes := yes) hc hn
  have happ : Stream.Eval op g (.prim C.append (.var 2) (.var 0))
      ([.num a,k,.num s]++E) (q+1) (.num s') (q+1) := by
    have he : op C.append s a=s' := appendDispatch source p xs a
    have raw : Stream.Eval op g (.prim C.append (.var 2) (.var 0))
        ([.num a,k,.num s]++E) (q+1) (.num (op C.append s a)) (q+1) := .prim (.var rfl) (.var rfl)
    rwa [he] at raw
  unfold RunComp fillOne
  refine ⟨_,_,.lam,.beta .lam,?_⟩
  exact .beta (.app .lam .draw (.beta (.app .lam happ (.beta body))))

theorem fillOneAbort (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (xs : List Nat) (k : Value) (q : Nat) (hf : ¬Passes p xs (g q)) :
    RunComp (Numeric.dispatch (combinedDispatcher source p)) g (fillOne (codesAt source.length))
      [] (storeCode xs) k q (.num (xs.length-1)) (q+1) :=
  fillOneAbortIn [] source p g xs k q hf

theorem fillOnePass (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (xs : List Nat) (k f v : Value) (q r z : Nat) (hp : Passes p xs (g q))
    (hk : Stream.Apply (Numeric.dispatch (combinedDispatcher source p)) g k
      (.num (storeCode (xs++[g q]))) (q+1) f r)
    (hk' : Stream.Apply (Numeric.dispatch (combinedDispatcher source p)) g f
      (.num (storeCode (xs++[g q]))) r v z) :
    RunComp (Numeric.dispatch (combinedDispatcher source p)) g (fillOne (codesAt source.length))
      [] (storeCode xs) k q v z :=
  fillOnePassIn [] source p g xs k f v q r z hp hk hk'

#print axioms fillOneAbortIn
#print axioms fillOnePassIn

end ParameterFreeReaders.CPS



namespace ParameterFreeReaders.CPS
open Aperture.Bridge Aperture.Code

def RunValueComp (op : Op) (g : Nat → Nat) (c : Value)
    (store : Nat) (k : Value) (q : Nat) (v : Value) (r : Nat) : Prop :=
  ∃ f, Stream.Apply op g c (.num store) q f q ∧ Stream.Apply op g f k q v r

def lambdaValue : Term → List Value → Value
  | .lam t,e => .lam t e
  | _,_ => .num 0

def bindFillValue (C : ServiceCodes) (e : List Value) : Value :=
  lambdaValue (bind (.var 0) (fillOne C)) e

def nextFillEnv (e : List Value) (s : Nat) (k : Value) := k::.num s::e

def nextFillCont (C : ServiceCodes) (e : List Value) (s : Nat) (k : Value) : Value :=
  .lam (.lam (.app (.app (fillOne C) (.var 0)) (.var 2))) (nextFillEnv e s k)

theorem fillOneRename (C : ServiceCodes) (r : Nat → Nat) :
    (fillOne C).rename r=fillOne C := rfl

theorem runBindFill {op g} (C : ServiceCodes) (acc : Value) (e : List Value)
    (s : Nat) (k : Value) (q : Nat) {v r}
    (h : RunValueComp op g acc s (nextFillCont C (acc::e) s k) q v r) :
    RunValueComp op g (bindFillValue C (acc::e)) s k q v r := by
  obtain ⟨f,hf,hg⟩ := h
  unfold RunValueComp bindFillValue lambdaValue bind
  refine ⟨_,.beta .lam,.beta ?_⟩
  let nextBody : Term := .lam (.app (.app ((fillOne C).rename
    (fun i => match i with | 0 => 1 | j+1 => j+4)) (.var 0)) (.var 2))
  have hg' : Stream.Apply op g f (.lam nextBody (k::.num s::acc::e)) q v r := by
    unfold nextBody
    rw [fillOneRename]
    exact hg
  exact .app (.app (.var rfl) (.var rfl) hf) .lam hg'

/-- The continuation produced by bind discards the previous return
value and executes the next one-draw fill with the same final
continuation. This lemma is on actual closures and stream semantics. -/
theorem runNextFill {op g} (C : ServiceCodes) (e : List Value)
    (s s' : Nat) (k a : Value) (q : Nat) {v r}
    (h : RunComp op g (fillOne C) (.num s'::a::nextFillEnv e s k) s' k q v r) :
    ∃ f, Stream.Apply op g (nextFillCont C e s k) a q f q ∧
      Stream.Apply op g f (.num s') q v r := by
  obtain ⟨c,f,hc,hf,hg⟩ := h
  refine ⟨_,.beta .lam,.beta ?_⟩
  exact .app (.app hc (.var rfl) hf) (.var rfl) hg

inductive FillOutcome where
  | success : List Nat → Nat → FillOutcome
  | abort : Nat → Nat → FillOutcome

/-- An exact finite plan: append the next reply if it passes, or
record the first failed comparison and keep that abort at all
remaining loop positions. -/
inductive FillPlan (p : PR 2) (g : Nat → Nat) (xs : List Nat) (q : Nat) :
    Nat → FillOutcome → Prop where
  | zero : FillPlan p g xs q 0 (.success xs q)
  | keepAbort {n i r} : FillPlan p g xs q n (.abort i r) →
      FillPlan p g xs q (n+1) (.abort i r)
  | pass {n ys r} : FillPlan p g xs q n (.success ys r) → Passes p ys (g r) →
      FillPlan p g xs q (n+1) (.success (ys++[g r]) (r+1))
  | fail {n ys r} : FillPlan p g xs q n (.success ys r) → ¬Passes p ys (g r) →
      FillPlan p g xs q (n+1) (.abort (ys.length-1) (r+1))

theorem fillPlanExists (p : PR 2) (g : Nat → Nat) (xs : List Nat) (q n : Nat) :
    ∃ out, FillPlan p g xs q n out := by
  induction n with
  | zero => exact ⟨_,.zero⟩
  | succ n ih =>
    obtain ⟨out,h⟩ := ih
    cases out with
    | abort i r => exact ⟨_,.keepAbort h⟩
    | success ys r =>
      by_cases hp : Passes p ys (g r)
      · exact ⟨_,.pass h hp⟩
      · exact ⟨_,.fail h hp⟩

def buildFill (C : ServiceCodes) (e : List Value) (base : Value) (start : Nat) : Nat → Value
  | 0 => base
  | n+1 => bindFillValue C (buildFill C e base start n :: .num (start+n) :: e)

theorem buildFillShift (C : ServiceCodes) (e : List Value) (base : Value) (start n : Nat) :
    buildFill C e (bindFillValue C (base::.num start::e)) (start+1) n =
      buildFill C e base start (n+1) := by
  induction n with
  | zero => simp [buildFill]
  | succ n ih =>
    simp only [buildFill,ih]
    rw [show start+1+n=start+(n+1) by omega]

theorem buildFillIter {op g} (C : ServiceCodes) (e : List Value)
    (base : Value) (start n q : Nat) :
    Stream.Iterate op g (lambdaValue (fillStep C) e) start n base q
      (buildFill C e base start n) q := by
  induction n generalizing start base with
  | zero => exact .zero
  | succ n ih =>
    rw [← buildFillShift]
    exact .succ (.beta .lam) (.beta .lam) (ih (bindFillValue C (base::.num start::e)) (start+1))

def Handles (op : Op) (g : Nat → Nat) (p : PR 2) (xs : List Nat) (q n : Nat) (c : Value) : Prop :=
  ∀ out, FillPlan p g xs q n out →
    match out with
    | .abort i r => ∀ k, RunValueComp op g c (storeCode xs) k q (.num i) r
    | .success ys r => ∀ k f v s z,
      Stream.Apply op g k (.num (storeCode ys)) r f s →
      Stream.Apply op g f (.num (storeCode ys)) s v z →
      RunValueComp op g c (storeCode xs) k q v z

/-- Actual continuation nesting of the finite fill loop realizes
its exact FillPlan. On abort, no later fill or continuation runs. -/
theorem buildFillHandles (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (xs : List Nat) (q : Nat) (e : List Value) (base : Value) (start n : Nat)
    (hb : Handles (Numeric.dispatch (combinedDispatcher source p)) g p xs q 0 base) :
    Handles (Numeric.dispatch (combinedDispatcher source p)) g p xs q n
      (buildFill (codesAt source.length) e base start n) := by
  let op := Numeric.dispatch (combinedDispatcher source p)
  let C := codesAt source.length
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro out ho
    let acc := buildFill C e base start n
    let E := acc::.num (start+n)::e
    cases ho with
    | keepAbort h =>
      intro k
      exact runBindFill C acc (.num (start+n)::e) (storeCode xs) k q
        (ih _ h (nextFillCont C E (storeCode xs) k))
    | @pass n ys r h hp =>
      intro k f v s z hk hk'
      let E' := Value.num (storeCode ys) :: Value.num (storeCode ys) :: nextFillEnv E (storeCode xs) k
      have hf : RunComp op g (fillOne C) E' (storeCode ys) k r v z :=
        fillOnePassIn E' source p g ys k f v r s z hp hk hk'
      obtain ⟨f',hf',hg'⟩ := runNextFill C E (storeCode xs) (storeCode ys) k (.num (storeCode ys)) r hf
      exact runBindFill C acc (.num (start+n)::e) (storeCode xs) k q
        (ih _ h (nextFillCont C E (storeCode xs) k) f' v r z hf' hg')
    | @fail n ys r h hf =>
      intro k
      let E' := Value.num (storeCode ys) :: Value.num (storeCode ys) :: nextFillEnv E (storeCode xs) k
      have hab : RunComp op g (fillOne C) E' (storeCode ys) k r (.num (ys.length-1)) (r+1) :=
        fillOneAbortIn E' source p g ys k r hf
      obtain ⟨f',hf',hg'⟩ := runNextFill C E (storeCode xs) (storeCode ys) k (.num (storeCode ys)) r hab
      exact runBindFill C acc (.num (start+n)::e) (storeCode xs) k q
        (ih _ h (nextFillCont C E (storeCode xs) k) f' (.num (ys.length-1)) r (r+1) hf' hg')

/-- Base ret computation for a store captured at environment index 1.
The actual read service uses exactly this environment convention. -/
theorem baseFillHandles (op : Op) (p : PR 2) (g : Nat → Nat) (xs : List Nat) (q : Nat)
    (e : List Value) (he : e[1]?=some (.num (storeCode xs))) :
    Handles op g p xs q 0 (lambdaValue (ret (.var 1)) e) := by
  intro out h
  cases h
  intro k f v s z hk hk'
  unfold RunValueComp lambdaValue ret
  refine ⟨_,.beta .lam,.beta ?_⟩
  exact .app (.app (.var rfl) (.var he) hk) (.var rfl) hk'

#print axioms runBindFill
#print axioms buildFillIter
#print axioms buildFillHandles
#print axioms baseFillHandles

end ParameterFreeReaders.CPS



namespace ParameterFreeReaders.CPS

theorem fillOutcomeLength {p g xs q n out}
    (h : FillPlan p g xs q n out) :
    match out with
    | .success ys r => ys.length=xs.length+n ∧ r=q+n
    | .abort _ _ => True := by
  induction h with
  | zero => simp
  | keepAbort => trivial
  | fail => trivial
  | pass h hp ih => simp [ih.1,ih.2,Nat.add_assoc]

theorem fillSuccessLength {p g xs q n ys r}
    (h : FillPlan p g xs q n (.success ys r)) : ys.length=xs.length+n ∧ r=q+n :=
  fillOutcomeLength h

/-- Exact direct semantics of the entire closed numerical read
service. A successful fill resumes the old continuation with the
addressed value from the final store; an abort returns immediately.
All source execution here is on actual reader terms. -/
theorem readServicePlanIn (E : List Value) (source : List (Aperture.Bridge.PR 2)) (p : Aperture.Bridge.PR 2)
    (g : Nat → Nat) (xs : List Nat) (j q : Nat) (k : Value) (out : FillOutcome)
    (h : FillPlan p g xs q (j+1-xs.length) out) :
    let op := Numeric.dispatch (combinedDispatcher source p)
    let C := codesAt source.length
    match out with
    | .abort i r => RunComp op g (.app (readService C) (.num j)) E (storeCode xs) k q (.num i) r
    | .success ys r => ∀ (f v : Value) (s z : Nat),
        Stream.Apply op g k (.num ((ys[j]?).getD 0)) r f s →
        Stream.Apply op g f (.num (storeCode ys)) s v z →
        RunComp op g (.app (readService C) (.num j)) E (storeCode xs) k q v z := by
  let op := Numeric.dispatch (combinedDispatcher source p)
  let C := codesAt source.length
  let store := storeCode xs
  let Γ := [k,Value.num store,.num j]++E
  let n := j+1-xs.length
  let base := lambdaValue (ret (.var 1)) Γ
  let c := buildFill C Γ base 0 n
  let fill : Term := .recur (.prim C.needed (.var 2) (.var 1))
      (ret (.var 1)) (fillStep C)
  let cb : Term := .lam (.lam (.app (.app (.var 2)
      (.prim C.lookup (.var 0) (.var 4))) (.var 0)))
  let k' := lambdaValue cb Γ
  have countEval : Stream.Eval op g (.prim C.needed (.var 2) (.var 1)) Γ q (.num n) q := by
    have he : op C.needed j store=n := neededDispatch source p j xs
    have raw : Stream.Eval op g (.prim C.needed (.var 2) (.var 1)) Γ q
        (.num (op C.needed j store)) q := .prim (.var rfl) (.var rfl)
    rwa [he] at raw
  have fillEval : Stream.Eval op g fill Γ q c q :=
    .recur countEval .lam .lam (buildFillIter C Γ base 0 n q)
  have handles := buildFillHandles source p g xs q Γ base 0 n
    (baseFillHandles op p g xs q Γ rfl)
  have wrap (v : Value) (r : Nat) (h' : RunValueComp op g c store k' q v r) :
      RunComp op g (.app (readService C) (.num j)) E store k q v r := by
    obtain ⟨f,hf,hg⟩ := h'
    refine ⟨_,_,.app .lam .num (.beta .lam),.beta .lam,.beta ?_⟩
    exact .app (.app fillEval (.var rfl) hf) .lam hg
  dsimp
  cases out with
  | abort i r =>
    exact wrap _ _ (handles _ h k')
  | success ys r =>
    intro f v s z hk hk'
    have hlen := (fillSuccessLength h).1
    have hj : j<ys.length := by omega
    let E := [Value.num (storeCode ys),.num (storeCode ys)]++Γ
    have addr : Stream.Eval op g (.prim C.lookup (.var 0) (.var 4)) E r
        (.num ((ys[j]?).getD 0)) r := by
      have he : op C.lookup (storeCode ys) j=(ys[j]?).getD 0 :=
        lookupDispatch source p ys j hj
      have raw : Stream.Eval op g (.prim C.lookup (.var 0) (.var 4)) E r
          (.num (op C.lookup (storeCode ys) j)) r := .prim (.var rfl) (.var rfl)
      rwa [he] at raw
    have hk1 : Stream.Apply op g k' (.num (storeCode ys)) r
        (.lam (.app (.app (.var 2) (.prim C.lookup (.var 0) (.var 4))) (.var 0))
          (.num (storeCode ys)::Γ)) r := .beta .lam
    have hk2 : Stream.Apply op g
        (.lam (.app (.app (.var 2) (.prim C.lookup (.var 0) (.var 4))) (.var 0))
          (.num (storeCode ys)::Γ)) (.num (storeCode ys)) r v z :=
      .beta (.app (.app (.var rfl) addr hk) (.var rfl) hk')
    exact wrap v z (handles _ h _ _ v r z hk1 hk2)

theorem readServicePlan (source : List (Aperture.Bridge.PR 2)) (p : Aperture.Bridge.PR 2)
    (g : Nat → Nat) (xs : List Nat) (j q : Nat) (k : Value) (out : FillOutcome)
    (h : FillPlan p g xs q (j+1-xs.length) out) :
    let op := Numeric.dispatch (combinedDispatcher source p)
    let C := codesAt source.length
    match out with
    | .abort i r => RunComp op g (.app (readService C) (.num j)) [] (storeCode xs) k q (.num i) r
    | .success ys r => ∀ (f v : Value) (s z : Nat),
        Stream.Apply op g k (.num ((ys[j]?).getD 0)) r f s →
        Stream.Apply op g f (.num (storeCode ys)) s v z →
        RunComp op g (.app (readService C) (.num j)) [] (storeCode xs) k q v z :=
  readServicePlanIn [] source p g xs j q k out h

#print axioms fillSuccessLength
#print axioms readServicePlan

end ParameterFreeReaders.CPS



namespace ParameterFreeReaders.CPS
open Aperture.Bridge

def streamPrefix (g : Nat → Nat) (q : Nat) : List Nat := (List.range q).map g

theorem prefixLength (g : Nat → Nat) (q : Nat) : (streamPrefix g q).length=q := by simp [streamPrefix]
theorem prefixAppend (g : Nat → Nat) (q : Nat) : streamPrefix g (q+1)=streamPrefix g q++[g q] := by
  simp [streamPrefix,List.range_succ]
theorem prefixLookup (g : Nat → Nat) (q j : Nat) (h : j<q) :
    (streamPrefix g q)[j]?=some (g j) := by
  unfold streamPrefix
  rw [List.getElem?_map,List.getElem?_range h]
  rfl

def GoodPrefix (p : PR 2) (g : Nat → Nat) (q : Nat) : Prop :=
  ∀ i, i+1<q → test p (g (i+1)) (g i)=1

def FirstFailure (p : PR 2) (g : Nat → Nat) (i r : Nat) : Prop :=
  r=i+2 ∧ test p (g (i+1)) (g i)≠1 ∧ ∀ j, j<i → test p (g (j+1)) (g j)=1

theorem passesPrefix (p : PR 2) (g : Nat → Nat) (q : Nat) :
    Passes p (streamPrefix g q) (g q) ↔ (q=0 ∨ test p (g q) (g (q-1))=1) := by
  cases q with
  | zero => simp [streamPrefix,Passes]
  | succ q =>
    rw [prefixAppend]
    simp [Passes,List.getLast?_append]

theorem goodPrefixSucc (p : PR 2) (g : Nat → Nat) {q : Nat}
    (h : GoodPrefix p g q) (hp : Passes p (streamPrefix g q) (g q)) :
    GoodPrefix p g (q+1) := by
  intro i hi
  by_cases he : i+1<q
  · exact h i he
  · have heq : i+1=q := by omega
    rcases (passesPrefix p g q).mp hp with hz|hp
    · omega
    · rw [heq] at ⊢
      have eq : i=q-1 := by omega
      rwa [eq]

theorem failedPrefix (p : PR 2) (g : Nat → Nat) {q : Nat}
    (h : GoodPrefix p g q) (hp : ¬Passes p (streamPrefix g q) (g q)) :
    FirstFailure p g (q-1) (q+1) := by
  have hq : q≠0 := fun he => hp ((passesPrefix p g q).mpr (Or.inl he))
  have eq : q-1+1=q := by omega
  refine ⟨by omega,?_,?_⟩
  · rw [eq]
    exact fun he => hp ((passesPrefix p g q).mpr (Or.inr he))
  · intro j hj
    exact h j (by omega)

theorem fillPrefixInvariant (p : PR 2) (g : Nat → Nat) (q n : Nat) (out : FillOutcome)
    (h : GoodPrefix p g q) (hf : FillPlan p g (streamPrefix g q) q n out) :
    match out with
    | .abort i r => FirstFailure p g i r
    | .success ys r => ys=streamPrefix g r ∧ GoodPrefix p g r := by
  induction hf with
  | zero => exact ⟨rfl,h⟩
  | keepAbort h ih => exact ih
  | @pass n ys r h hp ih =>
    obtain ⟨rfl,hgood⟩ := ih
    exact ⟨(prefixAppend g r).symm,goodPrefixSucc p g hgood hp⟩
  | @fail n ys r h hp ih =>
    obtain ⟨rfl,hgood⟩ := ih
    change FirstFailure p g ((streamPrefix g r).length-1) (r+1)
    rw [prefixLength]
    exact failedPrefix p g hgood hp

/-- The checked read service really asks only for missing streamPrefix
entries, in chronological order. If a failed adjacent test is
encountered, its result and consumption length are exactly the first
failure; otherwise it resumes the continuation with g(j), preserving
the good chronological streamPrefix. -/
theorem readServiceCorrectIn (E : List Value) (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (j q : Nat) (k : Value) (hgood : GoodPrefix p g q) :
    let op := Numeric.dispatch (combinedDispatcher source p)
    let C := codesAt source.length
    (∃ i r, FirstFailure p g i r ∧
      RunComp op g (.app (readService C) (.num j)) E (storeCode (streamPrefix g q)) k q (.num i) r) ∨
    (∃ r, GoodPrefix p g r ∧ j<r ∧ q≤r ∧
      ∀ f v s z, Stream.Apply op g k (.num (g j)) r f s →
        Stream.Apply op g f (.num (storeCode (streamPrefix g r))) s v z →
        RunComp op g (.app (readService C) (.num j)) E (storeCode (streamPrefix g q)) k q v z) := by
  obtain ⟨out,ho⟩ := fillPlanExists p g (streamPrefix g q) q (j+1-(streamPrefix g q).length)
  have hinv := fillPrefixInvariant p g q _ out hgood ho
  have hr := readServicePlanIn E source p g (streamPrefix g q) j q k out ho
  dsimp
  cases out with
  | abort i r => exact Or.inl ⟨i,r,hinv,hr⟩
  | success ys r =>
    have hlen := fillSuccessLength ho
    obtain ⟨he,hgood'⟩ := hinv
    have hj : j<r := by rw [prefixLength] at hlen; omega
    have hq : q≤r := by omega
    refine Or.inr ⟨r,hgood',hj,hq,?_⟩
    subst ys
    simpa [prefixLookup g r j hj] using hr

theorem readServiceCorrect (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (j q : Nat) (k : Value) (hgood : GoodPrefix p g q) :
    let op := Numeric.dispatch (combinedDispatcher source p)
    let C := codesAt source.length
    (∃ i r, FirstFailure p g i r ∧
      RunComp op g (.app (readService C) (.num j)) [] (storeCode (streamPrefix g q)) k q (.num i) r) ∨
    (∃ r, GoodPrefix p g r ∧ j<r ∧ q≤r ∧
      ∀ f v s z, Stream.Apply op g k (.num (g j)) r f s →
        Stream.Apply op g f (.num (storeCode (streamPrefix g r))) s v z →
        RunComp op g (.app (readService C) (.num j)) [] (storeCode (streamPrefix g q)) k q v z) :=
  readServiceCorrectIn [] source p g j q k hgood

#print axioms fillPrefixInvariant
#print axioms readServiceCorrect

end ParameterFreeReaders.CPS

