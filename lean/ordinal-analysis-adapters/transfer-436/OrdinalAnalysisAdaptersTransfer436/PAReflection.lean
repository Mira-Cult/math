import OrdinalAnalysis.Scoped
import PRALogic.Completeness
import PRALogic.ModelArithmetic
import PRALogic.NumericalCertificates
import ArithmeticCodingMathlib.NumericCourse
import ArithmeticCodingMathlib.PrimrecBridge
import ArithmeticCodingMathlib.SyntaxPR
import PALogic.PRNumeralProof
import OrdinalAnalysisAdaptersPA436.ProofTheory
import OrdinalAnalysisAdaptersPA436.Certificates
import OrdinalAnalysisAdaptersPAMathlib436.TowerExhaustion
import PALogic.DerivationBuilders
import OrdinalAnalysis.ReflectionGrowth

/-!
# A fixed fast-growing stack and the PA reflection question

Search terms · PA uniform Π₂ reflection | ε₀ diagonal | tower stack |
least stopping time | provably total functions | Σ₁ witness bound

The machine uses the existing CNF notation and fundamental sequences. It
sees only its stack and counter. No PA proof, proof search or fast-growing
function is used in a step. Its diagonal starts at tower (n+1) with input n.
All bounds below concern its actual first empty stack. We use the PA
cut-elimination theorem in the metatheory. No quantified object-PRA
implication is asserted here.
-/
set_option autoImplicit false

namespace OrdinalAnalysis.PAReflection
open PALogic.Spec.PA BeeperPA.Ordinal BeeperPA.Ordinal.E0 BeeperPA.CutElim
open BeeperPA.Ordinal.Coding (tower tower_cnf)
open OrdinalAnalysisAdaptersPA436 OrdinalAnalysisAdaptersPAMathlib436

abbrev State := List E0 × Nat

def step : State → State
  | ([], x) => ([], x)
  | (a :: tail, x) =>
    if a = 0 then (tail, x+1)
    else if a.isSucc then (List.replicate (x+1) (fund a 0) ++ tail, x)
    else (fund a x :: tail, x)

def run : Nat → State → State
  | 0, s => s
  | t+1, s => run t (step s)

theorem run_add (t u : Nat) (s : State) : run (t+u) s = run u (run t s) := by
  induction t generalizing s with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

theorem fixed (t x : Nat) : run t ([], x) = ([], x) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- An arbitrary caller stack is preserved. This lets us iterate a
subcomputation by placing several copies of its input ordinal on top. -/
theorem frame (a : E0) (x : Nat) (rest : List E0) :
    ∃ t, run t (a :: rest, x) = (rest, F a x) := by
  induction a using wf_lt.induction generalizing x rest with
  | h a ih =>
    by_cases hz : a = 0
    · subst a
      exact ⟨1, by rw [F_zero_eq]; rfl⟩
    cases hs : a.isSucc with
    | false =>
      obtain ⟨t, ht⟩ := ih (fund a x) (fund_lt hz x) x rest
      exact ⟨t+1, by rw [run, step, ite_eq_right hz, hs, F_limit_eq hz hs]; exact ht⟩
    | true =>
      let b := fund a 0
      have reps (k : Nat) (tail : List E0) :
          ∃ t, run t (List.replicate k b ++ tail, x) = (tail, iterNat (F b) k x) := by
        induction k generalizing tail with
        | zero => exact ⟨0,rfl⟩
        | succ k prev =>
          obtain ⟨t,ht⟩ := prev (b :: tail)
          obtain ⟨u,hu⟩ := ih b (fund_lt hz 0) (iterNat (F b) k x) tail
          refine ⟨t+u, ?_⟩
          rw [List.replicate_succ', List.append_assoc, List.singleton_append, run_add, ht]
          exact hu
      obtain ⟨t,ht⟩ := reps (x+1) rest
      exact ⟨t+1, by rw [run, step, ite_eq_right hz, hs, F_isSucc_eq hs]; exact ht⟩

def level (n : Nat) : E0 := ⟨tower (n+1), tower_cnf (n+1)⟩
def start (n : Nat) : State := ([level n], n)
def halted (n t : Nat) : Prop := (run t (start n)).1 = []

instance (n t : Nat) : Decidable (halted n t) :=
  inferInstanceAs (Decidable ((run t (start n)).1 = []))

theorem termination (n : Nat) : ∃ t, halted n t := by
  obtain ⟨t,ht⟩ := frame (level n) n []
  exact ⟨t, congrArg Prod.fst ht⟩

def clock (n : Nat) : Nat := Nat.find (termination n)

theorem empty_eq {s : State} (h : s.1 = []) : s = ([], s.2) := Prod.ext h rfl

theorem exactTime (n t : Nat) : clock n ≤ t ↔ halted n t := by
  constructor
  · intro ht
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    have h : halted n (clock n) := Nat.find_spec (termination n)
    unfold halted at *
    rw [run_add, empty_eq h, fixed]
  · exact Nat.find_min' (termination n)

theorem output {n t : Nat} (h : halted n t) :
    run t (start n) = ([], F (level n) n) := by
  obtain ⟨u,hu⟩ := frame (level n) n []
  change run u (start n) = _ at hu
  have a := run_add t u (start n)
  have b := run_add u t (start n)
  unfold halted at h
  rw [Nat.add_comm t, b, hu, fixed] at a
  rw [empty_eq h, fixed] at a
  rw [empty_eq h]
  exact a.symm

theorem counter (s : State) (t : Nat) : (run t s).2 ≤ s.2 + t := by
  induction t generalizing s with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h : (step s).2 ≤ s.2+1 := by
      rcases s with ⟨_|⟨a,as⟩,x⟩
      · exact Nat.le_succ _
      · simp only [step]
        split <;> [exact Nat.le_refl _; split <;> exact Nat.le_succ _]
    exact Nat.le_trans (ih (step s)) (by omega)

theorem output_le {n t : Nat} (h : halted n t) :
    F (level n) n ≤ n+t := by
  have e := counter (start n) t
  rw [output h] at e
  exact e

theorem tower_bound (a : E0) : ∃ N, ∀ n, N ≤ n → a < level n := by
  obtain ⟨N,hN⟩ := e0TowerExhaustion.exhaustive a.val a.property
  refine ⟨N,fun n hn => ?_⟩
  exact (e0TowerExhaustion.nested N (n+1) (Nat.le_succ_of_le hn) a.val hN).2

theorem extra (a : E0) (n : Nat) : F a n + n ≤ F (a+1) n := by
  rw [F_succ_eq]
  suffices ∀ i, F a n + i ≤ iterNat (F a) (i+1) n from this n
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (F_gt_self a _))

/-- Any halting time, including the least one, strictly exceeds F_a(n)
after a threshold independent of the chosen trace. -/
theorem outruns (a : E0) :
    ∃ N, ∀ n, N ≤ n → ∀ t, halted n t → F a (max n 1) < t := by
  let b := (a+1)+1
  obtain ⟨N,hN⟩ := tower_bound b
  refine ⟨N + norm b + 1, ?_⟩
  intro n hn t ht
  have le : F b n ≤ F (level n) n := F_le_of_lt_norm (hN n (by omega)) (by omega)
  have e := output_le ht
  have e₁ := extra a n
  have e₂ : F (a+1) n + n ≤ F b n := extra (a+1) n
  rw [Nat.max_eq_left (by omega : 1 ≤ n)]
  omega

/-- The fixed fragment and concrete Hilbert checker. The two-variable
restriction is on free variables only. Extra existential and bounded
universal quantifiers in the matrix are permitted by Sigma1Form. -/
def fragment (b : Form) := Sigma1Form b ∧ ∀ i ∈ b.freeVars, i = 0 ∨ i = 1
def sentence (b : Form) : Form := .all 0 (.ex 1 b)
def proved (b : Form) := ∃ c : Certificate, c.check (sentence b) = true
def reflects := UniformReflection proved fragment (fun b => SentenceTrue (sentence b))

theorem admission {b : Form} (hf : fragment b) (h : proved b) : piTwoAdmission b := by
  obtain ⟨c,hc⟩ := h
  exact ⟨hf.1,hf.2,Certificate.accepts_sound ((Certificate.check_exact _ _).mp hc)⟩

/-- The stopping-time bound for each certified conclusion holds at *all*
inputs with one shift. The proof uses the existing external bounding
theorem. It does not synthesize a numerical shift from a proof code. -/
theorem shifted {b : Form} (hf : fragment b) (h : proved b) :
    ∃ N, ∀ n t, halted (n+N) t → ∃ w, w < t ∧ witnessMeaning b n w := by
  obtain ⟨a,ha⟩ := paWitnessBound.sound _ (admission hf h)
  obtain ⟨N,hN⟩ := outruns a
  refine ⟨N,fun n t ht => ?_⟩
  obtain ⟨w,hw,hm⟩ := ha n
  have e : F a (max n 1) ≤ F a (max (n+N) 1) := F_mono_right (by omega)
  exact ⟨w,Nat.lt_of_le_of_lt (Nat.le_trans hw e) (hN _ (by omega) t ht), hm⟩

theorem reflection_from_runs (total : ∀ m, ∃ t, halted m t) : reflects := by
  intro b hf hp env n
  obtain ⟨N,hN⟩ := shifted hf hp
  obtain ⟨t,ht⟩ := total (n+N)
  obtain ⟨w,_,hw⟩ := hN n t ht
  exact fun no => no w (hw _ (by simp [Env.update]) (by simp [Env.update]))

/-- For use under the uniform Π₂ schema we take matrices b(n) whose
witness is a time bound independent of the dummy universal input. This
conditional reverse direction isolates the missing production of proofs. -/
theorem runs_from_reflection (R : reflects) (b : Nat → Form)
    (shape : ∀ n, fragment (b n)) (cert : ∀ n, proved (b n))
    (valid : ∀ n t, (b n).holds ((show Env from fun _ => 0).update 1 t) → halted n t) :
    ∀ n, ∃ t, halted n t := by
  intro n
  have h := R _ (shape n) (cert n) (fun _ => 0) 0
  by_contra hn
  apply h
  intro t ht
  apply hn
  have e : (show Env from fun _ => 0).update 0 0 = (fun _ => 0) := by
    funext i
    simp [Env.update]
  rw [e] at ht
  exact ⟨t, valid n t ht⟩

/-- Certification uses a true graph equation at every standard input and
output together with a literal PA certificate of totality. Graph
functionality is required externally. No internal uniqueness proof is
needed. The family includes every such Σ₁ graph. -/
structure Program where
  body : Form
  value : Nat → Nat

def certified (p : Program) :=
  fragment p.body ∧ proved p.body ∧ ∀ n t, witnessMeaning p.body n t ↔ p.value n = t

theorem dominance :
    Capability.Strength.ProvablyTotalDominance certified Program.value clock := by
  constructor
  intro p hp
  obtain ⟨a,ha⟩ := paWitnessBound.sound _ (admission hp.1 hp.2.1)
  obtain ⟨N,hN⟩ := outruns a
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨t,ht,hm⟩ := ha n
  rw [(hp.2.2 _ _).mp hm]
  exact Nat.lt_of_le_of_lt ht (hN n hn _ (Nat.find_spec (termination n)))

theorem nextStages :
    Capability.Strength.NextStageDominance certified Program.value
      (growthStages (fun n => max (n+1) (clock n)) 0) :=
  dominance.nextStages _ 0 (fun n => Nat.le_max_right _ _) (fun n => by omega)

/-- For every faithful matrix, a PA proof of totality would conflict
with its PA ordinal bound on the first existential witness. -/
theorem noTimeBound {b : Form} (hf : fragment b)
    (valid : ∀ n t, witnessMeaning b n t → halted n t) : ¬ proved b := by
  intro hp
  obtain ⟨a,ha⟩ := paWitnessBound.sound _ (admission hf hp)
  obtain ⟨N,hN⟩ := outruns a
  obtain ⟨t,ht,hm⟩ := ha N
  exact Nat.not_lt_of_le ht (hN N (Nat.le_refl _) t (valid N t hm))

/-- The roster contains in particular every PA polynomial term in
one variable. This test also checks the binder order. -/
theorem termCertified (a : Term) (ha : ∀ v ∈ a.vars, v = 0) :
    certified ⟨.eq a (.var 1), fun n => a.eval (fun _ => n)⟩ := by
  refine ⟨⟨.eq _ _, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [Form.freeVars,Term.vars,List.mem_append,List.mem_singleton] at hi
    exact hi.imp_left (ha i)
  · have h : Derives (.all 0 (.ex 1 (.eq a (.var 1)))) := by
      apply Derives.gen
      apply PALogic.PAControls.ex_intro (s := a) (x := 1) (p := .eq a (.var 1)) trivial
      have e : a.subst 1 a = a := by
        apply PALogic.PAControls.term_subst_of_not_mem
        intro h
        cases ha 1 h
      change Derives (.eq (a.subst 1 a) a)
      rw [e]
      exact Derives.eqRefl _
    obtain ⟨c,hc⟩ := Certificate.complete h
    exact ⟨c,(Certificate.check_exact _ _).mpr hc⟩
  · intro n t
    have e (v : Env) (h : v 0 = n) : a.eval v = a.eval (fun _ => n) := by
      apply term_eval_congr
      intro i hi
      rw [ha i hi]
      exact h
    constructor
    · intro h
      let v := (show Env from fun _ => n).update 1 t
      have h₀ : v 0 = n := rfl
      have ht : a.eval v = t := h v h₀ rfl
      exact (e v h₀).symm.trans ht
    · intro h v h₀ h₁
      exact (e v h₀).trans (h.trans h₁.symm)

namespace Numeric
open ArithmeticCodingMathlib Aperture.ComputabilityBridge Aperture.Batch
open BeeperPA.Ordinal.Coding

/-- The same numerical constructor codes both the CNF pairing
operation and a push on an ordinal stack. -/
def push (a r : Nat) := encode a r + 1
theorem pushPrim : Primrec₂ push := Primrec.succ.comp pairPrim

def copies (n a r : Nat) := (push a)^[n] r
theorem copiesPrim {A : Type} [Primcodable A] {n a r : A → Nat}
    (hn : Primrec n) (ha : Primrec a) (hr : Primrec r) :
    Primrec (fun x => copies (n x) (a x) (r x)) :=
  Primrec.nat_iterate hn hr (h := fun x => push (a x))
    (pushPrim.comp (ha.comp Primrec.fst) Primrec.snd)

theorem repeatCode (n : Nat) (e : RawE0) :
    copies n (code e) 0 = code (repeatOmega e n) := by
  unfold copies
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, repeatOmega, code_cons]; rfl

theorem pred_eq (n : Nat) (a : RawE0) :
    predSuccRaw a = if isSuccRaw a then some (rawFund n a) else none := by
  induction a with
  | zero => rfl
  | cons e r _ ih =>
    cases r with
    | zero => cases e <;> rfl
    | cons f s =>
      rw [predSuccRaw,ih]
      cases hs : isSuccRaw (.cons f s) <;> simp [hs,rawFund]

abbrev Info := Bool × Nat
def nilInfo : Info := (false,0)

def node (n e r : Nat) (l t : Info) : Info :=
  if r = 0 then
    if e = 0 then (true,0)
    else (false, bif l.1 then copies (n+1) l.2 0 else push l.2 0)
  else (t.1, push e t.2)

theorem nodePrim {A : Type} [Primcodable A] {n e r : A → Nat} {l t : A → Info}
    (hn : Primrec n) (he : Primrec e) (hr : Primrec r) (hl : Primrec l) (ht : Primrec t) :
    Primrec (fun x => node (n x) (e x) (r x) (l x) (t x)) :=
  Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp he (Primrec.const 0)) (Primrec.const _)
      ((Primrec.const false).pair (Primrec.cond (Primrec.fst.comp hl)
        (copiesPrim (Primrec.succ.comp hn) (Primrec.snd.comp hl) (Primrec.const 0))
        (pushPrim.comp (Primrec.snd.comp hl) (Primrec.const 0)))))
    ((Primrec.fst.comp ht).pair (pushPrim.comp he (Primrec.snd.comp ht)))

def info (n : Nat) (a : RawE0) : Info := (isSuccRaw a,code (rawFund n a))

theorem node_ok (n : Nat) (e r : RawE0) :
    node n (code e) (code r) (info n e) (info n r) = info n (.cons e r) := by
  cases r with
  | cons f s =>
    simp only [node,code_cons,Nat.succ_ne_zero,↓reduceIte]
    cases e <;> simp [info,isSuccRaw,rawFund,push,code_cons]
  | zero =>
    cases e with
    | zero => rfl
    | cons f s =>
      simp only [node,code_zero,code_cons,Nat.succ_ne_zero,↓reduceIte]
      unfold info
      rw [rawFund,pred_eq n]
      cases hs : isSuccRaw (.cons f s) <;> simp [isSuccRaw,push,code_cons,repeatCode]

def tab (n i : Nat) (v : List Info) : Info :=
  let e := (decode (i-1)).1
  let r := (decode (i-1)).2
  if i = 0 then nilInfo else
    node n e r (previous nilInfo i v e) (previous nilInfo i v r)

theorem dataPrim : Primrec₂ (courseValue tab) := by
  apply courseValue_prim
  let A := Nat × Nat × List Info
  have hi : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : A => p.2.2) := Primrec.snd.comp Primrec.snd
  have h := Primrec.nat_sub.comp hi (Primrec.const 1)
  have he := firstPrim.comp h
  have hr := secondPrim.comp h
  apply Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const nilInfo)
  exact nodePrim Primrec.fst he hr
    ((previous_prim nilInfo).comp (hi.pair (hv.pair he)))
    ((previous_prim nilInfo).comp (hi.pair (hv.pair hr)))

theorem data_ok (n : Nat) (a : RawE0) :
    courseValue tab n (code a) = info n a := by
  induction a with
  | zero => rfl
  | cons e r ih jh =>
    rw [courseValue,tab,code_cons,Nat.add_sub_cancel,decoded,ite_eq_right (Nat.succ_ne_zero _)]
    rw [previous_correct _ _ _ _ _ (Nat.lt_succ_of_le (pair_le_left _ _)),
        previous_correct _ _ _ _ _ (Nat.lt_succ_of_le (pair_le_right _ _)), ih,jh,node_ok]

def stack : List E0 → Nat
  | [] => 0
  | a :: tail => push (code a.val) (stack tail)

theorem stack_copies (k : Nat) (a : E0) (tail : List E0) :
    copies k (code a.val) (stack tail) = stack (List.replicate k a ++ tail) := by
  unfold copies
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,List.replicate_succ,List.cons_append,stack]

def state (s : State) := (stack s.1, s.2)

/-- A fully numerical step. The course table evaluates the successor
flag and the n-th fundamental sequence at once. -/
def move (p : Nat × Nat) : Nat × Nat :=
  let a := (decode (p.1-1)).1
  let r := (decode (p.1-1)).2
  let d := courseValue tab p.2 a
  if p.1 = 0 then p
  else if a = 0 then (r, p.2+1)
  else (bif d.1 then copies (p.2+1) d.2 r else push d.2 r, p.2)

theorem movePrim : Primrec move := by
  have hi : Primrec (fun p : Nat × Nat => p.1 - 1) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const _)
  have ha := firstPrim.comp hi
  have hr := secondPrim.comp hi
  have hd := dataPrim.comp Primrec.snd ha
  have hx : Primrec (fun p : Nat × Nat => p.2 + 1) := Primrec.succ.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (hr.pair hx)
      ((Primrec.cond (Primrec.fst.comp hd)
        (copiesPrim hx (Primrec.snd.comp hd) hr)
        (pushPrim.comp (Primrec.snd.comp hd) hr)).pair Primrec.snd))

theorem move_ok (s : State) : move (state s) = state (step s) := by
  rcases s with ⟨_|⟨a,r⟩,x⟩
  · rfl
  simp only [move,state,stack,push,Nat.add_sub_cancel,decoded,Nat.succ_ne_zero,
    ↓reduceIte,step,data_ok]
  by_cases h : a = 0
  · subst a
    rfl
  have z : code a.val ≠ 0 := fun he => h (Subtype.ext (code_inj (b := .zero) he))
  have d : code (rawFund x a.val) = code (fund a x).val := by simp [fund,h]
  rw [ite_eq_right z,ite_eq_right h]
  unfold info
  change (bif a.isSucc then copies (x+1) (code (rawFund x a.val)) (stack r)
    else push (code (rawFund x a.val)) (stack r), x) = _
  rw [d]
  cases hs : a.isSucc with
  | false => rfl
  | true =>
    rw [fund_eq_fund_zero_of_isSucc hs x, stack_copies]
    rfl

theorem initPrim : Primrec (fun n => state (start n)) := by
  have he : Primrec (fun n => code (tower n)) := by
    have hp : Primrec₂ (fun (_ x : Nat) => push x 0) :=
      pushPrim.comp Primrec.snd (Primrec.const 0)
    apply (Primrec.nat_rec₁ (code (tower 0)) hp).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show tower (n+1) = .cons (tower n) .zero from rfl,code_cons]
      exact congrArg (fun z => push z 0) ih
  exact (pushPrim.comp (he.comp Primrec.succ) (Primrec.const 0)).pair Primrec.id

def remaining (n t : Nat) := (move^[t] (state (start n))).1

theorem remainingPrim : Primrec₂ remaining :=
  Primrec.fst.comp (Primrec.nat_iterate Primrec.snd (initPrim.comp Primrec.fst)
    (h := fun (_ : Nat × Nat) => move) (movePrim.comp Primrec.snd))

theorem iterate_ok (t : Nat) (s : State) : move^[t] (state s) = state (run t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,move_ok,ih,run]

theorem remaining_ok (n t : Nat) : remaining n t = 0 ↔ halted n t := by
  rw [remaining,iterate_ok]
  unfold halted state
  cases (run t (start n)).1 <;> simp [stack,push]

end Numeric

open Aperture.Bridge PALogic.PRRepresentation PALogic.PAControls PALogic.PATrace

theorem pos_sigma (p : PosForm) (hp : p.WellScoped) : Sigma1Form p.toForm := by
  induction p with
  | top => exact .top
  | bot => exact .bot
  | eq _ _ => exact .eq _ _
  | lt _ _ => exact .lt _ _
  | and _ _ ih jh => exact .and (ih hp.1) (jh hp.2)
  | or _ _ ih jh => exact .or (ih hp.1) (jh hp.2)
  | ex _ _ ih => exact .ex _ (ih hp)
  | bEx _ _ _ ih => exact .bEx _ _ (ih hp.2)
  | bAll _ _ _ ih => exact .bAll _ _ hp.1 (ih hp.2)

/-- A literal numerical program for the stack after the specified fuel.
The existence theorem uses the Mathlib-to-literal-PR conversion. Below we
prove independence for *every* correct code. -/
def Correct (p : PR 2) := ∀ n t, test p n t = Numeric.remaining n t

theorem hasCode : ∃ p, Correct p :=
  Aperture.ComputabilityBridge.literalPR₂ Numeric.remainingPrim

def args (a : Term) : Fin 2 → Term := Fin.cases a (fun _ => .var 1)
def matrix (p : PR 2) (a : Term) := compile p (args a) .zero

theorem matrix_fragment (p : PR 2) (a : Term) (ha : ∀ v ∈ a.vars, v = 0) :
    fragment (matrix p a) := by
  constructor
  · unfold matrix
    rw [← compilePos_toForm]
    exact pos_sigma _ (compilePos_scoped _ _ _)
  · intro v hv
    rcases compile_scope p _ _ v hv with h|⟨i,h⟩
    · contradiction
    · revert h
      refine Fin.cases (fun h => .inl (ha v h)) (fun _ h => .inr ?_) i
      exact List.mem_singleton.mp h

theorem meaning {p : PR 2} (hp : Correct p) (a : Term) (e : Env) :
    (matrix p a).holds e ↔ halted (a.eval e) (e 1) := by
  rw [matrix,compileCorrect,← Numeric.remaining_ok, ← hp]
  have v : (fun i => (args a i).eval e) = cons (a.eval e) (cons (e 1) Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  rw [v]
  rfl

/-- The precise family of PA proofs needed for the reverse direction.
No unbounded search or termination hypothesis occurs in this definition. -/
def individual (p : PR 2) (n : Nat) := matrix p (.num n)

theorem individualMeaning {p : PR 2} (hp : Correct p) (n : Nat) (e : Env) :
    (individual p n).holds e ↔ halted n (e 1) := by
  rw [individual,meaning hp,eval_num]

theorem fromIndividualProofs {p : PR 2} (hp : Correct p)
    (R : reflects) (cert : ∀ n, proved (individual p n)) :
    ∀ n, ∃ t, halted n t :=
  runs_from_reflection R (individual p)
    (fun n => matrix_fragment p (.num n) (by simp [vars_num]))
    cert (fun n _ h => (individualMeaning hp n _).mp h)

/-- A supplied terminating trace gives the corresponding individual PA
proof. This does not build the unbounded family of proofs in PRA. Using
termination to fill the premise of fromIndividualProofs would be circular. -/
theorem individualOfRun {p : PR 2} (hp : Correct p) {n t : Nat} (h : halted n t) :
    proved (individual p n) := by
  let q := PosForm.ex 1 (compilePos p (args (.num n)) .zero)
  have eq : q.toForm = .ex 1 (individual p n) := by
    simp only [q,PosForm.toForm,compilePos_toForm,individual,matrix]
  have d : Derives q.toForm := by
    apply PosForm.sigma1_complete
    · rw [eq]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      simp only [Form.ex,Form.freeVars,List.mem_filter,bne_iff_ne] at hv
      rcases compile_scope p _ _ v hv.1 with he|⟨i,hi⟩
      · contradiction
      · revert hi
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hi
          have : v ∈ (Term.num n).vars := hi
          simp [vars_num] at this
        · intro hi
          exact hv.2 (List.mem_singleton.mp hi)
    · exact compilePos_scoped _ _ _
    · rw [eq,ex_holds]
      exact ⟨t,(individualMeaning hp n _).mpr h⟩
  rw [eq] at d
  obtain ⟨c,hc⟩ := Certificate.complete (Derives.gen 0 d)
  exact ⟨c,(Certificate.check_exact _ _).mpr hc⟩

def claim (p : PR 2) : Form := sentence (matrix p (.var 0))

theorem claimMeaning {p : PR 2} (hp : Correct p) :
    SentenceTrue (claim p) ↔ ∀ n, ∃ t, halted n t := by
  constructor
  · intro h n
    obtain ⟨t,ht⟩ := (ex_holds _ _ _).mp (h (fun _ => 0) n)
    exact ⟨t,(meaning hp _ _).mp ht⟩
  · intro h e n
    obtain ⟨t,ht⟩ := h n
    exact (ex_holds _ _ _).mpr ⟨t,(meaning hp _ _).mpr ht⟩

theorem independenceOfCode {p : PR 2} (hp : Correct p) :
    Capability.Strength.IndependenceSpec Derives Form.neg SentenceTrue (claim p) := by
  have ht := (claimMeaning hp).mpr termination
  refine ⟨ht, ?_, ?_⟩
  · intro d
    obtain ⟨c,hc⟩ := Certificate.complete d
    refine noTimeBound (matrix_fragment p (.var 0) (by simp [Term.vars])) ?_
      ⟨c,(Certificate.check_exact _ _).mpr hc⟩
    intro n t h
    let e : Env := fun i => if i = 0 then n else t
    exact (meaning hp _ e).mp (h e rfl rfl)
  · intro d
    exact PALogic.pa_sound d (fun _ => 0) (ht _)

/-- One fixed syntax tree selected once from the literal representation
theorem. Choice is confined to that selection, never a machine step,
input-dependent witness or certificate. -/
noncomputable def selected : PR 2 := Classical.choose hasCode

theorem independence :
    Capability.Strength.IndependenceSpec Derives Form.neg SentenceTrue (claim selected) :=
  independenceOfCode (Classical.choose_spec hasCode)


namespace Internal
open Aperture.PRA Aperture.PRA.Object Aperture.Code

/-- The guard makes persistence available in every PRA model, even
before the interpretation of the inner course table in that model.
At a natural input, it computes the very same stack code. -/
def core (p : PR 2) : PR 2 :=
  .recN (two p (.proj 0) .zero)
    (chooseZero (.proj 0) .zero (two p (.proj 2) (inc (.proj 1))))

def latch (p : PR 2) : PR 2 := two (core p) (.proj 1) (.proj 0)

theorem latchModel {M : Type} [Ops M] [Model M] (p : PR 2) (x t : M) :
    at2 (latch p) x t = at2 (core p) t x := by
  unfold latch at2
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem coreS {M : Type} [Ops M] [Model M] (p : PR 2) (x t : M) :
    at2 (core p) (S t) x = Aperture.PRA.cond (at2 (core p) t x) Z (at2 p x (S t)) := by
  unfold core at2
  rw [Equations.recS,chooseE,Equations.proj,Equations.zero,twoE,Equations.proj,incE,Equations.proj]
  rfl

theorem correct {p : PR 2} (hp : Correct p) : Correct (latch p) := by
  intro n t
  change at2 (latch p) n t = _
  rw [latchModel]
  induction t with
  | zero =>
    change at2 (core p) Z n = _
    unfold core at2
    rw [Equations.recZ,twoE,
      Equations.proj,Equations.zero]
    exact hp n 0
  | succ t ih =>
    change at2 (core p) (S t) n = _
    rw [coreS,ih]
    by_cases h : Numeric.remaining n t = 0
    · have hz : Numeric.remaining n t = Z := h
      rw [hz,condZ]
      exact ((Numeric.remaining_ok n (t+1)).mpr
        ((exactTime _ _).mp (Nat.le_succ_of_le
          ((exactTime _ _).mpr ((Numeric.remaining_ok _ _).mp h))))).symm
    · rw [condNZ (show Numeric.remaining n t ≠ Z from h)]
      exact hp n (t+1)

theorem longer {M : Type} [Ops M] [Model M] (p : PR 2) (x t d : M)
    (h : at2 (latch p) x t = Z) : at2 (latch p) x (t ⊕ₚ d) = Z := by
  rw [latchModel] at h ⊢
  refine Model.induction (fun z => at2 (core p) (t ⊕ₚ z) x = Z)
    (.eq (.bin _ (.bin _ .arg (.par t)) (.par x)) (.par Z)) ?_ ?_ d
  · rw [addZ]
    exact h
  · intro z hz
    rw [addS,coreS,hz,condZ]

def stops (p : PR 2) (x t : Tm) : Fm := .eq (.two p x t) .zero

def persistence (p : PR 2) : Fm :=
  .imp (stops p (.var 0) (.var 1))
    (stops p (.var 0) (.two plus (.var 2) (.var 1)))

/-- A literal free-variable PRA implication, with no assumptions or
extra axioms and with all three variables unrestricted. -/
theorem persistent (p : PR 2) :
    Aperture.PRA.Object.Derives plain [] (persistence (latch p)) := by
  apply Aperture.PRA.Object.complete
  intro M o m _ ν _
  simp only [persistence,stops,Fm.holds,Tm.valTwo,Tm.valZero]
  exact longer p (ν 0) (ν 1) (ν 2)

theorem checkedPersistence (p : PR 2) :
    ∃ c, Aperture.PRA.Object.Certificates.check c ⟨[], persistence (latch p)⟩ = true := by
  obtain ⟨c,h⟩ := Aperture.PRA.Object.Certificates.complete (persistent p)
  exact ⟨c,(Aperture.PRA.Object.Certificates.check_exact _ _).mpr h⟩

open Aperture.PRA.Object.Certificates (Checked)
open Aperture.PRA.Object.Certificates.Numerical (numeral evaluate)

/-- Given a concrete time and an actual trace ending in an empty stack,
emit a literal PRA proof of the corresponding closed numerical equation.
This is a numeralwise proof producer, with no quantified totality axiom. -/
def checkTime {p : PR 2} (hp : Correct p) (n t : Nat) (h : halted n t) :
    Checked ⟨[], stops p (numeral n) (numeral t)⟩ := by
  let v := cons n (cons t Fin.elim0)
  have ev : p.eval v = 0 := (hp n t).trans ((Numeric.remaining_ok n t).mpr h)
  have xs : (fun i => numeral (v i)) = Aperture.PRA.push (numeral n)
      (Aperture.PRA.push (numeral t) Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have c : Checked ⟨[], .eq (.op p (fun i => numeral (v i))) (numeral (p.eval v))⟩ :=
    evaluate p v
  rw [xs,ev] at c
  exact c

theorem rawTime {p : PR 2} (hp : Correct p) (n t : Nat) (h : halted n t) :
    Aperture.PRA.Object.Certificates.rawCheck (checkTime hp n t h).request = true :=
  (checkTime hp n t h).raw_check_true

end Internal

namespace Selection
open Scoped

def key : Adapters.AdapterKey := ⟨"PA", "CNF fast-growing diagonal, first empty stack", none⟩

structure Data where
  start : Nat → State
  step : State → State
  time : Nat → Nat
  program : PR 2

abbrev Request := Scope Data (Program → Prop) Unmeasured

noncomputable def request : Request :=
  ⟨.theory Certificates.presentation, ⟨start,step,clock,Internal.latch selected⟩,
    certified, .unmeasured, .host, none⟩

abbrev Dominates (s : Request) :=
  Capability.Strength.ProvablyTotalDominance s.admitted Program.value s.presentation.time

abbrev Stages (s : Request) :=
  Capability.Strength.NextStageDominance s.admitted Program.value
    (growthStages (fun n => max (n+1) (s.presentation.time n)) 0)

abbrev Independent (s : Request) :=
  Capability.Strength.IndependenceSpec Derives Form.neg SentenceTrue (claim s.presentation.program)

noncomputable instance dominanceAt : At request key (Fixed request Dominates) :=
  Scoped.install _ _ _ dominance

noncomputable instance stagesAt : At request key (Fixed request Stages) :=
  Scoped.install _ _ _ nextStages

noncomputable instance independenceAt : At request key (Fixed request Independent) :=
  Scoped.install _ _ _ (independenceOfCode (Internal.correct (Classical.choose_spec hasCode)))

theorem stoppingExact (n t : Nat) :
    test request.presentation.program n t = 0 ↔ request.presentation.time n ≤ t := by
  change test (Internal.latch selected) n t = 0 ↔ clock n ≤ t
  rw [Internal.correct (show Correct selected from Classical.choose_spec hasCode),
    Numeric.remaining_ok,exactTime]

theorem stoppingDominance :
    Capability.Strength.ProvablyTotalDominance certified Program.value clock :=
  Scoped.read request key Dominates

theorem stoppingStages :
    Capability.Strength.NextStageDominance certified Program.value
      (growthStages (fun n => max (n+1) (clock n)) 0) :=
  Scoped.read request key Stages

theorem stoppingIndependent :
    Capability.Strength.IndependenceSpec Derives Form.neg SentenceTrue
      (claim (Internal.latch selected)) :=
  Scoped.read request key Independent

end Selection
end OrdinalAnalysis.PAReflection
