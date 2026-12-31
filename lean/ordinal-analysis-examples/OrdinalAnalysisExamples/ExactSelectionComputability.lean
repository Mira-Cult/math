import OrdinalAnalysisExamples.RelativeSearch
import OrdinalAnalysisExamples.EnumerableStages

/-! The oracle equivalence for exact finite rank selection (Article 1,
Proposition 5.4). Natural-number codecs are explicit. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open OrdinalProperties.Selection

def Decides (O : Oracle) (C : Nat → Prop) : Prop :=
  ∃ d : Nat → Nat, TotalIn O d ∧ ∀ n, d n = 1 ↔ C n

def inputCode : Input → Nat
  | .even n => 3*n
  | .ask n => 3*n+1
  | .witness n t => 3*Nat.pair n t+2

def inputDecode (k : Nat) : Input :=
  if k % 3 = 0 then .even (k/3)
  else if k % 3 = 1 then .ask (k/3)
  else .witness (Nat.unpair (k/3)).1 (Nat.unpair (k/3)).2

@[simp] theorem inputRoundTrip (i : Input) : inputDecode (inputCode i) = i := by
  cases i with
  | even n => simp [inputDecode,inputCode,Nat.mul_comm 3]
  | ask n => simp [inputDecode,inputCode,Nat.mul_comm 3]; omega
  | witness n t =>
    have mod : (3*Nat.pair n t+2) % 3 = 2 := by omega
    have div : (3*Nat.pair n t+2) / 3 = Nat.pair n t := by omega
    simp [inputDecode,inputCode,mod,div]

def effectiveSelector (O : Oracle) (h : Hit) : Prop :=
  ∃ s : Selector h, TotalIn O (fun n => inputCode (s.select n))

theorem witnessCode (i : Input) :
    (inputCode i) % 3 = 2 ↔ isWitness i = true := by
  cases i <;> simp [inputCode,isWitness]

theorem selectorLower {O : Oracle} {h : Hit} (sel : effectiveSelector O h) :
    Decides O (fun n => ∃ t, h n t = true) := by
  obtain ⟨s,hs⟩ := sel
  let check := fun k : Nat => bif k % 3 == 2 then 1 else 0
  have checkPR : Primrec check :=
    Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))
      (Primrec.const 2)) (Primrec.const 1) (Primrec.const 0)
  have oddPR : Primrec (fun n : Nat => 2*n+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  refine ⟨fun n => check (inputCode (s.select (2*n+1))),
    comp (prim checkPR) (comp hs (prim oddPR)), ?_⟩
  intro n
  simp [check,witnessCode,selectorDecides]

theorem timesOfDecision {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (unique : ∀ n i j, h n i = true → h n j = true → i = j)
    (dec : Decides O (fun n => ∃ t, h n t = true)) :
    ∃ w : Times h, TotalIn O w.time := by
  obtain ⟨d,hd,hdiff⟩ := dec
  let p := fun n t => if d n = 1 then (bif h n t then 0 else 1) else if t = 0 then 0 else 1
  let b := fun dcode nt : Nat =>
    bif dcode == 1 then (bif h (Nat.unpair nt).1 (Nat.unpair nt).2 then 0 else 1)
    else (bif (Nat.unpair nt).2 == 0 then 0 else 1)
  have bPR : Primrec₂ b := by
    unfold Primrec₂ b
    apply Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 1))
    · exact Primrec.cond
        (hp.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
        (Primrec.const 0) (Primrec.const 1)
    · exact Primrec.cond (Primrec.beq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0)) (Primrec.const 0) (Primrec.const 1)
  have pComp : TotalIn O (fun k => p (Nat.unpair k).1 (Nat.unpair k).2) := by
    apply Nat.RecursiveIn.of_eq (binary bPR (comp hd (prim (Primrec.fst.comp Primrec.unpair))) (prim Primrec.id))
    intro k
    simp [p,b]
  have ex : ∀ n, ∃ t, p n t = 0 := by
    intro n
    by_cases h : d n = 1
    · obtain ⟨t,ht⟩ := (hdiff n).mp h
      exact ⟨t,by simp [p,h,ht]⟩
    · exact ⟨0,by simp [p,h]⟩
  obtain ⟨time,ec,zero,min⟩ := leastRelative pComp ex
  refine ⟨{time := time, found := ?_, absent := ?_},ec⟩
  · intro n t hit
    have hitd := (hdiff n).mpr ⟨t,hit⟩
    have z := zero n
    simp [p,hitd] at z
    exact unique n _ _ z hit
  · intro n nz
    by_cases h : d n = 1
    · have z := zero n
      simpa [p,h] using z
    · have z := min n 0 (by simp [p,h])
      omega

theorem selectorUpper {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (unique : ∀ n i j, h n i = true → h n j = true → i = j)
    (dec : Decides O (fun n => ∃ t, h n t = true)) :
    effectiveSelector O h := by
  obtain ⟨w,wc⟩ := timesOfDecision hp unique dec
  let render := fun r t : Nat =>
    let m := r / 2
    bif r % 2 == 0 then 3*m
    else bif h m t then 3*Nat.pair m t+2 else 3*m+1
  have renderPR : Primrec₂ render := by
    unfold Primrec₂ render
    let hdiv := Primrec.nat_div.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat)) (Primrec.const 2)
    let mul3 := Primrec.nat_mul.comp (Primrec.const 3) hdiv
    apply Primrec.cond
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0))
      mul3
    exact Primrec.cond (hp.comp hdiv Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec₂.natPair.comp hdiv Primrec.snd)) (Primrec.const 2))
      (Primrec.nat_add.comp mul3 (Primrec.const 1))
  refine ⟨ofTimes w,?_⟩
  apply Nat.RecursiveIn.of_eq
    (binary renderPR (prim Primrec.id)
      (comp wc (prim (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))))
  intro n
  change Part.some (render n (w.time (n/2))) =
    Part.some (inputCode ((ofTimes w).select n))
  congr 1
  change (bif n % 2 == 0 then 3*(n/2)
      else bif h (n/2) (w.time (n/2)) then 3*Nat.pair (n/2) (w.time (n/2))+2 else 3*(n/2)+1) =
    inputCode (if n = 2*(n/2) then .even (n/2)
      else if h (n/2) (w.time (n/2)) = true then .witness (n/2) (w.time (n/2)) else .ask (n/2))
  have parity : (n % 2 == 0) = true ↔ n = 2*(n/2) := by simp; omega
  by_cases e : n = 2*(n/2)
  · rw [ite_eq_left e,parity.mpr e]
    rfl
  · have ep : (n % 2 == 0) = false := by
      cases b : n % 2 == 0
      · rfl
      · exact False.elim (e (parity.mp b))
    rw [ite_eq_right e,ep]
    cases h (n/2) (w.time (n/2)) <;> rfl


/-- Proposition 5.4: the exact-selection degree is exactly that of C, even
though every finite rank is realized and a primitive recursive cofinal
subfamily is available. -/
theorem exactSelectionDegree {C : Nat → Prop} (re : REPred C) :
    ∃ h : Hit, Primrec₂ h ∧
      (∀ n, C n ↔ ∃ t, h n t = true) ∧
      (∀ r, ∃ q, Realizes h q r) ∧
      (∀ n, n ≤ 2*n ∧ Realizes h (.even n) (2*n)) ∧
      ∀ O : Oracle, effectiveSelector O h ↔ Decides O C := by
  obtain ⟨h,hp,iff,unique,_⟩ := enumerableFirstHit re
  refine ⟨h,hp,iff,allRanks h,cofinal h,?_⟩
  intro O
  constructor
  · intro sel
    obtain ⟨d,hd,correct⟩ := selectorLower sel
    exact ⟨d,hd,fun n => (correct n).trans (iff n).symm⟩
  · rintro ⟨d,hd,correct⟩
    exact selectorUpper hp unique ⟨d,hd,fun n => (correct n).trans (iff n)⟩

#print axioms exactSelectionDegree
end OrdinalProperties.RelativeSearch
