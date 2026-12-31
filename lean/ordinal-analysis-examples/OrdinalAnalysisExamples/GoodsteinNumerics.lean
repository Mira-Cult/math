import ArithmeticCodingMathlib.PrimrecBridge
import OrdinalAnalysisExamples.ComparisonDegree
import ArithmeticCoding.Numeric

/-! The bounded numerical simulator in Article 1 Proposition 7.5.
Base change computes the canonical positional digits and recursively
changes the exponents using a finite table of prior values.  This
module does not prove the Hardy asymptotic or omega-model comparisons. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open Aperture Bridge Code Aperture.ComputabilityBridge
open OrdinalProperties.RelativeSearch

theorem powPR : Primrec₂ (fun b e : Nat => b^e) := by
  apply (Primrec.nat_rec (Primrec.const (1:Nat))
    (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro b e
  induction e with
  | zero => rfl
  | succ e ih => simp [Nat.pow_succ,ih,Nat.mul_comm]

def hereditaryValue (bc : Nat × Nat) (h : List Nat) : Nat :=
  ((List.range h.length).map (fun e => (h.length / (bc.1^e) % bc.1) * bc.2^(h.getD e 0))).sum

theorem hereditaryValuePR : Primrec₂ hereditaryValue := by
  unfold Primrec₂ hereditaryValue
  let X := (Nat × Nat) × List Nat
  let g : X → Nat → Nat := fun x e => (x.2.length/(x.1.1^e)%x.1.1)*x.1.2^(x.2.getD e 0)
  have gp : Primrec₂ g := by
    unfold Primrec₂ g
    let b : Primrec (fun v : X × Nat => v.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let c : Primrec (fun v : X × Nat => v.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let h : Primrec (fun v : X × Nat => v.1.2) := Primrec.snd.comp Primrec.fst
    let e : Primrec (fun v : X × Nat => v.2) := Primrec.snd
    exact Primrec.nat_mul.comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.list_length.comp h) (powPR.comp b e)) b)
      (powPR.comp c ((Primrec.list_getD 0).comp h e))
  exact Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) gp)

def history (bc : Nat × Nat) : Nat → List Nat
  | 0 => []
  | n+1 => let h:=history bc n; h ++ [hereditaryValue bc h]

def baseChange (bc : Nat × Nat) (n : Nat) : Nat := hereditaryValue bc (history bc n)

theorem historyPR : Primrec₂ history := by
  apply (Primrec.nat_rec (Primrec.const ([] : List Nat))
    (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      (hereditaryValuePR.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq
  intro bc n
  induction n with
  | zero => rfl
  | succ n ih => simp [history,ih]

theorem baseChangePR : Primrec₂ baseChange :=
  hereditaryValuePR.comp Primrec.fst historyPR

theorem historyExact (bc : Nat × Nat) (n : Nat) :
    history bc n = (List.range n).map (baseChange bc) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history,List.range_succ,baseChange,ih]

theorem hereditaryRecurrence (bc : Nat × Nat) (n : Nat) :
    baseChange bc n = ((List.range n).map (fun e => (n/(bc.1^e) % bc.1) *
      bc.2^(((List.range n).map (baseChange bc)).getD e 0))).sum := by
  change hereditaryValue bc (history bc n) = _
  unfold hereditaryValue
  rw [historyExact]
  simp

theorem pureDigitRecurrence (bc : Nat × Nat) (n : Nat) :
    baseChange bc n = ((List.range n).map (fun e =>
      (n/(bc.1^e)%bc.1) * bc.2^(baseChange bc e))).sum := by
  rw [hereditaryRecurrence]
  congr 1
  apply List.map_congr_left
  intro e he
  have lt : e<n := List.mem_range.mp he
  simp [lt]

/-- No positional digit at an exponent outside the bounded table is
nonzero in a genuine Goodstein base (at least two). -/
theorem digitZeroAbove (b n e : Nat) (hb : 1<b) (he : n≤e) : n/b^e%b=0 := by
  have lt : e < b^e := Nat.lt_pow_self hb
  rw [Nat.div_eq_of_lt (he.trans_lt lt),Nat.zero_mod]

def tower (b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => b^(tower b n)

theorem towerPR : Primrec₂ tower := by
  apply (Primrec.nat_rec (Primrec.const (1:Nat)) (powPR.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro b n
  induction n with
  | zero => rfl
  | succ n ih => simp [tower,ih]

def initial (n : Nat) : Nat := tower (n+2) (n+1)

theorem initialPR : Primrec initial :=
  towerPR.comp (Primrec.succ.comp Primrec.succ) Primrec.succ

def move (n i v : Nat) : Nat := baseChange (n+2+i,(n+2+i)+1) v - 1

theorem movePR : Primrec (fun t : Nat × Nat × Nat => move t.1 t.2.1 t.2.2) := by
  let b : Primrec (fun t : Nat × Nat × Nat => t.1+2+t.2.1) := Primrec.nat_add.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  exact Primrec.pred.comp (baseChangePR.comp (b.pair (Primrec.succ.comp b)) (Primrec.snd.comp Primrec.snd))

def run (n : Nat) : Nat → Nat
  | 0 => initial n
  | i+1 => move n i (run n i)

theorem runPR : Primrec₂ run := by
  apply (Primrec.nat_rec initialPR movePR.to₂).of_eq
  intro n i
  induction i with
  | zero => rfl
  | succ i ih => simp [run,ih]

theorem moveZero (n i : Nat) : move n i 0=0 := rfl

def firstHit (n i : Nat) : Bool := (run n i==0) &&
  (i==0 || !(occurred (fun a j => run a j==0) n (i-1)))

theorem firstHitPR : Primrec₂ firstHit := by
  unfold Primrec₂ firstHit
  let z : Primrec₂ (fun a j => run a j==0) := Primrec.beq.comp runPR (Primrec.const 0)
  exact Primrec.and.comp z (Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0))
    (Primrec.not.comp ((occurredPrim z).comp Primrec.fst (Primrec.pred.comp Primrec.snd))))

theorem firstHitExact (n i : Nat) : firstHit n i=true ↔ run n i=0 ∧ ∀ j<i, run n j≠0 := by
  constructor
  · intro h
    simp only [firstHit,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
    refine ⟨h.1,?_⟩
    intro j lt hz
    rcases h.2 with e|e
    · omega
    · have found : occurred (fun a j => run a j==0) n (i-1) = true :=
        (occurred_iff n (i-1)).mpr ⟨j,by omega,by simp [hz]⟩
      simp [found] at e
  · rintro ⟨z,prior⟩
    simp only [firstHit,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true]
    refine ⟨z,?_⟩
    by_cases e : i=0
    · exact Or.inl e
    · right
      cases h : occurred (fun a j => run a j==0) n (i-1)
      · rfl
      · obtain ⟨j,jb,hj⟩ := (occurred_iff n (i-1)).mp h
        exact False.elim (prior j (by omega) (by simpa using hj))

theorem literalFirstHit : ∃ p : PR 2, ∀ n i, test p n i=1 ↔ run n i=0 ∧ ∀ j<i, run n j≠0 := by
  have q : Primrec₂ (fun n i => bif firstHit n i then 1 else 0) :=
    Primrec.cond firstHitPR (Primrec.const 1) (Primrec.const 0)
  obtain ⟨p,hp⟩ := literalPR₂ q
  exact ⟨p,fun n i => by rw [hp]; simpa using firstHitExact n i⟩

#print axioms digitZeroAbove
#print axioms pureDigitRecurrence
#print axioms hereditaryRecurrence
#print axioms runPR
#print axioms literalFirstHit
end OrdinalProperties.Goodstein
