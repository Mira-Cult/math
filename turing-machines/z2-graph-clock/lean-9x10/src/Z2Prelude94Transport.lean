import Z2Prelude94Chart
import Z2PackedFinal

namespace Z2Prelude94Transport
open TMLib.Sparse TMLib.Stream Z2Prelude94Chart

def phase (c : Config) : Bool := c.state==1 && c.tape c.head==27

def mapConfig (override : Bool) (c : Config) : Config :=
  {c with state := if override then 42 else c.state, tape := fun i => ink (c.tape i)}

def Probe (c : Config) : Prop := c.state=23 ∧ (c.tape c.head=1 ∨ c.tape c.head=2)

theorem oneStep (c : Config) (flag : Bool)
    (pay : Paid raw93 c) (safe : flag=true → Probe c) :
    Paid raw94 (mapConfig flag c) ∧
      step raw94 (mapConfig flag c)=
        (mapConfig (phase c) (step raw93 c).1,(step raw93 c).2) := by
  obtain ⟨live,someRow⟩ := pay
  cases aeq : raw93 c.state (c.tape c.head) with
  | none => simp [aeq] at someRow
  | some a =>
    have step0 := step_paid raw93 live aeq
    let q := c.state
    let r := c.tape c.head
    have exec {d : Arm} (arm : raw94 (mapConfig flag c).state ((mapConfig flag c).tape c.head)=some d) :
        Paid raw94 (mapConfig flag c) ∧ step raw94 (mapConfig flag c)=applyArm (mapConfig flag c) d := by
      exact ⟨⟨live,by change (raw94 (mapConfig flag c).state ((mapConfig flag c).tape c.head)).isSome=true; rw [arm]; rfl⟩,step_paid raw94 live arm⟩
    have tape (w : Nat) : (fun x => if x=c.head then ink w else ink (c.tape x)) =
        (fun x => ink (if x=c.head then w else c.tape x)) := by
      funext x
      by_cases eq : x=c.head <;> simp [eq]
    cases flag with
    | false =>
      have lookup := mappedArm aeq
      have on := exec lookup
      rw [step0,on.2]
      refine ⟨on.1,?_⟩
      by_cases branch : c.state=1 ∧ c.tape c.head=27
      · have aa : a=⟨6,.right,.work 23,none⟩ := by
          rw [branch.1,branch.2] at aeq
          have e : raw93 1 27=some ⟨6,.right,.work 23,none⟩ := by decide
          rw [e] at aeq
          exact (Option.some.inj aeq).symm
        rw [aa]
        simp [applyArm,mapConfig,expected,project,branch,phase,tape]
      · have ph : phase c=false := by
          apply Bool.eq_false_iff.mpr
          simpa [phase] using branch
        rw [ph]
        cases a with
        | mk w dir nx pre =>
          cases nx <;> simp [applyArm,mapConfig,expected,project,branch,tape]
    | true =>
      have pr := safe rfl
      have ph : phase c=false := by simp [phase,pr.1]
      have z := mappedProbe pr.2
      rw [←pr.1,aeq] at z
      have on := exec z
      rw [step0,on.2,ph]
      refine ⟨on.1,?_⟩
      have work : ∃ n,a.next=.work n := by
        obtain ⟨q,g⟩ := pr
        rw [q] at aeq
        rcases g with g|g
        · rw [g] at aeq
          have e : raw93 23 1=some ⟨7,.right,.work 37,none⟩ := by decide
          rw [e] at aeq
          exact ⟨37,by rw [←Option.some.inj aeq]⟩
        · rw [g] at aeq
          have e : raw93 23 2=some ⟨23,.right,.work 28,none⟩ := by decide
          rw [e] at aeq
          exact ⟨28,by rw [←Option.some.inj aeq]⟩
      obtain ⟨n,nx⟩ := work
      simp [project,applyArm,mapConfig,nx,tape]

def SafeEdge (c : Config) : Prop :=
  phase c=true → c.tape (c.head+1)=1 ∨ c.tape (c.head+1)=2

theorem nextProbe {c : Config} (pay : Paid raw93 c) (safe : SafeEdge c) (ph : phase c=true) :
    Probe (step raw93 c).1 := by
  have h : c.state=1 ∧ c.tape c.head=27 := by simpa [phase] using ph
  have row : raw93 1 27=some ⟨6,.right,.work 23,none⟩ := by decide
  rw [step_paid raw93 pay.1 (by rwa [h.1,h.2])]
  have nz : c.head+1≠c.head := by omega
  exact ⟨rfl,by simpa [applyArm,Direction.move,nz] using safe ph⟩

abbrev sys93 := system raw93 22
abbrev sys94 := system raw94 22

def entering : Nat → Bool
  | 0 => false
  | n+1 => phase (sys93.run n)

theorem allPhase (S : ∀ n, SafeEdge (sys93.run n)) (n : Nat) :
    entering n=true → Probe (sys93.run n) := by
  cases n with
  | zero => simp [entering]
  | succ n => exact nextProbe (Z2PackedFinal.recurrenceAndPaid.2 n) (S n)

theorem refinement (S : ∀ n, SafeEdge (sys93.run n)) (n : Nat) :
    sys94.run n=mapConfig (entering n) (sys93.run n) ∧
      sys94.emittedPrefix n=sys93.emittedPrefix n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have o := oneStep (sys93.run n) (entering n) (Z2PackedFinal.recurrenceAndPaid.2 n) (allPhase S n)
    constructor
    · rw [WordEventSystem.run_succ,ih.1]
      change (step raw94 (mapConfig (entering n) (sys93.run n))).1=_
      rw [o.2]
      rfl
    · rw [WordEventSystem.emittedPrefix_succ,WordEventSystem.emittedPrefix_succ,ih.1,ih.2]
      change sys93.emittedPrefix n ++ (step raw94 (mapConfig (entering n) (sys93.run n))).2 = _
      rw [o.2]
      rfl

theorem conditionalRecurrence (S : ∀ n, SafeEdge (sys93.run n)) :
    PRE0Recurs sys94 ∧ ∀ n, Paid raw94 (sys94.run n) := by
  constructor
  · intro k
    obtain ⟨pre,len,n,s,e⟩ := Z2PackedFinal.recurrenceAndPaid.1 k
    exact ⟨pre,len,n,s,(refinement S n).2.trans e⟩
  · intro n
    rw [(refinement S n).1]
    exact (oneStep (sys93.run n) (entering n) (Z2PackedFinal.recurrenceAndPaid.2 n) (allPhase S n)).1

end Z2Prelude94Transport
#print axioms Z2Prelude94Transport.conditionalRecurrence
#print axioms Z2Prelude94Transport.oneStep
