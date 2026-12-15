import Z2Reply97Certified

namespace Z2WarmOverlay96
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Local

/-- Exact ordered raw wire. SHA-256 c478f2041125bfb9bd61d1d6c101e233f35b0495053018756f2aaabb27617ba3. -/
def rows96 : List Entry := [
  ⟨0,0,⟨3,.right,.work 37,none⟩⟩,
  ⟨0,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨0,2,⟨2,.right,.work 0,none⟩⟩,
  ⟨0,3,⟨3,.right,.work 0,none⟩⟩,
  ⟨0,5,⟨5,.right,.work 15,none⟩⟩,
  ⟨0,7,⟨6,.right,.work 39,none⟩⟩,
  ⟨1,0,⟨6,.right,.work 15,none⟩⟩,
  ⟨1,1,⟨1,.left,.work 1,none⟩⟩,
  ⟨1,2,⟨2,.left,.work 1,none⟩⟩,
  ⟨1,3,⟨3,.left,.work 1,none⟩⟩,
  ⟨1,5,⟨5,.left,.work 1,none⟩⟩,
  ⟨1,6,⟨7,.right,.work 0,none⟩⟩,
  ⟨1,7,⟨6,.right,.work 42,none⟩⟩,
  ⟨1,14,⟨14,.left,.work 1,none⟩⟩,
  ⟨1,17,⟨1,.right,.work 28,none⟩⟩,
  ⟨1,23,⟨2,.right,.work 23,none⟩⟩,
  ⟨1,31,⟨31,.left,.work 1,none⟩⟩,
  ⟨2,2,⟨0,.left,.work 2,none⟩⟩,
  ⟨2,3,⟨0,.left,.work 12,none⟩⟩,
  ⟨2,6,⟨0,.left,.work 2,none⟩⟩,
  ⟨3,1,⟨1,.left,.work 3,none⟩⟩,
  ⟨3,2,⟨2,.left,.work 3,none⟩⟩,
  ⟨3,3,⟨3,.left,.work 3,none⟩⟩,
  ⟨3,5,⟨5,.left,.work 3,none⟩⟩,
  ⟨3,6,⟨1,.right,.work 0,none⟩⟩,
  ⟨3,7,⟨7,.right,.work 8,none⟩⟩,
  ⟨3,14,⟨14,.left,.work 3,none⟩⟩,
  ⟨3,23,⟨3,.right,.work 23,none⟩⟩,
  ⟨3,31,⟨31,.right,.work 8,none⟩⟩,
  ⟨6,1,⟨5,.left,.work 1,none⟩⟩,
  ⟨6,3,⟨17,.left,.work 3,none⟩⟩,
  ⟨6,5,⟨2,.left,.work 6,none⟩⟩,
  ⟨8,1,⟨1,.right,.work 0,none⟩⟩,
  ⟨8,2,⟨2,.right,.work 8,none⟩⟩,
  ⟨8,3,⟨31,.right,.work 0,none⟩⟩,
  ⟨12,2,⟨2,.left,.work 12,none⟩⟩,
  ⟨12,3,⟨3,.left,.work 12,none⟩⟩,
  ⟨12,6,⟨7,.left,.work 25,none⟩⟩,
  ⟨15,0,⟨31,.left,.work 1,none⟩⟩,
  ⟨15,1,⟨7,.right,.work 0,none⟩⟩,
  ⟨15,2,⟨5,.left,.work 3,none⟩⟩,
  ⟨15,3,⟨3,.right,.work 15,none⟩⟩,
  ⟨15,5,⟨5,.right,.work 15,none⟩⟩,
  ⟨15,17,⟨3,.left,.work 6,none⟩⟩,
  ⟨15,31,⟨0,.left,.work 6,none⟩⟩,
  ⟨19,0,⟨0,.left,.work 2,none⟩⟩,
  ⟨19,1,⟨6,.right,.work 19,none⟩⟩,
  ⟨19,2,⟨2,.right,.work 19,none⟩⟩,
  ⟨19,3,⟨3,.right,.work 19,none⟩⟩,
  ⟨22,0,⟨1,.right,.work 28,none⟩⟩,
  ⟨22,1,⟨1,.right,.work 22,none⟩⟩,
  ⟨22,2,⟨2,.right,.work 22,none⟩⟩,
  ⟨22,3,⟨3,.right,.work 22,none⟩⟩,
  ⟨23,1,⟨7,.right,.work 37,none⟩⟩,
  ⟨23,2,⟨23,.right,.work 28,none⟩⟩,
  ⟨23,3,⟨23,.right,.work 25,none⟩⟩,
  ⟨23,5,⟨6,.right,.work 19,none⟩⟩,
  ⟨23,14,⟨23,.right,.work 27,none⟩⟩,
  ⟨23,31,⟨3,.right,.work 23,none⟩⟩,
  ⟨25,0,⟨3,.left,.work 3,none⟩⟩,
  ⟨25,1,⟨1,.right,.work 25,none⟩⟩,
  ⟨25,2,⟨2,.right,.work 25,none⟩⟩,
  ⟨25,3,⟨3,.right,.work 25,none⟩⟩,
  ⟨25,5,⟨5,.right,.work 25,none⟩⟩,
  ⟨25,6,⟨6,.right,.work 0,some 0⟩⟩,
  ⟨25,7,⟨6,.right,.work 15,none⟩⟩,
  ⟨25,14,⟨14,.right,.work 25,none⟩⟩,
  ⟨27,0,⟨2,.right,.work 28,none⟩⟩,
  ⟨27,1,⟨17,.right,.work 27,none⟩⟩,
  ⟨27,2,⟨2,.right,.work 27,none⟩⟩,
  ⟨27,3,⟨3,.right,.work 27,none⟩⟩,
  ⟨27,5,⟨5,.right,.work 27,none⟩⟩,
  ⟨27,14,⟨14,.right,.work 27,none⟩⟩,
  ⟨28,0,⟨2,.left,.work 1,none⟩⟩,
  ⟨28,1,⟨1,.right,.work 28,none⟩⟩,
  ⟨28,2,⟨2,.right,.work 28,none⟩⟩,
  ⟨28,3,⟨3,.right,.work 28,none⟩⟩,
  ⟨28,5,⟨5,.right,.work 28,none⟩⟩,
  ⟨28,14,⟨14,.right,.work 28,none⟩⟩,
  ⟨28,31,⟨31,.right,.work 28,none⟩⟩,
  ⟨37,0,⟨5,.right,.work 28,none⟩⟩,
  ⟨37,2,⟨3,.right,.work 40,none⟩⟩,
  ⟨37,3,⟨3,.right,.work 39,none⟩⟩,
  ⟨39,0,⟨3,.left,.work 1,none⟩⟩,
  ⟨39,1,⟨1,.right,.work 37,none⟩⟩,
  ⟨39,2,⟨2,.right,.work 39,none⟩⟩,
  ⟨39,3,⟨3,.right,.work 39,none⟩⟩,
  ⟨39,5,⟨5,.right,.work 22,none⟩⟩,
  ⟨39,14,⟨2,.right,.work 40,none⟩⟩,
  ⟨40,1,⟨1,.right,.work 37,none⟩⟩,
  ⟨40,2,⟨14,.right,.work 39,none⟩⟩,
  ⟨40,3,⟨3,.right,.work 40,none⟩⟩,
  ⟨40,5,⟨5,.right,.work 22,none⟩⟩,
  ⟨42,1,⟨7,.right,.work 37,none⟩⟩,
  ⟨42,2,⟨23,.right,.work 28,none⟩⟩,
  ⟨42,3,⟨2,.right,.work 23,none⟩⟩
]
def raw96 : Table := ofEntries rows96
abbrev observation96 := system raw96 22

private def stripped (e : Entry) : Bool :=
  !(e.state == 6 && e.read == 2) && !(e.state == 40 && e.read == 0)

private def retarget (e : Entry) : Entry :=
  if e.state=0 ∧ e.read=7 then {e with arm := {e.arm with next := .work 39}} else e

def overlayRows : List Entry :=
  let r := (rows97.filter stripped).map retarget
  (r.takeWhile (fun e=>e.state<39)) ++ [⟨39,0,⟨3,.left,.work 1,none⟩⟩] ++
    (r.dropWhile (fun e=>e.state<39))

set_option maxRecDepth 10000 in
theorem exactEdit : rows96=overlayRows := by decide

theorem score : UniqueKeys rows96 ∧ rows96.length=96 ∧
    (rows96.flatMap (fun e=>[e.read,e.arm.write])).eraseDups.length=11 ∧
    (rows96.map Entry.state).eraseDups.length=18 := by unfold UniqueKeys; decide

theorem soleMark : rows96.filter (fun e=>e.arm.pre.isSome) =
    [⟨25,6,⟨6,.right,.work 0,some 0⟩⟩] := by decide

def warmMask (m : ReplyMode) (c : Config) : Config :=
  match m with
  | .ordinary | .rReturn => c
  | .warmFirst | .warmTail => {c with state := 39}

def control96 (m : ReplyMode) (q : Nat) : Nat :=
  match m with
  | .ordinary => q
  | .rReturn => 3
  | .warmFirst | .warmTail => 39

def image96 (m : ReplyMode) (c : Config) : Config :=
  {c with state := control96 m c.state, tape := project c.tape}

theorem imageIsMask (m : ReplyMode) (c : Config) :
    image96 m c=warmMask m (ConfigImage m c) := by cases m <;> rfl

def arm96 (m : ReplyMode) (a : Arm) : Arm :=
  {a with write := ink a.write, next :=
    match a.next with | .work q => .work (control96 m q) | .halt => .halt }

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem checkRows (m : ReplyMode) :
    ∀ e∈rows94, m.owns e.state e.read=true →
      raw96 (control96 m e.state) (ink e.read) =
        some (arm96 (m.advance e.state e.read) e.arm) := by cases m <;> decide

theorem rowTransport96 {m : ReplyMode} {q a : Nat} {old : Arm}
    (owned : m.owns q a=true) (edge : raw94 q a=some old) :
    raw96 (control96 m q) (ink a)=some (arm96 (m.advance q a) old) := by
  change ((rows94.find? fun e : Entry => e.state == q && e.read == a).map Entry.arm)=some old at edge
  cases eq : List.find? (fun e : Entry => e.state == q && e.read == a) rows94 with
  | none => simp [eq] at edge
  | some r =>
    have mem := List.mem_of_find?_eq_some eq
    have key : r.state=q ∧ r.read=a := by simpa using List.find?_some eq
    simp [eq] at edge
    have z := checkRows m r mem (by simpa [key.1,key.2] using owned)
    simpa [key.1,key.2,edge] using z

private def workBit (a : Arm) : Bool :=
  match a.next with | .work _ => true | .halt => false

private theorem checkWorking : ∀ e∈rows94, workBit e.arm=true := by decide

private theorem oldWorking {q a : Nat} {old : Arm} (edge : raw94 q a=some old) :
    workBit old=true := by
  change ((rows94.find? fun e : Entry => e.state == q && e.read == a).map Entry.arm)=some old at edge
  cases eq : List.find? (fun e : Entry => e.state == q && e.read == a) rows94 with
  | none => simp [eq] at edge
  | some e =>
    simp [eq] at edge
    rw [←edge]
    exact checkWorking _ (List.mem_of_find?_eq_some eq)

theorem tickTransport96 (m : ReplyMode) (c : Config) (old : Arm)
    (lc : c.status=.running)
    (own : m.owns c.state (c.tape c.head)=true)
    (row : raw94 c.state (c.tape c.head)=some old) :
    let m' := m.advance c.state (c.tape c.head)
    step raw96 (image96 m c) =
      (image96 m' (step raw94 c).1, (step raw94 c).2) := by
  have a := rowTransport96 own row
  have c96 : (image96 m c).status=.running := lc
  have work := oldWorking row
  rw [step_paid raw94 lc row, step_paid raw96 c96 a]
  cases c with
  | mk qi h t st =>
    cases old with
    | mk wr dir dest pre =>
      cases dest with
      | halt => simp [workBit] at work
      | work q =>
        simp [applyArm,image96,arm96,project]
        funext x
        by_cases hx : x=h <;> simp [project,hx]

theorem warmAppendTicks (t : Int → Nat) (r : Nat)
    (loan : t 0=7) (lead : t 1=2)
    (rods : ∀ x, 2≤x → x<(r:Int)+2 → t x=3)
    (virgin : t ((r:Int)+2)=0) :
    TickLeg raw97 raw96 (C 0 0 t) (C 0 0 t) (r+3)
      (C 1 ((r:Int)+1) (patch (patch t 0 6) ((r:Int)+2) 3))
      (C 1 ((r:Int)+1) (patch (patch t 0 6) ((r:Int)+2) 3)) := by
  have a := warmAppendLeg raw97 6 40 t r loan lead rods virgin
    (by decide) (by decide) (by decide) (by decide)
  have b := warmAppendLeg raw96 39 39 t r loan lead rods virgin
    (by decide) (by decide) (by decide) (by decide)
  exact silentTickLeg a b

private theorem from94 (n : Nat) :
    observation96.run n=image96 (phaseOn94 n) (observation94.run n) ∧
    observation96.emittedPrefix n=observation94.emittedPrefix n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p := Z2Reply97Final.sourcePaid n
    let c := observation94.run n
    cases e : raw94 c.state (c.tape c.head) with
    | none =>
      have ex := p.2
      change (raw94 c.state (c.tape c.head)).isSome=true at ex
      simp [e] at ex
    | some a =>
      have z := tickTransport96 (phaseOn94 n) c a p.1 (Z2Reply97Final.ownedOnBlank n) e
      have r := congrArg Prod.fst z
      have w := congrArg Prod.snd z
      refine ⟨?_,?_⟩
      · rw [observation96.run_succ,ih.1]
        exact r
      · rw [observation96.emittedPrefix_succ,observation94.emittedPrefix_succ,ih.2,ih.1]
        change observation94.emittedPrefix n ++ (step raw96 (image96 (phaseOn94 n) c)).2 =
          observation94.emittedPrefix n ++ (step raw94 c).2
        rw [w]

theorem exactConfiguration (n : Nat) :
    observation96.run n=warmMask (phaseOn94 n) (observation97.run n) := by
  rw [Z2Reply97Certified.exactConfiguration n,←imageIsMask]
  exact (from94 n).1

theorem sameHeadTape (n : Nat) :
    (observation96.run n).head=(observation97.run n).head ∧
    (observation96.run n).tape=(observation97.run n).tape := by
  rw [exactConfiguration n]
  cases (phaseOn94 n) <;> exact ⟨rfl,rfl⟩

theorem exactOutsideWarm (n : Nat)
    (phase : phaseOn94 n=.ordinary ∨ phaseOn94 n=.rReturn) :
    observation96.run n=observation97.run n := by
  rw [exactConfiguration n]
  rcases phase with p|p <;> rw [p] <;> rfl

theorem exactPrefix97 (n : Nat) :
    observation96.emittedPrefix n=observation97.emittedPrefix n :=
  (from94 n).2.trans (Z2Reply97Final.exactPrefix n).symm

theorem exactPrefix93 (n : Nat) :
    observation96.emittedPrefix n=Z2Prelude94Transport.sys93.emittedPrefix n :=
  (exactPrefix97 n).trans (Z2Reply97Certified.exactPrefix93 n)

theorem allPaid (n : Nat) : Paid raw96 (observation96.run n) := by
  rw [(from94 n).1]
  have p := Z2Reply97Final.sourcePaid n
  let c := observation94.run n
  refine ⟨p.1,?_⟩
  cases e : raw94 c.state (c.tape c.head) with
  | none =>
    have ex := p.2
    change (raw94 c.state (c.tape c.head)).isSome=true at ex
    simp [e] at ex
  | some a =>
    have z := rowTransport96 (Z2Reply97Final.ownedOnBlank n) e
    change (raw96 (control96 (phaseOn94 n) c.state) (ink (c.tape c.head))).isSome=true
    rw [z]
    rfl

theorem recurrenceAndPaid :
    PRE0Recurs observation96 ∧ ∀ n, Paid raw96 (observation96.run n) := by
  refine ⟨?_,allPaid⟩
  have old := Z2Reply97Certified.recurrenceAndPaid.1
  intro k
  obtain ⟨pre,h,t,tail,w⟩ := old k
  exact ⟨pre,h,t,tail,(exactPrefix97 t).trans w⟩

end Z2WarmOverlay96
#print axioms Z2WarmOverlay96.exactEdit
#print axioms Z2WarmOverlay96.warmAppendTicks
#print axioms Z2WarmOverlay96.exactConfiguration
#print axioms Z2WarmOverlay96.exactPrefix97
#print axioms Z2WarmOverlay96.exactPrefix93
#print axioms Z2WarmOverlay96.recurrenceAndPaid
#print axioms Z2WarmOverlay96.sameHeadTape
#print axioms Z2WarmOverlay96.exactOutsideWarm
