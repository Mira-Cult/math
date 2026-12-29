import OperationalController.Physical.NormalizerPrice
import ResourceAccounting.Sponsor.Serial
/-! Actual normalizer execution steps and interaction debit. -/

/-!
**Search terms** · full ordinary transition | no bad roof hypothesis |
live receipt | both pending goals | zero payment | beta valley length |
deterministic guard | mounted material

Close the actual Front.next on *all* commands by the original selected
issuers. Turn both children of a conjunction into outstanding work.
The reserve left after paying an edit is literally the price of its
subterm(s), including the new ambient rows.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

abbrev Work (R : Root) (k : Nat) (C : Frame) := Cmd (Code R k) k C
abbrev Edit (R : Root) (k : Nat) (C : Frame) := Action (Code R k) k C

def publish (hk : 1 < k) : (u : Result R k C) → u.Proper → Edit R k C
  | .act a,_ => a
  | .pending p,_ => .go (.exec (p.mount.install (.ready (material hk p.leaf))) p.env)
  | .guard g m e,_ => .go ((guardBody hk g).resume m e)
  | .uncompiled ..,h => False.elim h

def step (hk : 1 < k) (x : Work R k C) : Edit R k C :=
  publish hk (next hk x) (nextTotal hk x)

def after (hk : 1 < k) : Edit R k C → Bill
  | .go x | .andT _ _ _ _ _ x | .fresh _ _ _ _ _ _ x
  | .betaT _ _ _ _ _ x | .betaF _ _ _ _ _ x | .notT _ _ _ x
  | .notF _ _ _ x | .allT _ _ _ _ _ _ x => price hk x
  | .andF _ _ _ _ _ x y => .both false (price hk x) (price hk y)
  | .done .. | .identity .. => .zero

/-- Charge the zig after stripping both maximal cast spines, before
the two directed paths to the meet have been computed. -/
def debt (x : Work R k C) : Nat :=
  match x with
  | .play (n:=n) p q _ => (signedView q).n + (n + (signedView p).n)
  | u => StockLazyUnifiedAdminDebt.command u

def owed : Edit R k C → Nat
  | .go x | .andT _ _ _ _ _ x | .fresh _ _ _ _ _ _ x
  | .betaT _ _ _ _ _ x | .betaF _ _ _ _ _ x | .notT _ _ _ x
  | .notF _ _ _ x | .allT _ _ _ _ _ _ x => debt x
  | .andF _ _ _ _ _ x y => debt x + debt y
  | .done .. | .identity .. => 0

def Pays (hk : 1 < k) (n : Nat) (b : Bill) (d : Nat) (a : Edit R k C) : Prop :=
  Serial n b (after hk a) ∧ (n = 0 → owed a < d)

theorem paid {hk : 1 < k} {n : Nat} {b : Bill} {d : Nat} {a : Edit R k C}
    (h : Serial (n+1) b (after hk a)) : Pays hk (n+1) b d a :=
  ⟨h,fun e => Nat.succ_ne_zero n e |>.elim⟩

theorem instruction_exact (hk : 1 < k) (i : Instr (Code R k) k F)
    (g : Env (Code R k) k C F) :
    (tender (instruction (StockSponsor.write hk) i)).fill (env hk g) =
      .cap (price hk (StockLazyUnifiedCommand.exec i g)) := by
  cases i <;> simp only [instruction,thin,cut,splitAt,offer,family,extend,aliasAt,haltAt,
    link,chargeLine,denyOut,affirmOut,selectBody,useLine,give,method,denyA,lineArg,tender,Plan.fill,Arg.fill,pending_fill,read_cell,pull_env,
    StockLazyUnifiedCommand.exec,price,env,cell,kont] <;> rfl

private def cost (hk : 1 < k) : Result R k C → Bill
  | .act a => after hk a
  | .pending p => price hk (.exec (p.mount.install (.ready (material hk p.leaf))) p.env)
  | .guard g m e => price hk ((guardBody hk g).resume m e)
  | .uncompiled .. => .zero

private theorem cost_publish (hk : 1 < k) (u : Result R k C) (h : u.Proper) :
    after hk (publish hk u h) = cost hk u := by
  cases u <;> first | rfl | contradiction

theorem enter_exact (hk : 1 < k) (c : Code R k F) (g : Env (Code R k) k C F) :
    price hk (.exec c g) = .cap (after hk (step hk (.exec c g))) := by
  rw [price,write,write_eq]
  unfold step
  rw [cost_publish,next]
  have comp := selectedCompiled hk c
  cases e : revealHead hk c
  case rule i => exact instruction_exact hk i g
  case ident l r =>
    change Bill.cap (.apply (get (env hk g) l.slot) (get (env hk g) r.slot)) = _
    rw [read_cell,read_cell]
    rfl
  case demand l m =>
    change _ = Bill.cap ((write hk (m.install (.ready (material hk l)))).fill (env hk g))
    rw [write,write_mount]
    rfl
  case guard q m =>
    change _ = Bill.cap ((write hk (m.install (.ready (guardBody hk q).body))).fill (env hk g))
    rw [write,write_mount]
    rfl
  case uncompiled => rw [e] at comp; exact False.elim comp

#print axioms instruction_exact
#print axioms enter_exact

end StockSponsor.Live


/-!
**Search terms** · full live principal cuts | all branch receipt |
neutral generic reopening | readback payment | explicit substitution
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

variable {a b : E} {r : Role} {n : Nat}

def rateP : PCore (Code R k) k C a → Nat
  | .family .. => 4
  | _ => 3

def rateN : NCore (Code R k) k C a → Nat
  | .split .. => 3
  | .takeLine .. => 1
  | _ => 2

def rateCut : PCore (Code R k) k C a → Nat
  | .family .. | .pair .. => 3
  | _ => 2

def rate : PHead (Code R k) k C a → NHead (Code R k) k C b → Nat
  | .core p,.core _ => rateCut p
  | .core p,.neutral _ => rateP p
  | .core _,.negOut _ => 2
  | .neutral _,.core q => rateN q
  | .neutral _,_ => 2
  | _,_ => 1

/-- Exactly the two exposed beta rules are quiet during play. -/
def count (i : Nat) : Edit R k C → Nat
  | .betaT .. | .betaF .. => 0
  | _ => i

def Charged (hk : 1 < k) (rate : Nat) (b : Bill) (d : Nat) (u : Edit R k C) : Prop :=
  Pays hk (count rate u) b d u

theorem upper (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b)
    (u : Edit R k C) : count (rate p q) u ≤ 4 := by
  have le : rate p q ≤ 4 := by
    cases p <;> cases q <;> simp only [rate] <;> try decide
    all_goals first | (unfold rateCut; split <;> decide) | (unfold rateP; split <;> decide) |
      (unfold rateN; split <;> decide)
  cases u <;> first | exact le | exact Nat.zero_le _

theorem emitP (hk : 1 < k) (p : PCore (Code R k) k C a) (h : Read C r (neg a)) :
    Charged hk (rateP p) (.apply (cell hk p.value) freeN) n
      (emitPosCore (sourceScopes R k) p h) := by
  cases p
  case pair =>
    simp only [Charged,count,emitPosCore,rateP]
    apply paid
    simp only [after,price,cell_lift]
    exact (serial_iff (n:=3)).mp rfl
  case family =>
    simp only [Charged,count,emitPosCore,rateP]
    apply paid
    simp only [after,price,env,env_lift]
    exact (serial_iff (n:=4)).mp rfl
  case deny =>
    simp only [Charged,count,emitPosCore,rateP]
    apply paid
    simp only [after,price,cell_lift]
    exact (serial_iff (n:=3)).mp rfl
  case line => exact paid ((serial_iff (n:=3)).mp rfl)

theorem emitN (hk : 1 < k) (h : Read C r (pos a)) (q : NCore (Code R k) k C a) :
    Charged hk (rateN q) (.apply freeP (cell hk q.value)) n (emitNegCore h q) := by
  cases q
  case split =>
    simp only [Charged,count,emitNegCore,rateN]
    apply paid
    simp only [after,price,env,env_lift]
    exact (serial_iff (n:=3)).mp rfl
  case request =>
    simp only [Charged,count,emitNegCore,rateN]
    apply paid
    simp only [after,price,cell_lift]
    exact (serial_iff (n:=2)).mp rfl
  case affirm =>
    simp only [Charged,count,emitNegCore,rateN]
    apply paid
    simp only [after,price,cell_lift]
    exact (serial_iff (n:=2)).mp rfl
  case takeLine => exact paid (.one rfl)
  case stop => exact paid ((serial_iff (n:=2)).mp rfl)

/-- No pivot search. The unmodified machine supplies both operands,
the actual caller continuation, and (in the family case) the witness. -/
theorem principal (hk : 1 < k) (p : PCore (Code R k) k C a) (q : NCore (Code R k) k C a) :
    Charged hk (rateCut p) (.apply (cell hk p.value) (cell hk q.value)) n
      (coreToCore (sourceScopes R k) p q) := by
  cases p <;> cases q
  case pair.split => exact paid ((serial_iff (n:=3)).mp rfl)
  case family.request => exact paid ((serial_iff (n:=3)).mp rfl)
  case deny.affirm => exact paid ((serial_iff (n:=2)).mp rfl)
  case line.takeLine => exact paid ((serial_iff (n:=2)).mp rfl)

#print axioms emitP
#print axioms emitN
#print axioms principal

end StockSponsor.Live


/-!
**Search terms** · debt for quiet beta exposures | two neutral endpoints |
valley path bound | arbitrary mounted principal cut | full signed view
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

variable {a b c : E} {r l : Role} {m n i : Nat}

theorem liftN (q : NHead (Code R k) k C b) (d : Row) :
    (signedView (q.value.lift d)).n = 0 := by
  cases q <;> try rfl
  case core u => cases u <;> rfl

theorem liftP (p : PHead (Code R k) k C a) (d : Row) :
    (signedView (p.value.lift d)).n = 0 := by
  cases p <;> try rfl
  case core u => cases u <;> rfl

theorem betaP (hk : 1 < k) (h : Read C r (pos a)) (e : rootBeta a = some c)
    (q : NHead (Code R k) k C b) (z : Zig rootBeta c b m) (lt : m < n) :
    Charged hk i (.apply freeP (cell hk q.value)) n (exposeBetaT h e q.value z) := by
  unfold exposeBetaT
  obtain ⟨s,body,t,h0,h1⟩ := StockReadyAll.betaHead e
  cases h0
  cases h1
  constructor
  · simp only [after,price,cell_lift]
    exact .nil _
  · intro _
    simp only [owed,debt,liftN,signedView,Nat.zero_add,Nat.add_zero]
    exact lt

theorem betaN (hk : 1 < k) (h : Read C r (neg b)) (e : rootBeta b = some c)
    (p : PHead (Code R k) k C a) (z : Zig rootBeta a c m) (lt : m < n) :
    Charged hk i (.apply (cell hk p.value) freeN) n (exposeBetaF h e p.value z) := by
  unfold exposeBetaF
  obtain ⟨s,body,t,h0,h1⟩ := StockReadyAll.betaHead e
  cases h0
  cases h1
  constructor
  · simp only [after,price,cell_lift]
    exact .nil _
  · intro _
    simp only [owed,debt,liftP,signedView,Nat.zero_add,Nat.add_zero]
    exact lt

theorem neutralBoth (hk : 1 < k) {j : Nat} (hp : Read C r (pos a)) (hn : Read C l (neg b))
    (p : Path rootBeta a c i) (q : Path rootBeta b c j) (le : i+j ≤ n) :
    Charged hk 2 (.apply freeP freeN) n (neutralPaths (Code:=Code R k) hp hn p q) := by
  cases p with
  | nil =>
    cases q with
    | nil => exact paid ((serial_iff (n:=2)).mp rfl)
    | cons e t =>
      exact betaN hk hn e (.neutral hp) (reverseZig (pathZig t)) (by omega)
  | cons e t =>
    exact betaP hk hp e (.neutral hn) (appendZig (pathZig t) (reverseZig (pathZig q))) (by omega)

theorem nearP (hk : 1 < k) (p : PCore (Code R k) k C a) (h : Read C r (neg b))
    (z : Zig rootBeta a b n) :
    Charged hk (rateP p) (.apply (cell hk p.value) freeN) n
      (coreToNeutral (sourceScopes R k) p h z) := by
  unfold coreToNeutral
  obtain ⟨⟨_,walk⟩,le⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil => exact emitP hk p h
  | cons e t => exact betaN hk h e (.core p) (reverseZig (pathZig t)) le

theorem nearN (hk : 1 < k) (h : Read C r (pos a)) (q : NCore (Code R k) k C b)
    (z : Zig rootBeta a b n) :
    Charged hk (rateN q) (.apply freeP (cell hk q.value)) n (neutralToCore h q z) := by
  unfold neutralToCore
  obtain ⟨⟨_,walk⟩,le⟩ := z.toRigid q.rigid
  cases walk with
  | nil => exact emitN hk h q
  | cons e t => exact betaP hk h e (.core q) (pathZig t) le

theorem play_heads (hk : 1 < k) (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b)
    (z : Zig rootBeta a b n) :
    Charged hk (rate p q) (.apply (cell hk p.value) (cell hk q.value)) n
      (heads (sourceScopes R k) p q z) := by
  cases p with
  | neutral hp =>
    cases q with
    | neutral hn => exact neutralBoth hk hp hn z.valley.left z.valley.right z.valley.budget
    | negOut => exact paid ((serial_iff (n:=2)).mp rfl)
    | core q => exact nearN hk hp q z
  | clos | posOut | specOut => exact paid (.one rfl)
  | core pc =>
    cases q with
    | neutral hn => exact nearP hk pc hn z
    | negOut => cases pc <;> exact paid ((serial_iff (n:=2)).mp rfl)
    | core nc =>
      unfold heads
      have same := rigidEq z pc.rigid nc.rigid
      cases same
      exact principal hk pc nc

theorem play_spends (hk : 1 < k) (p : Cell (Code R k) k C (pos a))
    (q : Cell (Code R k) k C (neg b)) (z : Zig rootBeta a b n) :
    Charged hk (rate (signedView p).head (signedView q).head)
      (price hk (.play p q z)) (debt (.play p q z)) (step hk (.play p q z)) := by
  simpa only [price,debt,positive_price,negative_price,step,next,publish,playStep] using
    play_heads hk (signedView p).head (signedView q).head
      (appendZig (appendZig (signedView p).path z) (reverseZig (signedView q).path))

#print axioms neutralBoth
#print axioms play_spends

end StockSponsor.Live
