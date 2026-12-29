import SourceProofTransport.Sponsor.StockSponsorLaunch
import SourceProofTransport.Indexed.StockIndexedUnifiedDeterministicMacro

/-!
**Search terms** · price of a live command | closed substitution |
captured continuation | age-preserving lifts | reentry |
arithmetic hypothesis spine | activation reserve

The following map reads a machine state without taking a transition.
Every continuation is retained, including suspended arithmetic readers.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockArithmeticTerminal (bad badRoof badPositive badNegative)
open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

def pendingLines (g : Store) (q : V) : List (Role × Nat) → V
  | [] => q
  | (_,i)::xs => pass (get g i) (pendingLines g q xs)

theorem pending_append (g : Store) (q : V) (xs ys : List (Role × Nat)) :
    pendingLines g q (xs++ys) = pendingLines g (pendingLines g q ys) xs := by
  induction xs with
  | nil => rfl
  | cons head xs ih => rcases head with ⟨_,_⟩; exact congrArg (pass _) ih

theorem pending_fill (g : Store) (q : Arg) (xs : List (Role × Nat)) :
    (lineArgs xs q).fill g = pendingLines g (q.fill g) xs := by
  induction xs with
  | nil => rfl
  | cons head xs ih => rcases head with ⟨_,_⟩; exact congrArg (pass _) ih

mutual
def cell (hk : 1 < k) {m : Signed} (v : Cell (Code R k) k C m) : V :=
  match v with
  | .neutral _ => desk m
  | .clos c g => .fn (write hk c) (env hk g)
  | .pair u w => out (.pair (cell hk u) (cell hk w))
  | .split c g => .fn (.split (write hk c)) (env hk g)
  | .family _ _ c g => out (.fn (write hk c) (env hk g))
  | .deny q => out (cell hk q)
  | .affirm p => first (cell hk p)
  | .negOut p => .fn denyOut [cell hk p]
  | .posOut q => .fn affirmOut [cell hk q]
  | .specOut _ _ p => select (cell hk p)
  | .request _ _ q => .fn send [cell hk q]
  | .line _ => out .unit
  | .takeLine j => kont hk j
  | .stop => stop
  | .castP _ p | .castN _ p => cell hk p
termination_by structural v

def env {F : Frame} (hk : 1 < k) (g : Env (Code R k) k C F) : Store :=
  match g with
  | .nil => []
  | .cons u t => cell hk u :: env hk t
termination_by structural g

def kont (hk : 1 < k) {x y : E} (j : Kont (Code R k) k C x y) : V :=
  match j with
  | .use q => .fn useLine [cell hk q]
  | .refute _ => stop
  | .sym t | .succ t | .inj t | .transR _ t | .addR _ t | .mulR _ t => kont hk t
  | .transL d g t | .addL d g t | .mulL d g t =>
    pendingLines (env hk g) (kont hk t) d.hypotheses
termination_by structural j
end

def price (hk : 1 < k) : Cmd (Code R k) k C → Bill
  | .exec c g => (write hk c).fill (env hk g)
  | .play p q _ => .apply (cell hk p) (cell hk q)
  | .arith d g j => .apply (pendingLines (env hk g) (kont hk j) d.hypotheses) .unit
  | .retLine _ j => .apply (kont hk j) .unit

theorem read_cell {F : Frame} (hk : 1 < k) (g : Env (Code R k) k C F) {r : Role} {m : Signed}
    (h : Read F r m) : get (env hk g) h.slot = cell hk (g.read h) := by
  cases g with
  | nil => have bad := h.hit; simp at bad
  | @cons f row p t =>
    rcases h with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : row = ⟨r,m⟩ := Option.some.inj hit
      cases e
      rfl
    | succ i => exact read_cell hk t ⟨i,hit⟩
termination_by structural g

theorem pull_env (hk : 1 < k) (g : Env (Code R k) k C F) (f : ThinMap F D) :
    (routeIndices f).map (get (env hk g)) = env hk (g.pull f) := by
  induction f with
  | nil => rfl
  | cons p _ ih => simp only [routeIndices,List.map_cons,read_cell,ih,Env.pull,env]

private theorem congrArg₂ {A B L : Type} (f : A → B → L) {x y : A} {u v : B}
    (e : x = y) (d : u = v) : f x u = f y v := by rw [e,d]

mutual
theorem cell_lift (hk : 1 < k) {m : Signed} (v : Cell (Code R k) k C m) (b : Row) :
    cell hk (v.lift b) = cell hk v :=
  match v with
  | .neutral _ | .line _ | .stop => rfl
  | .clos c g => congrArg (V.fn (write hk c)) (env_lift hk g b)
  | .split c g => congrArg (V.fn (.split (write hk c))) (env_lift hk g b)
  | .family _ _ c g => congrArg (fun t => out (.fn (write hk c) t)) (env_lift hk g b)
  | .takeLine j => kont_lift hk j b
  | .pair u v => congrArg out (congrArg₂ V.pair (cell_lift hk u b) (cell_lift hk v b))
  | .deny p => congrArg out (cell_lift hk p b)
  | .affirm p => congrArg first (cell_lift hk p b)
  | .negOut p => congrArg (fun x => V.fn denyOut [x]) (cell_lift hk p b)
  | .posOut p => congrArg (fun x => V.fn affirmOut [x]) (cell_lift hk p b)
  | .specOut _ _ p => congrArg select (cell_lift hk p b)
  | .request _ _ p => congrArg (fun x => V.fn send [x]) (cell_lift hk p b)
  | .castP _ p | .castN _ p => cell_lift hk p b
termination_by structural v

theorem env_lift {F : Frame} (hk : 1 < k) (g : Env (Code R k) k C F) (b : Row) :
    env hk (g.lift b) = env hk g :=
  match g with
  | .nil => rfl
  | .cons p t => congrArg₂ List.cons (cell_lift hk p b) (env_lift hk t b)
termination_by structural g

theorem kont_lift (hk : 1 < k) {x y : E} (j : Kont (Code R k) k C x y) (b : Row) :
    kont hk (j.lift b) = kont hk j :=
  match j with
  | .use q => congrArg (fun x => V.fn useLine [x]) (cell_lift hk q b)
  | .refute _ => rfl
  | .sym t | .succ t | .inj t | .transR _ t | .addR _ t | .mulR _ t => kont_lift hk t b
  | .transL d g t | .addL d g t | .mulL d g t =>
    congrArg₂ (fun x y => pendingLines x y d.hypotheses) (env_lift hk g b) (kont_lift hk t b)
termination_by structural j
end

theorem seed_env (hk : 1 < k) (F : Frame) :
    env hk (Env.seed (Code:=Code R k) F) = seats F := by
  induction F with
  | nil => rfl
  | cons row F ih =>
    rw [Env.seed,env,env_lift,ih]
    rfl

theorem seed_price (hk : 1 < k) (u : Handle R k F) : price hk (seed u) = launch hk u := by
  rw [seed,price,seed_env]
  rfl

theorem view_price (hk : 1 < k) {m : Signed} (p : Cell (Code R k) k C m) :
    (match m,signedView p with
      | .pos _, d => cell hk d.head.value
      | .neg _, d => cell hk d.head.value) = cell hk p := by
  cases p
  case neutral => cases m <;> rfl
  case castP z p => exact view_price hk p
  case castN z p => exact view_price hk p
  all_goals rfl
termination_by structural p

theorem positive_price (hk : 1 < k) {a : E} (p : Cell (Code R k) k C (pos a)) :
    cell hk (signedView p).head.value = cell hk p := view_price hk p

theorem negative_price (hk : 1 < k) {a : E} (q : Cell (Code R k) k C (neg a)) :
    cell hk (signedView q).head.value = cell hk q := view_price hk q

#print axioms seed_price
#print axioms cell_lift
#print axioms view_price

end StockSponsor
