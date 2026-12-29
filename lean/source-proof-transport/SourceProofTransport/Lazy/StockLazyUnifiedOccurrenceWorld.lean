import SourceProofTransport.Lazy.StockLazyUnifiedCrossLogicalFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open ScopedSem (Objects Stack eval visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

def Realized (hk : 1 < k) (X : CoreTests R k) {C : Frame} {m : Signed}
    (v : CCell R k C m) : Prop :=
  match m,v with
  | .pos _, p => CrossPos (hk:=hk) X p
  | .neg _, q => CrossNeg (hk:=hk) X q

theorem realized_future {C D : Frame} {m : Signed} {p : CCell R k C m} {X : CoreTests R k}
    (w : Future C D) (h : Realized hk X p) : Realized hk X (w.cell p) := by
  cases m with
  | pos a => exact crossPos_future h w
  | neg a => exact crossNeg_future h w

/-- An occurrence carries a read-only logical candidate. The exact
indexed value is a parameter, not assigned by a formula/name lookup.
No field here is a spendable activation ticket. -/
structure Occurrence {C : Frame} {m : Signed} (v : CCell R k C m) (hk : 1 < k) where
  candidate : CoreTests R k
  realizes : Realized hk candidate v

def Occurrence.future {C D : Frame} {m : Signed} {p : CCell R k C m}
    (o : Occurrence p hk) (w : Future C D) : Occurrence (w.cell p) hk :=
  ⟨o.candidate,realized_future w o.realizes⟩

inductive OccurrenceEnv (hk : 1 < k) :
    {C F : Frame} → Env (Code R k) k C F → Type where
  | nil {C : Frame} : OccurrenceEnv hk (.nil : Env (Code R k) k C [])
  | cons {C F : Frame} {r : Row} {p : CCell R k C r.sign} {g : Env (Code R k) k C F} :
      Occurrence p hk → OccurrenceEnv hk g → OccurrenceEnv hk (.cons (r:=r) p g)

def OccurrenceEnv.read {C F : Frame} {r : Role} {m : Signed}
    {g : Env (Code R k) k C F} (world : OccurrenceEnv hk g) (read : Read F r m) :
    Occurrence (g.read read) hk := by
  cases world with
  | nil => have eq := read.hit; simp at eq
  | @cons F row p g h tail =>
    rcases read with ⟨n,hit⟩
    cases n with
    | zero =>
      have exact : row = ⟨r,m⟩ := Option.some.inj hit
      cases exact
      exact h
    | succ i => exact tail.read ⟨i,hit⟩
termination_by structural world

def OccurrenceEnv.pull {C F D : Frame} {g : Env (Code R k) k C F}
    (world : OccurrenceEnv hk g) (map : ThinMap F D) : OccurrenceEnv hk (g.pull map) :=
  match map with
  | .nil => .nil
  | .cons h t => .cons (world.read h) (world.pull t)

def OccurrenceEnv.lift {C F : Frame} {g : Env (Code R k) k C F}
    (world : OccurrenceEnv hk g) (row : Row) : OccurrenceEnv hk (g.lift row) :=
  match world with
  | .nil => .nil
  | .cons o tail => .cons (o.future (.snoc (.id _) row)) (tail.lift row)

def OccurrenceEnv.future {C D F : Frame} {g : Env (Code R k) k C F}
    (world : OccurrenceEnv hk g) (w : Future C D) : OccurrenceEnv hk (w.env g) :=
  match w with
  | .id _ => world
  | .snoc u row => (world.future u).lift row

/-- Two physical aliases of the same selected lexical slot retain the
same candidate; this proposition carries no right to activate either. -/
theorem pull_alias {C F : Frame} {r : Role} {m : Signed}
    {g : Env (Code R k) k C F} (world : OccurrenceEnv hk g) (q : Read F r m) :
    let w := world.pull (.cons q (.cons q .nil))
    (w.read ⟨0,rfl⟩).candidate = (w.read ⟨1,rfl⟩).candidate := rfl

def Occurrence.castP {a b : E} {n : Nat} {C : Frame}
    {p : CCell R k C (pos a)} (o : Occurrence p hk) (z : Zig rootBeta a b n) :
    Occurrence (.castP z p) hk :=
  ⟨o.candidate,crossPos_cast z o.realizes⟩

def Occurrence.castN {a b : E} {n : Nat} {C : Frame}
    {q : CCell R k C (neg a)} (o : Occurrence q hk) (z : Zig rootBeta a b n) :
    Occurrence (.castN z q) hk :=
  ⟨o.candidate,crossNeg_cast z o.realizes⟩

def Occurrence.receive {a b : E} {n : Nat} {C : Frame}
    {q : CCell R k C (neg b)} (o : Occurrence q hk) (z : Zig rootBeta a b n) :
    Occurrence (receivedNeg q z) hk :=
  ⟨o.candidate,crossNeg_receive _ z o.realizes⟩

/-- A newly created generated quantified root with its actual exact
captured environment and structural source child IH. -/
def Occurrence.family {s old : Nat} {C F : Frame} {a : E} {r : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (ih : NamedBodyIH (hk:=hk) ρ σ hf ha P g) :
    Occurrence (.family hf ha P g) hk :=
  ⟨selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts),
    selected_original_family ρ σ sorts body hf ha P g ih⟩

/-- No search through equal-print cells: the candidate selected here
is the one attached to Read F role (pos All) in the same actual g. -/
def Occurrence.spec {s : Nat} {C : Frame} {a t : E}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    {p : CCell R k C (pos (E.all s a))} (held : Occurrence p hk)
    (ownership : held.candidate =
      selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts)) :
    Occurrence (.specOut t ht p) hk where
  candidate := (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 a)).2
  realizes := selected_projected_spec ρ σ sorts body ht exactView p (ownership ▸ held.realizes)

theorem world_allT {s : Nat} {a t : E}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (body : OK k [s] a .fm)
    (ht : t.kind k [] = some (.obj s)) (exactView : paint (visible ρ) t = t)
    {C F : Frame} {r z : Role} (code : Code R k F) (read : Read F r (pos (E.all s a)))
    (P : Code R k (⟨z,pos (E.plug t 0 a)⟩::F)) (g : Env (Code R k) k C F)
    (world : OccurrenceEnv hk g)
    (actual : revealHead hk code = .rule (.allT s a t z read ht P))
    (owner : (world.read read).candidate =
      selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts))
    (child : OccurrenceEnv hk (.cons (r:=⟨z,pos (E.plug t 0 a)⟩) (.specOut t ht (g.read read)) g) →
      accessible hk (.exec P (.cons (.specOut t ht (g.read read)) g))) :
    accessible hk (.exec code g) := by
  apply accessible_go hk (y:=.exec P (.cons (.specOut t ht (g.read read)) g))
  · rw [next,actual]; rfl
  · exact child (.cons (.spec ρ σ sorts body ht exactView (world.read read) owner) world)

#print axioms OccurrenceEnv.read
#print axioms OccurrenceEnv.future
#print axioms pull_alias
#print axioms world_allT
end StockLazyUnifiedFront.ScopeCredit

