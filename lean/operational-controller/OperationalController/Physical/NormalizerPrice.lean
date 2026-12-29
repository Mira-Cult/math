import OperationalController.Physical.NormalizerPorts
import SourceProofTransport.Indexed.StockIndexedUnifiedDeterministicMacro
/-! Historical exact normalizer launch, pricing and metered code. -/

/-!
**Search terms** · one syntax two consumers | reprice a static plan |
prepaid ordinary cut elimination | no witness lookup |
structural translation of the issued Bill

Read exactly the templates of StockSponsorWriter. In particular a
later paint, transport or specialization can change neither the
old open Plan nor its translation. The original Grant is sufficient
formation data for *both* budgets.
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

open StockLazyUnifiedFront.ScopeCredit
open ScopedSem (Algebra Objects Stack eval visible padding selectedD)
open RichGentzen.Internal (Typed opened room)

def lineArg : Arg → Arg
  | .two _ h k => .two nextLine h (lineArg k)
  | .one .stop x => .one .stop x
  | .one _ x => .one endLine x
  | x => x

def method : Plan → Arg → Arg
  | .use (.slot _) (.one _ (.one _ _)),x => denyA x
  | .use (.slot _) (.one _ (.slot _)),x => .one useRequest x
  | _,x => .one useDeny x

/-- The open external representation stays a Plan. Its methods are
finite closures over explicit locations. No grant, proof, or object
denotation is needed to perform this translation. -/
def tender : Plan → Plan
  | .stop => .stop
  | .reserve p => .reserve (tender p)
  | .both o p q => .both o (tender p) (tender q)
  | .route is p => .route is (tender p)
  | .split p => .split (tender p)
  | .push (.fn l) r => .push (.fn (tender l)) (tender r)
  | .push (.one m x) q => .push (method m x) (tender q)
  | .push x q => .push x (tender q)
  | .use xs .unit => .use (lineArg xs) .unit
  | .use (.slot i) (.fn (.split p)) => .use (.slot i) (splitA (.fn (.split (tender p))))
  | .use (.one _ (.pair (.fn p) (.fn q))) (.slot i) =>
    .use (pairA (.fn (tender p)) (.fn (tender q))) (.slot i)
  | .use (.one _ (.fn p)) (.slot i) => .use (familyA (.fn (tender p))) (.slot i)
  | .use (.slot i) (.one _ _) => .use (.slot i) endA
  | .use x y => .use x y
termination_by structural p => p

def write (hk : 1 < k) (c : Code R k F) := tender (StockSponsor.write hk c)
def launch (hk : 1 < k) (h : Handle R k F) := (write hk (.authored h)).fill (seats F)

theorem lineSafe {ρ : Scope} {g : Store} (w : Fits k ρ F g) (xs : List (Role × Nat))
    (lines : Lines F xs) (q : Arg) (hq : Funded (.apply ((lineArg q).fill g) .unit)) :
    Funded (.apply ((lineArg (lineArgs xs q)).fill g) .unit) := by
  induction xs with
  | nil => exact hq
  | cons head xs ih =>
    rcases head with ⟨r,i⟩
    obtain ⟨a,b,hit⟩ := lines r i List.mem_cons_self
    have p : Pos ground (get g i) := w.read (r:=r) (m:=pos (.eq a b)) ⟨i,hit⟩
    exact Funded.fn (p _ (resumeN (ih (fun _ _ mem => lines _ _ (List.mem_cons_of_mem _ mem)))))

/-- Soundness by induction on the finite formation tree, including both
premises of every split reserve and every use of a lexical assumption. -/
theorem safe {p : Plan} (u : Grant k F p) : Safe k F (tender p) := by
  induction u <;> intro f ρ sorts g w
  case zero => exact .zero
  case cap ih => exact .cap (ih f ρ sorts g w)
  case both b _ _ ih jh => exact .both b (ih f ρ sorts g w) (jh f ρ sorts g w)
  case route m _ ih =>
    exact .cap (ih (fun _ h => f _ (m.subset h)) ρ sorts _ (w.pull m))
  case bind a ha _ _ ih jh =>
    exact .cap (jh (typed_pos ha f) ρ sorts _ (w.cons (makeP f sorts w ha ih)))
  case split h _ ih =>
    have valid : OK k [] (.conj _ _) .fm := f _ h.mem
    cases valid with
    | conj l r =>
      apply Funded.cap
      apply w.read h
      apply splitN
      intro u v hl hr
      apply ih (typed_pos l (typed_pos r f)) ρ sorts
      apply Fits.cons
      · exact w.cons hr
      · exact hl
  case pair h _ _ ih jh =>
    have valid : OK k [] (.conj _ _) .fm := f _ h.mem
    cases valid with
    | conj l r =>
      exact .cap (pairP (makeP f sorts w l ih) (makeP f sorts w r jh) _ (w.read h))
  case gen _ h hf _ ih =>
    exact .cap (generic f sorts w h hf ih _ (w.read h))
  case deny h _ ih =>
    have valid : OK k [] (.neg _) .fm := f _ h.mem
    cases valid with
    | neg inner =>
      exact .cap (ih (typed_neg inner f) ρ sorts _ (w.cons (denyN (w.read h))))
  case affirm h _ ih =>
    have valid : OK k [] (.neg _) .fm := f _ h.mem
    cases valid with
    | neg inner =>
      exact .cap (ih (typed_pos inner f) ρ sorts _ (w.cons (affirmP (w.read h))))
  case spec t h ht _ ih =>
    have valid : OK k [] (.all _ _) .fm := f _ h.mem
    cases valid with
    | all _ ha =>
      have contract := (select_actual sorts ha ht (w.read h)).2
      exact .cap (ih (typed_pos (opened ha ht) f) ρ sorts _ (w.cons contract))
  case betaP h _ ih =>
    have valid : OK k [] (.ap (.abs _ _) _) .fm := f _ h.mem
    obtain ⟨ht,eq⟩ := ScopedSem.beta (M:=algebra k) (σ:=padding) sorts valid
    apply Funded.cap
    apply ih (typed_pos ht f) ρ sorts
    apply w.cons
    simp only [signed,port]
    rw [←eq]
    exact w.read h
  case betaN h _ ih =>
    have valid : OK k [] (.ap (.abs _ _) _) .fm := f _ h.mem
    obtain ⟨ht,eq⟩ := ScopedSem.beta (M:=algebra k) (σ:=padding) sorts valid
    apply Funded.cap
    apply ih (typed_neg ht f) ρ sorts
    apply w.cons
    simp only [signed,port]
    rw [←eq]
    exact w.read h
  case halt h => exact .cap (w.read h _ (endN _))
  case linkAt h j => exact .cap (w.read h _ (w.read j))
  case via xs h lines =>
    exact .cap (lineSafe w xs lines (.one useLine (.slot h.slot)) (Funded.fn (lineP _ (w.read h))))
  case endAt xs lines =>
    exact .cap (lineSafe w xs lines (.one .stop .unit) endSafe)


/-- The grant issued on the original code suffices before any interaction. -/
theorem launch_valid (hk : 1 < k) (u : Handle R k F) : Funded (launch hk u) :=
  safe (issue hk (.authored u)) (well_iff.mp u.sorted) _
    (ScopedSem.free_typed (algebra k) k) _ (seated k _ F)

#print axioms safe
#print axioms launch_valid

end StockSponsor.Live


/-!
**Search terms** · full readback price of a command | closed substitution |
captured continuation | age-preserving lifts | reentry |
arithmetic hypothesis spine | activation reserve

The following map reads a machine state without taking a transition.
Every continuation is retained, including suspended arithmetic readers and reflection methods. The
proofs follow StockSponsorPrice with the new representations.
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
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

def pendingLines (g : Store) (q : V) : List (Role × Nat) → V
  | [] => q
  | (_,i)::xs => passV (get g i) (pendingLines g q xs)

theorem pending_append (g : Store) (q : V) (xs ys : List (Role × Nat)) :
    pendingLines g q (xs++ys) = pendingLines g (pendingLines g q ys) xs := by
  induction xs with
  | nil => rfl
  | cons head xs ih => rcases head with ⟨_,_⟩; exact congrArg (passV _) ih

theorem pending_fill (g : Store) (q : Arg) (xs : List (Role × Nat)) :
    (lineArg (lineArgs xs q)).fill g = pendingLines g ((lineArg q).fill g) xs := by
  induction xs with
  | nil => rfl
  | cons head xs ih => rcases head with ⟨_,_⟩; exact congrArg (passV _) ih

mutual
def cell (hk : 1 < k) {m : Signed} (v : Cell (Code R k) k C m) : V :=
  match v with
  | .neutral _ => base m
  | .clos c g => .fn (write hk c) (env hk g)
  | .pair u w => pairV (cell hk u) (cell hk w)
  | .split c g => splitV (.fn (.split (write hk c)) (env hk g))
  | .family _ _ c g => familyV (.fn (write hk c) (env hk g))
  | .deny q => negativeV (cell hk q)
  | .affirm p => affirmV (cell hk p)
  | .negOut p => denyV (cell hk p)
  | .posOut q => .fn useDeny [cell hk q]
  | .specOut _ _ p => .fn useRequest [cell hk p]
  | .request _ _ q => requestV (cell hk q)
  | .line _ => lineV
  | .takeLine j => resumeV (kont hk j)
  | .stop => endV
  | .castP _ p | .castN _ p => cell hk p
termination_by structural v

def env {F : Frame} (hk : 1 < k) (g : Env (Code R k) k C F) : Store :=
  match g with
  | .nil => []
  | .cons u t => cell hk u :: env hk t
termination_by structural g

def kont (hk : 1 < k) {x y : E} (j : Kont (Code R k) k C x y) : V :=
  match j with
  | .use q => .fn endLine [cell hk q]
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
  | .split c g => congrArg (fun t => splitV (.fn (.split (write hk c)) t)) (env_lift hk g b)
  | .family _ _ c g => congrArg (fun t => familyV (.fn (write hk c) t)) (env_lift hk g b)
  | .takeLine j => congrArg resumeV (kont_lift hk j b)
  | .pair u v => congrArg₂ pairV (cell_lift hk u b) (cell_lift hk v b)
  | .deny p => congrArg negativeV (cell_lift hk p b)
  | .affirm p => congrArg affirmV (cell_lift hk p b)
  | .negOut p => congrArg denyV (cell_lift hk p b)
  | .posOut p => congrArg (fun x => V.fn useDeny [x]) (cell_lift hk p b)
  | .specOut _ _ p => congrArg (fun x => V.fn useRequest [x]) (cell_lift hk p b)
  | .request _ _ p => congrArg requestV (cell_lift hk p b)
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
  | .use q => congrArg (fun x => V.fn endLine [x]) (cell_lift hk q b)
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

end StockSponsor.Live
