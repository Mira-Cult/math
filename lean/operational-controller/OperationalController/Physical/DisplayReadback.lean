import OperationalController.Physical.DisplayPlug
/-! Exact source display reconstruction: Logical, Arithmetic, Readback. -/

/-!
**Search terms** · explicit substitution readback | positive negative
introduction and elimination | caller fresh binder | full beta path
conversion | role-preserving indexed proofs

Build proof terms for the logical values of StockReadyAll. In particular
a family is rebased at the bound of its *new* sequent, including the
displayed universal. A conversion traverses both actual directed paths
to a common reduct and retains the opposite occurrence throughout.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLazyShellLocal (Thin.front Thin.drop Thin.rotate Thin.rehost)
open StockScopeReady (transport rebase)
open StockSponsor.Live.Eager (same pick expandId)
variable {l : Role}

variable {s n : Nat}

def delay (p : SourceTree k (⟨r,neg a⟩::F)) (g : Plug k C F)
    (w : OK k [] a .fm) : Evidence k C (pos a) :=
  ⟨r,w,g [⟨r,neg a⟩] p⟩

def combine (p : Evidence k C (pos a)) (q : Evidence k C (pos b)) :
    Evidence k C (pos (.conj a b)) :=
  let r := newRole C p.role 0
  let row : Row := ⟨r,neg (.conj a b)⟩
  ⟨r,OK.conj p.ok q.ok,.andF a b p.role q.role ⟨0,rfl⟩ (p.lift row).proof (q.lift row).proof⟩

def separate (p : SourceTree k (⟨l,pos a⟩::⟨r,pos b⟩::F)) (g : Plug k C F)
    (w : OK k [] (.conj a b) .fm) : Evidence k C (neg (.conj a b)) :=
  let s := newRole C l 0
  let row : Row := ⟨s,pos (.conj a b)⟩
  let D : Frame := [⟨l,pos a⟩,⟨r,pos b⟩]
  ⟨s,w,.andT a b l r ⟨0,rfl⟩ (.thin (Thin.drop row D C) (g D p))⟩

def universal (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (p : SourceTree k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)) (g : Plug k C F)
    (w : OK k [] (.all s a) .fm) : Evidence k C (pos (.all s a)) :=
  let l := newRole C r 0
  let row : Row := ⟨l,neg (.all s a)⟩
  let i := bound (bracket (row::C))
  let D : Frame := [⟨r,neg (E.plug (.p s i) 0 a)⟩]
  ⟨l,w,.fresh s a i r ⟨0,rfl⟩ (Nat.le_refl _)
    (.thin (Thin.drop row D C) (g D (rebase p hf ha i)))⟩

def demand (h : t.kind k [] = some (.obj s)) (q : Evidence k C (neg (E.plug t 0 a)))
    (w : OK k [] (.all s a) .fm) : Evidence k C (neg (.all s a)) :=
  let l := newRole C q.role 0
  let row : Row := ⟨l,pos (.all s a)⟩
  ⟨l,w,.allT s a t q.role ⟨0,rfl⟩ h (q.lift row).proof⟩

def denial (p : Evidence k C (neg a)) : Evidence k C (pos (.neg a)) :=
  let l := newRole C p.role 0
  ⟨l,OK.neg p.ok,.notF a p.role ⟨0,rfl⟩ (p.lift ⟨l,neg (.neg a)⟩).proof⟩

def assertion (p : Evidence k C (pos a)) : Evidence k C (neg (.neg a)) :=
  let l := newRole C p.role 0
  ⟨l,OK.neg p.ok,.notT a p.role ⟨0,rfl⟩ (p.lift ⟨l,pos (.neg a)⟩).proof⟩

def unnegP (p : Evidence k C (pos (.neg a))) (w : OK k [] a .fm) :
    Evidence k C (neg a) :=
  let l := newRole C p.role 0
  let d := p.lift ⟨l,pos a⟩
  ⟨l,w,d.feed (r:=p.role) (.notT a p.role ⟨0,rfl⟩
    (meetId (l:=l) (r:=p.role) ⟨2,rfl⟩ ⟨0,rfl⟩ w))⟩

def unnegN (p : Evidence k C (neg (.neg a))) (w : OK k [] a .fm) :
    Evidence k C (pos a) :=
  let l := newRole C p.role 0
  let d := p.lift ⟨l,neg a⟩
  ⟨l,w,d.feed (r:=p.role) (.notF a p.role ⟨0,rfl⟩
    (meetId (l:=p.role) (r:=l) ⟨0,rfl⟩ ⟨2,rfl⟩ w))⟩

def instanceOf (h : t.kind k [] = some (.obj s)) (p : Evidence k C (pos (.all s a)))
    (w : OK k [] (E.plug t 0 a) .fm) : Evidence k C (pos (E.plug t 0 a)) :=
  let l := newRole C p.role 0
  let d := p.lift ⟨l,neg (E.plug t 0 a)⟩
  ⟨l,w,d.feed (r:=p.role) (.allT s a t p.role ⟨0,rfl⟩ h
    (meetId (l:=p.role) (r:=l) ⟨0,rfl⟩ ⟨2,rfl⟩ w))⟩

def followF (p : Read C r (neg b)) (e : rootBeta b = some x)
    (f : ∀ (d : Role), Read (⟨d,neg x⟩::C) d (neg x) →
      SourceTree k (⟨d,neg x⟩::C)) : SourceTree k C := by
  obtain ⟨s,body,z,h0,h1⟩ := betaHead e
  cases h0
  cases h1
  let r' := newRole C r 0
  exact .betaF s body z r' p (f r' ⟨0,rfl⟩)

def followT (p : Read C l (pos a)) (e : rootBeta a = some x)
    (w : OK k [] a .fm)
    (f : ∀ (d : Role), Read (⟨d,pos x⟩::C) d (pos x) → OK k [] x .fm →
      SourceTree k (⟨d,pos x⟩::C)) : SourceTree k C := by
  obtain ⟨s,body,z,h0,h1⟩ := betaHead e
  cases h0
  cases h1
  let l' := newRole C l 0
  exact .betaT s body z l' p (f l' ⟨0,rfl⟩ (betaOpened w))

def rightPath {C : Frame} {r : Role} {a b : E} {n : Nat}
    (p : Read C l (pos a)) (q : Read C r (neg b)) (d : Path rootBeta b a n)
    (w : OK k [] a .fm) : SourceTree k C :=
  match d with
  | .nil _ => meetId p q w
  | .cons e t => followF q e fun _ u => rightPath (liftRead p _) u t w
termination_by structural d

def bothPaths {C : Frame} {l : Role} {a x : E} {n j : Nat}
    (p : Read C l (pos a)) (q : Read C r (neg b)) (d : Path rootBeta a x n)
    (e : Path rootBeta b x j) (w : OK k [] a .fm) : SourceTree k C :=
  match d with
  | .nil _ => rightPath p q e w
  | .cons edge t => followT p edge w fun _ u v => bothPaths u (liftRead q _) t e v
termination_by structural d

def bridge (p : Read C l (pos a)) (q : Read C r (neg b))
    (z : Zig rootBeta a b n) (w : OK k [] a .fm) : SourceTree k C :=
  bothPaths p q z.valley.left z.valley.right w

def transportP (z : Zig rootBeta a b n) (p : Evidence k C (pos a))
    (w : OK k [] b .fm) : Evidence k C (pos b) :=
  let l := newRole C p.role 0
  let d := p.lift ⟨l,neg b⟩
  ⟨l,w,d.feed (r:=p.role) (bridge (l:=p.role) (r:=l) ⟨0,rfl⟩ ⟨1,rfl⟩ z p.ok)⟩

def transportN (z : Zig rootBeta a b n) (q : Evidence k C (neg a))
    (w : OK k [] b .fm) : Evidence k C (neg b) :=
  let l := newRole C q.role 0
  let d := q.lift ⟨l,pos b⟩
  ⟨l,w,d.feed (r:=q.role) (bridge (l:=l) (r:=q.role) ⟨1,rfl⟩ ⟨0,rfl⟩ (reverseZig z) w)⟩

#print axioms universal
#print axioms instanceOf
#print axioms bothPaths
#print axioms transportP

end StockSponsor.Live.Display


/-!
**Search terms** · arithmetic evaluation context | ILine elimination |
readback of pending transitivity and congruence | structural reindexing

A line continuation is a proof context with one hole for a derivation
of the indicated equality. Its hole can occur under further binders.
A left binary frame closes its suspended right premise by an indexed
cut. A right frame carries the first line itself. The input environment
and the stored continuation use the same map into the current frame.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLazyShellLocal (Thin.front Thin.drop Thin.rotate Thin.rehost)
open StockScopeReady (transport rebase)
open StockSponsor.Live.Eager (same pick expandId)
variable {l : Role}

open StockLazyShellLocal (Thin.find)
variable {u v : E}

def lineAt (m : ThinMap D C) {x y : E} (d : ILine k C x y) : ILine k D x y :=
  match d with
  | .hyp x y h => .hyp x y (Thin.find m h)
  | .refl x h => .refl x h
  | .sym p => .sym (lineAt m p)
  | .trans p q => .trans (lineAt m p) (lineAt m q)
  | .succ p => .succ (lineAt m p)
  | .inj x y p => .inj x y (lineAt m p)
  | .add p q => .add (lineAt m p) (lineAt m q)
  | .mul p q => .mul (lineAt m p) (lineAt m q)
  | .addZ x h => .addZ x h
  | .mulZ x h => .mulZ x h
  | .addS x y h v => .addS x y h v
  | .mulS x y h v => .mulS x y h v
termination_by structural d

theorem lineAt_erase (m : ThinMap D C) (d : ILine k C x y) :
    (lineAt m d).erase = d.erase := by
  induction d <;> simp_all only [lineAt,ILine.erase]

abbrev Hole (k : Nat) (C : Frame) (x y : E) :=
  ∀ {D : Frame}, ThinMap D C → ILine k D x y → SourceTree k D

def place (C : Frame) := newRole C ⟨[],[]⟩ 0

def lineProof (d : ILine k C x y) (w : OK k [] (.eq x y) .fm) :
    Evidence k C (pos (.eq x y)) :=
  let l := place C
  ⟨l,w,.clashE (r:=l) (lineLift d ⟨l,neg (.eq x y)⟩) ⟨0,rfl⟩⟩

def closedLine (d : ILine k F x y) (g : Plug k C F) (w : OK k [] (.eq x y) .fm) :
    Evidence k C (pos (.eq x y)) :=
  let p := lineProof d w
  ⟨p.role,w,g [⟨p.role,neg (.eq x y)⟩] p.proof⟩

def holeProof (f : Hole k C x y) (w : OK k [] (.eq x y) .fm) :
    Evidence k C (neg (.eq x y)) :=
  let l := place C
  let row : Row := ⟨l,pos (.eq x y)⟩
  ⟨l,w,f (Thin.front row (same C)) (.hyp (r:=l) x y ⟨0,rfl⟩)⟩

def askLine (p : Evidence k C (pos (.eq x y))) (f : Hole k C x y) : SourceTree k C :=
  let l := newRole C p.role 1
  let row : Row := ⟨l,pos (.eq x y)⟩
  p.feed (r:=l) (f (Thin.front row (same C)) (.hyp (r:=l) x y ⟨0,rfl⟩))

def useLine (q : Evidence k C (neg (.eq x y))) : Hole k C x y :=
  fun {D} m d =>
    let l := newRole D q.role 1
    (q.rehost m).feed (r:=l) (.clashE (r:=l) (lineLift d ⟨l,neg (.eq x y)⟩) ⟨0,rfl⟩)

/-- Transfer a fixed, already decoded operand into the frame in which
its sibling is requested. The newly introduced read is exactly slot 0.
The supplied left line is lifted under precisely this new row. -/
def later (q : Evidence k C (pos (.eq u v)))
    (op : ∀ {D : Frame}, ILine k D x y → ILine k D u v → ILine k D a b)
    (f : Hole k C a b) : Hole k C x y :=
  fun {D} m d =>
    let l := newRole D q.role 1
    let row : Row := ⟨l,pos (.eq u v)⟩
    (q.rehost m).feed (r:=l)
      (f (Thin.front row m) (op (lineLift d row) (.hyp (r:=l) u v ⟨0,rfl⟩)))

def earlier (p : ILine k C x y)
    (op : ∀ {D : Frame}, ILine k D x y → ILine k D u v → ILine k D a b)
    (f : Hole k C a b) : Hole k C u v :=
  fun m d => f m (op (lineAt m p) d)

#print axioms lineAt_erase
#print axioms later
#print axioms earlier

end StockSponsor.Live.Display


/-!
**Search terms** · total readback | live explicit cuts | closure to
indexed proof | continuation inversion | literal input preservation

Reconstruct each current proof by primitive case distinctions and
structural recursion on the captured syntax. The old program, step
function, normal form and execution log are never used for readback.
The first administrative cut dispatch at identity environment preserves
the exact cut and both of its ordered subproofs.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLazyShellLocal (Thin.front Thin.drop Thin.rotate Thin.rehost)
open StockScopeReady (transport rebase)
open StockSponsor.Live.Eager (same pick expandId)
variable {l : Role}

/-- With no other premise in front, the immediate cut loan already has
the two required operand contexts. Do not insert identity thinnings. -/
def loan {row : Row} (v : Value k C row.sign) (d : Evidence k C row.sign)
    (g : Plug k C F) : Plug k C (row::F) := by
  rcases row with ⟨l,m⟩
  refine match v with
  | .suspend _ _ => fun D =>
    match D with
    | [] => fun t => d.feed (r:=l) (g [⟨l,_⟩] t)
    | b::bs => bind d g (b::bs)
  | _ => insert v d g

mutual
def showValue (hk : 1 < k) {m : Signed} (v : Value k C m) (h : soundV v) :
    Evidence k C m :=
  match v with
  | .neutral p => offered p h.1
  | .suspend t g => delay t (showEnv hk g h.2) h.1
  | .pair p q => combine (showValue hk p h.2.1) (showValue hk q h.2.2)
  | .split t g => separate t (showEnv hk g h.2) h.1
  | .family hf ha t g => universal hf ha t (showEnv hk g h.2) h.1
  | .deny p => denial (showValue hk p h.2)
  | .affirm p => assertion (showValue hk p h.2)
  | .negOut p => unnegP (showValue hk p h.2) h.1
  | .posOut p => unnegN (showValue hk p h.2) h.1
  | .specOut _ ht p => instanceOf ht (showValue hk p h.2) h.1
  | .request _ ht p => demand ht (showValue hk p h.2) h.1
  | .line d => lineProof d h.1
  | .takeLine j => holeProof (showKont hk j h.2) h.1
  | .stop => ⟨place C,h.1,.bot (r:=place C) ⟨0,rfl⟩⟩
  | .castP z p => transportP z (showValue hk p h.2) h.1
  | .castN z q => transportN z (showValue hk q h.2) h.1
termination_by structural v

def showEnv (hk : 1 < k) {F : Frame} (g : Env k C F) (h : soundE g) :
    Plug k C F :=
  fast g (match g with
  | .nil => empty
  | .cons v t => loan v (showValue hk v h.1) (showEnv hk t h.2))
termination_by structural g

def showKont (hk : 1 < k) {x y : E} (j : LineK k C x y) (h : soundK j) :
    Hole k C x y :=
  match j with
  | .use q => useLine (showValue hk q h)
  | .refute x => fun _ d => .impossible x d
  | .sym t => fun m d => showKont hk t h m (.sym d)
  | .succ t => fun m d => showKont hk t h m (.succ d)
  | .inj t => fun m d => showKont hk t h m (.inj _ _ d)
  | .transL d g t => later (closedLine d (showEnv hk g h.1) (line_ok hk h.1.typedFrame d))
      (fun u v => .trans u v) (showKont hk t h.2)
  | .addL d g t => later (closedLine d (showEnv hk g h.1) (line_ok hk h.1.typedFrame d))
      (fun u v => .add u v) (showKont hk t h.2)
  | .mulL d g t => later (closedLine d (showEnv hk g h.1) (line_ok hk h.1.typedFrame d))
      (fun u v => .mul u v) (showKont hk t h.2)
  | .transR d t => earlier d (fun u v => .trans u v) (showKont hk t h)
  | .addR d t => earlier d (fun u v => .add u v) (showKont hk t h)
  | .mulR d t => earlier d (fun u v => .mul u v) (showKont hk t h)
termination_by structural j
end

def splice {n : Nat} (p : Evidence k C (pos a)) (q : Evidence k C (neg b))
    (z : Zig rootBeta a b n) : SourceTree k C :=
  match z with
  | .nil _ => p.feed q.proof
  | .forth e t => (transportP (.forth e t) p q.ok).feed q.proof
  | .back e t => (transportP (.back e t) p q.ok).feed q.proof

def readback (hk : 1 < k) (c : Cmd k C) (h : Legal c) : SourceTree k C :=
  match c with
  | .exec p g => showEnv hk g h [] p
  | .play p q z => splice (showValue hk p h.1) (showValue hk q h.2) z
  | .arith d g j => askLine (closedLine d (showEnv hk g h.1) (line_ok hk h.1.typedFrame d))
      (showKont hk j h.2)
  | .retLine d j => showKont hk j h (same C) d

theorem show_seed (hk : 1 < k) (h : soundE (Env.seed (k:=k) C))
    (D : Frame) (p : SourceTree k (D++C)) : showEnv hk (Env.seed C) h D p = p := by
  rw [showEnv.eq_def]
  exact fast_seed _ _ _

theorem initial (hk : 1 < k) (h : typed k (bracket C)) (p : SourceTree k C) :
    readback hk (kickoff p) (seeded h) = p :=
  show_seed hk (seeded h) [] p

theorem audit (hk : 1 < k) (w : typed k (bracket C)) (c : Cmd k C) (h : Legal c) :
    (readback hk c h).erase.audit k (bracket C) = true :=
  (readback hk c h).erase_audit (well_iff.mpr w)

/-- Entering the right premise of a literal cut moves the cursor and
stores the left proof. As an unmarked proof this is an exact stutter. -/
theorem cutSilent (hk : 1 < k) (w : typed k (bracket C)) (ha : a.kind k [] = some .fm)
    (p : SourceTree k (⟨l,neg a⟩::C)) (q : SourceTree k (⟨r,pos a⟩::C)) :
    readback hk (.exec q (.cons (.suspend p (Env.seed C)) (Env.seed C)))
      ⟨⟨OK.ofCheck ha,seeded w⟩,seeded w⟩ = .cut a l r ha p q := by
  have ne : (⟨r,pos a⟩ : Row)::C ≠ C := by
    intro e
    have := congrArg List.length e
    simp at this
  simp only [readback,showEnv,fast,dite_eq_right ne,showValue]
  change Full.ITree.cut a l r ha
    (showEnv hk (Env.seed C) (seeded w) [⟨l,neg a⟩] p)
    (showEnv hk (Env.seed C) (seeded w) [⟨r,pos a⟩] q) = _
  rw [show_seed,show_seed]

#print axioms cutSilent
#print axioms readback
#print axioms initial
#print axioms audit

end StockSponsor.Live.Display
