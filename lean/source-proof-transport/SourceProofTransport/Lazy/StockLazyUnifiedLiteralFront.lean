
import SourceProofTransport.Lazy.StockLazyUnifiedLiteralStructural

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockScopeReady (Ren Binding mapFrame mapSign readMap lookup paint_kind paintPlug)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- A mounted ordinary proof head records its original immediate
unpainted children, with exact typed mount to every consumed child.
Thus a smaller printed replacement does not satisfy this roster. -/
inductive LiteralFront (R : Root) (k : Nat) (original : CutTree) :
    {D : Frame} → Instr (Code R k) k D → Type where
  | thin {F D J : Frame} (map : ThinMap F D) (body : StockReadyAll.SourceTree k J)
      (mount : Mount k J D) (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.thin map (mount.install (Code.ready (R:=R) body)))
  | notT {F J : Frame} {r z : Role} {a : E} (read : Read F r (pos (.neg a)))
      (body : StockReadyAll.SourceTree k J) (mount : Mount k J (⟨z,neg a⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.notT a z read (mount.install (Code.ready (R:=R) body)))
  | notF {F J : Frame} {r z : Role} {a : E} (read : Read F r (neg (.neg a)))
      (body : StockReadyAll.SourceTree k J) (mount : Mount k J (⟨z,pos a⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.notF a z read (mount.install (Code.ready (R:=R) body)))
  | andT {F J : Frame} {r l z : Role} {a b : E} (read : Read F r (pos (.conj a b)))
      (body : StockReadyAll.SourceTree k J) (mount : Mount k J (⟨l,pos a⟩::⟨z,pos b⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.andT a b l z read (mount.install (Code.ready (R:=R) body)))
  | andF {F J K : Frame} {r l z : Role} {a b : E} (read : Read F r (neg (.conj a b)))
      (L : StockReadyAll.SourceTree k J) (mL : Mount k J (⟨l,neg a⟩::F))
      (T : StockReadyAll.SourceTree k K) (mT : Mount k K (⟨z,neg b⟩::F))
      (ll : LiteralChild L.erase original) (rr : LiteralChild T.erase original) :
      LiteralFront R k original (.andF a b l z read
        (mL.install (Code.ready (R:=R) L)) (mT.install (Code.ready (R:=R) T)))
  | cut {F J K : Frame} {l z : Role} {a : E} (wf : a.kind k [] = some .fm)
      (L : StockReadyAll.SourceTree k J) (mL : Mount k J (⟨l,neg a⟩::F))
      (T : StockReadyAll.SourceTree k K) (mT : Mount k K (⟨z,pos a⟩::F))
      (ll : LiteralChild L.erase original) (rr : LiteralChild T.erase original) :
      LiteralFront R k original (.cut a l z wf
        (mL.install (Code.ready (R:=R) L)) (mT.install (Code.ready (R:=R) T)))
  | allT {F J : Frame} {r z : Role} {s : Nat} {a t : E} (read : Read F r (pos (E.all s a)))
      (wf : t.kind k [] = some (.obj s)) (body : StockReadyAll.SourceTree k J)
      (mount : Mount k J (⟨z,pos (E.plug t 0 a)⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.allT s a t z read wf (mount.install (Code.ready (R:=R) body)))
  | fresh {F J : Frame} {r z : Role} {s n : Nat} {a : E} (read : Read F r (neg (E.all s a)))
      (hf : bound (bracket F) ≤ n) (body : StockReadyAll.SourceTree k J)
      (mount : Mount k J (⟨z,neg (E.plug (.p s n) 0 a)⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.fresh s a n z read hf (mount.install (Code.ready (R:=R) body)))
  | betaT {F J : Frame} {r z : Role} {s : Nat} {a t : E} (read : Read F r (pos (.ap (.abs s a) t)))
      (body : StockReadyAll.SourceTree k J) (mount : Mount k J (⟨z,pos (E.plug t 0 a)⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.betaT s a t z read (mount.install (Code.ready (R:=R) body)))
  | betaF {F J : Frame} {r z : Role} {s : Nat} {a t : E} (read : Read F r (neg (.ap (.abs s a) t)))
      (body : StockReadyAll.SourceTree k J) (mount : Mount k J (⟨z,neg (E.plug t 0 a)⟩::F))
      (lt : LiteralChild body.erase original) :
      LiteralFront R k original (.betaF s a t z read (mount.install (Code.ready (R:=R) body)))
  | bot {F : Frame} {r : Role} (read : Read F r (pos .bot)) :
      LiteralFront R k original (.bot read)
  | ident {F : Frame} {l r : Role} {a b : E} (p : Read F l (pos (.ap a b))) (q : Read F r (neg (.ap a b))) :
      LiteralFront R k original (.ident a b p q)
  | clashE {F : Frame} {r : Role} {x y : E} (line : Full.ILine k F x y) (read : Read F r (neg (.eq x y))) :
      LiteralFront R k original (.clashE line read)
  | impossible {F : Frame} {x : E} (line : Full.ILine k F (.succ x) .zero) :
      LiteralFront R k original (.impossible x line)

def LiteralFront.ready {F : Frame} (p : StockReadyAll.SourceTree k F) :
    LiteralFront R k p.erase (readyHead p (Code.ready (R:=R))) := by
  cases p with
  | thin map child => exact .thin map child (.named _) (.thin _ _)
  | cut a l r wf L T => exact .cut wf L (.named _) T (.named _) (.cutL _ _ _) (.cutR _ _ _)
  | andT a b l r read body => exact .andT read body (.named _) (.andT _ _ _)
  | andF a b l r read L T => exact .andF read L (.named _) T (.named _) (.andFL _ _ _ _) (.andFR _ _ _ _)
  | fresh s a n r read hf body => exact .fresh read hf body (.named _) (.fresh _ _ _ _)
  | notT a r h body => exact .notT h body (.named _) (.notT _ _)
  | notF a r h body => exact .notF h body (.named _) (.notF _ _)
  | allT => exact .allT (by assumption) (by assumption) _ (.named _) (.allT _ _ _ _)
  | betaT s a t r h body => exact .betaT h body (.named _) (.betaT _ _ _ _)
  | betaF s a t r h body => exact .betaF h body (.named _) (.betaF _ _ _ _)
  | bot h => exact .bot h
  | ident a b h j => exact .ident h j
  | clashE d r => exact .clashE d r
  | impossible x d => exact .impossible d

theorem mount_transport {F D J : Frame} (e : D = J) (m : Mount k F D) (p : Code R k F) :
    codeTransport e (m.install p) = (e ▸ m).install p := by cases e; rfl

def LiteralFront.paint {D : Frame} {t : CutTree} {code : Instr (Code R k) k D} (B : Ren k)
    (frame : LiteralFront R k t code) :
    LiteralFront R k t (code.paintHead B Code.paint) := by
  cases frame with
  | thin map p m h => exact .thin (StockScopeReady.thinMap B map) p (.paint B m) h
  | notT r p m h => exact .notT (readMap B r) p (.paint B m) h
  | notF r p m h => exact .notF (readMap B r) p (.paint B m) h
  | andT r p m h => exact .andT (readMap B r) p (.paint B m) h
  | andF r L mL T mT l r0 => exact .andF (readMap B r) L (.paint B mL) T (.paint B mT) l r0
  | cut wf L mL T mT l r => exact .cut (paint_kind B wf) L (.paint B mL) T (.paint B mT) l r
  | @allT J r z s a t read wf p m child =>
    simp only [Instr.paintHead]
    have reindex (eq : mapFrame B (⟨z,pos (E.plug t 0 a)⟩::D) =
        ⟨z,pos (E.plug (RichGentzen.Internal.paint (lookup B) t) 0 (RichGentzen.Internal.paint (lookup B) a))⟩::mapFrame B D) :
        codeTransport eq (.paint B (m.install (Code.ready (R:=R) p))) =
        (eq ▸ (Mount.paint B m)).install (Code.ready (R:=R) p) :=
      mount_transport eq (.paint B m) (Code.ready p)
    rw [reindex]
    exact .allT (readMap B read) (paint_kind B wf) p _ child
  | @fresh J r z s n a read hf p m child =>
    simp only [Instr.paintHead]
    let new := bound (bracket (mapFrame B D))
    let E' := Binding.nominal k s n new :: B
    have reindex (eq : mapFrame E' (⟨z,neg (E.plug (.p s n) 0 a)⟩::D) =
        ⟨z,neg (E.plug (.p s new) 0 (RichGentzen.Internal.paint (lookup B) a))⟩::mapFrame B D) :
        codeTransport eq (.paint E' (m.install (Code.ready (R:=R) p))) =
        (eq ▸ (Mount.paint E' m)).install (Code.ready (R:=R) p) :=
      mount_transport eq (.paint E' m) (Code.ready p)
    rw [reindex]
    exact .fresh (readMap B read) (Nat.le_refl _) p _ child
  | @betaT J r z s a t read p m child =>
    simp only [Instr.paintHead]
    have reindex (eq : mapFrame B (⟨z,pos (E.plug t 0 a)⟩::D) =
        ⟨z,pos (E.plug (RichGentzen.Internal.paint (lookup B) t) 0 (RichGentzen.Internal.paint (lookup B) a))⟩::mapFrame B D) :
        codeTransport eq (.paint B (m.install (Code.ready (R:=R) p))) =
        (eq ▸ (Mount.paint B m)).install (Code.ready (R:=R) p) :=
      mount_transport eq (.paint B m) (Code.ready p)
    rw [reindex]
    exact .betaT (readMap B read) p _ child
  | @betaF J r z s a t read p m child =>
    simp only [Instr.paintHead]
    have reindex (eq : mapFrame B (⟨z,neg (E.plug t 0 a)⟩::D) =
        ⟨z,neg (E.plug (RichGentzen.Internal.paint (lookup B) t) 0 (RichGentzen.Internal.paint (lookup B) a))⟩::mapFrame B D) :
        codeTransport eq (.paint B (m.install (Code.ready (R:=R) p))) =
        (eq ▸ (Mount.paint B m)).install (Code.ready (R:=R) p) :=
      mount_transport eq (.paint B m) (Code.ready p)
    rw [reindex]
    exact .betaF (readMap B read) p _ child
  | bot r => exact .bot (readMap B r)
  | ident p q => exact .ident (readMap B p) (readMap B q)
  | clashE line r => exact .clashE (StockScopeReady.lineMap B line) (readMap B r)
  | impossible line => exact .impossible (StockScopeReady.lineMap B line)

/-- Exhaustive compiler-issued head classification, through arbitrary
legal mounts. This does not yet assign truth candidates to the actual
ordered ports of those heads. -/
theorem mounted_literal_roster {F D : Frame} (m : Mount k F D)
    (p : StockReadyAll.SourceTree k F) :
    ∃ i : Instr (Code R k) k D,
      Nonempty (LiteralFront R k p.erase i) ∧ revealHead hk (m.install (Code.ready (R:=R) p)) = .rule i := by
  induction m with
  | named => exact ⟨_,⟨LiteralFront.ready p⟩,rfl⟩
  | paint B m ih =>
    obtain ⟨i,⟨f⟩,h⟩ := ih p
    exact ⟨_,⟨f.paint B⟩,by
      change (revealHead hk (m.install (Code.ready (R:=R) p))).paint B = _
      rw [h]
      rfl⟩
  | cast h m ih =>
    cases h
    obtain ⟨i,⟨f⟩,q⟩ := ih p
    exact ⟨i,⟨f⟩,by
      change (revealHead hk (m.install (Code.ready (R:=R) p))).cast rfl = _
      rw [q]
      rfl⟩

/-- Precisely the local semantic port obligations of a realized
mounted literal head. This is not a recursion or an Acc hypothesis.
In particular Fresh and AllT use selected argument tests at the
actual scoped Read, rather than quantifier formula equality. -/
def LiteralFront.portTests {D C : Frame} {t : CutTree} {i : Instr (Code R k) k D}
    (f : LiteralFront R k t i) (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (ρ : ScopedSem.Objects (CoreTests R k)) (σ : ScopedSem.Stack (CoreTests R k))
    (sorts : RichGentzen.Internal.Typed k (ScopedSem.visible ρ)) : Prop :=
  match f with
  | .thin .. | .cut .. | .betaT .. | .betaF .. => True
  | .notT h _ _ _ => ∃ X, Included (world.read h).candidate (crossNot (hk:=hk) X)
  | .notF h _ _ _ => ∃ X, Included (crossNot (hk:=hk) X) (world.read h).candidate
  | .andT h _ _ _ => ∃ X Y, Included (world.read h).candidate (crossAnd (hk:=hk) X Y)
  | .andF h _ _ _ _ _ _ => ∃ X Y, Included (crossAnd (hk:=hk) X Y) (world.read h).candidate
  | @allT _ _ _ _ _ _ _ s a t principal _ _ _ _ =>
    OK k [s] a .fm ∧ RichGentzen.Internal.paint (ScopedSem.visible ρ) t = t ∧
      (world.read principal).candidate =
        selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts)
  | @fresh _ _ _ _ _ _ _ s _ a principal _ _ _ _ =>
    OK k [s] a .fm ∧ Included
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts))
      (world.read principal).candidate
  | .bot h => Included (world.read h).candidate (rejectCores R k)
  | .ident p q => Included (world.read p).candidate (world.read q).candidate
  | .clashE _ principal => EqWorld (hk:=hk) g ∧ Included (eqCores R k) (world.read principal).candidate
  | .impossible _ => EqWorld (hk:=hk) g

theorem actual_literal_case
    {C F D : Frame} (root : StockReadyAll.SourceTree k F) (mount : Mount k F D)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (ρ : ScopedSem.Objects (CoreTests R k)) (σ : ScopedSem.Stack (CoreTests R k))
    (sorts : RichGentzen.Internal.Typed k (ScopedSem.visible ρ))
    (i : Instr (Code R k) k D) (front : LiteralFront R k root.erase i)
    (actual : revealHead hk (mount.install (Code.ready (R:=R) root)) = .rule i)
    (roles : front.portTests g world ρ σ sorts)
    (ih : StructuralIH (.literal root mount g world)) : accessible hk (.exec (mount.install (.ready root)) g) := by
  cases front with
  | thin map p m h => exact literal_mounted_thin root mount p m h g world map actual ih
  | notT read p m h =>
    obtain ⟨X,exact⟩ := roles
    exact literal_mounted_notT root mount p m h g world X read exact actual ih
  | notF read p m h =>
    obtain ⟨X,exact⟩ := roles
    exact literal_mounted_notF root mount p m h g world X read exact actual ih
  | andT read p m h =>
    obtain ⟨X,Y,exact⟩ := roles
    exact literal_mounted_andT root mount p m h g world X Y read exact actual ih
  | andF read L mL T mT ll rr =>
    obtain ⟨X,Y,exact⟩ := roles
    exact literal_mounted_andF root mount L mL T mT ll rr g world X Y read exact actual ih
  | cut wf L mL T mT ll rr =>
    exact literal_mounted_cut root mount L mL T mT ll rr g world ρ σ sorts wf actual ih
  | allT read wf p m h =>
    obtain ⟨body,view,exact⟩ := roles
    exact literal_mounted_allT root mount p m h ρ σ sorts body read wf view g world actual exact ih
  | fresh read hf p m h =>
    obtain ⟨body,exact⟩ := roles
    exact literal_mounted_fresh root mount p m h ρ σ sorts body read hf g world actual exact ih
  | betaT read p m h => exact literal_mounted_betaT root mount p m h g world read actual ih
  | betaF read p m h => exact literal_mounted_betaF root mount p m h g world read actual ih
  | bot read =>
    exact literal_bot_fund _ read g actual (cross_pos_monotone (by exact roles) (world.read read).realizes)
  | ident p q => exact literal_id_fund _ p q g world actual (by exact roles)
  | clashE line read =>
    exact literal_clashE_fund _ line read g actual roles.1 (cross_neg_antitone roles.2 (world.read read).realizes)
  | impossible line =>
    exact literal_impossible_fund _ line g actual (by exact roles)

/-- Every actual mounted literal, from its actual 14-way code roster
and proper-subtree induction. The sole remaining dynamic input here
is the orientation/realization of its actual selected ports. -/
theorem actual_mounted_literal_fund
    {C F D : Frame} (root : StockReadyAll.SourceTree k F) (mount : Mount k F D)
    (g : Env (Code R k) k C D) (world : OccurrenceEnv hk g)
    (ρ : ScopedSem.Objects (CoreTests R k)) (σ : ScopedSem.Stack (CoreTests R k))
    (sorts : RichGentzen.Internal.Typed k (ScopedSem.visible ρ))
    (ports : ∀ i : Instr (Code R k) k D,
      revealHead hk (mount.install (Code.ready (R:=R) root)) = .rule i →
        ∀ front : LiteralFront R k root.erase i, front.portTests g world ρ σ sorts)
    (ih : StructuralIH (.literal root mount g world)) : accessible hk (.exec (mount.install (.ready root)) g) := by
  obtain ⟨i,⟨front⟩,actual⟩ := mounted_literal_roster (R:=R) (hk:=hk) mount root
  exact actual_literal_case root mount g world ρ σ sorts i front actual (ports i actual front) ih

#print axioms actual_literal_case
#print axioms actual_mounted_literal_fund

#print axioms mounted_literal_roster
end StockLazyUnifiedFront.ScopeCredit

