import OperationalController.Physical.DisplayEagerTrace
/-! Exact source display reconstruction: Sorts, Preserve, Plug. -/

/-!
**Search terms** · sort preservation of explicit substitutions |
all hidden lexical frames | typed arithmetic endpoints |
continuation well formedness | beta casts

A Value is indexed by a formula, without a formation proof for that
formula. Here the predicate also checks the hidden types of operands
and captured environments. It mentions neither execution nor budgets.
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

def Sorted (k : Nat) : Signed → Prop
  | .pos a | .neg a => OK k [] a .fm

theorem line_ends (hk : 1 < k) (w : typed k (bracket F)) (d : ILine k F x y) :
    OK k [] x (.obj 0) ∧ OK k [] y (.obj 0) := by
  have z : OK k [] .zero (.obj 0) := .zero (by omega)
  induction d with
  | hyp x y h =>
    have e : OK k [] (.eq x y) .fm := w _ h.mem
    cases e with
    | eq l r => exact ⟨l,r⟩
  | refl _ h => exact ⟨.ofCheck h,.ofCheck h⟩
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩
  | succ _ ih => exact ⟨.succ ih.1,.succ ih.2⟩
  | add _ _ ih jh => exact ⟨.add ih.1 jh.1,.add ih.2 jh.2⟩
  | mul _ _ ih jh => exact ⟨.mul ih.1 jh.1,.mul ih.2 jh.2⟩
  | inj _ _ _ ih =>
    obtain ⟨l,r⟩ := ih
    cases l with
    | succ a => cases r with
      | succ b => exact ⟨a,b⟩
  | addZ _ h => exact ⟨.add (.ofCheck h) z,.ofCheck h⟩
  | mulZ _ h => exact ⟨.mul (.ofCheck h) z,z⟩
  | addS _ _ h v =>
    exact ⟨.add (.ofCheck h) (.succ (.ofCheck v)),.succ (.add (.ofCheck h) (.ofCheck v))⟩
  | mulS _ _ h v =>
    exact ⟨.mul (.ofCheck h) (.succ (.ofCheck v)),.add (.mul (.ofCheck h) (.ofCheck v)) (.ofCheck h)⟩

theorem line_ok (hk : 1 < k) (w : typed k (bracket F)) (d : ILine k F x y) :
    OK k [] (.eq x y) .fm := .eq (line_ends hk w d).1 (line_ends hk w d).2

mutual
def soundV {m : Signed} (v : Value k C m) : Prop :=
  Sorted k m ∧
  match v with
  | .neutral _ | .line _ | .stop => True
  | .suspend _ g | .split _ g | .family _ _ _ g => soundE g
  | .pair p q => soundV p ∧ soundV q
  | .deny q | .affirm q | .negOut q | .posOut q | .specOut _ _ q | .request _ _ q => soundV q
  | .takeLine j => soundK j
  | .castP _ p | .castN _ p => soundV p
termination_by structural v

def soundE {F : Frame} (g : Env k C F) : Prop :=
  match g with
  | .nil => True
  | .cons v t => soundV v ∧ soundE t
termination_by structural g

def soundK {x y : E} (j : LineK k C x y) : Prop :=
  match j with
  | .use w => soundV w
  | .refute _ => True
  | .sym q | .succ q | .inj q | .transR _ q | .addR _ q | .mulR _ q => soundK q
  | .transL _ g q | .addL _ g q | .mulL _ g q => soundE g ∧ soundK q
termination_by structural j
end

def Legal : Cmd k C → Prop
  | .exec _ g => soundE g
  | .play p q _ => soundV p ∧ soundV q
  | .arith _ g j => soundE g ∧ soundK j
  | .retLine _ j => soundK j

def Preserved : Action k C → Prop
  | .andF _ _ _ _ _ x y => Legal x ∧ Legal y
  | .go x | .andT _ _ _ _ _ x | .fresh _ _ _ _ _ _ x | .betaT _ _ _ _ _ x
  | .betaF _ _ _ _ _ x | .notT _ _ _ x | .notF _ _ _ x | .allT _ _ _ _ _ _ x => Legal x
  | .done .. | .identity .. => True

theorem typed_row (h : Sorted k m) (w : typed k (bracket F)) :
    typed k (bracket (⟨r,m⟩::F)) := by
  cases m
  · exact typed_pos h w
  · exact typed_neg h w

theorem soundV.sorted {v : Value k C m} (h : soundV v) : Sorted k m := by
  cases v <;> exact h.1

theorem soundE.typedFrame {g : Env k C F} (h : soundE g) : typed k (bracket F) := by
  induction F with
  | nil => cases g; intro _ u; contradiction
  | cons row F ih =>
    rcases row with ⟨l,v⟩
    cases g with
    | cons => exact typed_row h.1.sorted (ih h.2)

theorem soundE.read {F : Frame} {g : Env k C F} (h : soundE g) (p : Read F r m) :
    soundV (g.read p) := by
  cases g with
  | nil => have e := p.hit; simp at e
  | @cons f row v t =>
    rcases p with ⟨i,e⟩
    cases i with
    | zero =>
      have hit : row = ⟨r,m⟩ := Option.some.inj e
      cases hit
      exact h.1
    | succ i => exact read (g:=t) h.2 ⟨i,e⟩
termination_by structural g

theorem soundE.pull {g : Env k C F} (h : soundE g) (m : ThinMap F D) : soundE (g.pull m) := by
  induction m with
  | nil => trivial
  | cons p _ ih => exact ⟨h.read p,ih⟩

mutual
theorem soundV.lift {m : Signed} (v : Value k C m) (h : soundV v) (b : Row) :
    soundV (v.lift b) :=
  match v with
  | .neutral _ | .line _ | .stop => ⟨h.1,trivial⟩
  | .suspend _ g | .split _ g | .family _ _ _ g => ⟨h.1,soundE.lift g h.2 b⟩
  | .pair p q => ⟨h.1,soundV.lift p h.2.1 b,soundV.lift q h.2.2 b⟩
  | .takeLine j => ⟨h.1,soundK.lift j h.2 b⟩
  | .castP _ p | .castN _ p | .deny p | .affirm p | .negOut p | .posOut p
  | .specOut _ _ p | .request _ _ p => ⟨h.1,soundV.lift p h.2 b⟩
termination_by structural v

theorem soundE.lift {F : Frame} (g : Env k C F) (h : soundE g) (b : Row) :
    soundE (g.lift b) :=
  match g with
  | .nil => trivial
  | .cons v t => ⟨soundV.lift v h.1 b,soundE.lift t h.2 b⟩
termination_by structural g

theorem soundK.lift {x y : E} (j : LineK k C x y) (h : soundK j) (b : Row) :
    soundK (j.lift b) :=
  match j with
  | .use p => soundV.lift p h b
  | .refute _ => trivial
  | .transL _ g t | .addL _ g t | .mulL _ g t =>
    ⟨soundE.lift g h.1 b,soundK.lift t h.2 b⟩
  | .sym t | .succ t | .inj t | .transR _ t | .addR _ t | .mulR _ t => soundK.lift t h b
termination_by structural j
end

theorem seeded (w : typed k (bracket C)) : soundE (Env.seed (k:=k) C) := by
  induction C with
  | nil => trivial
  | cons row C ih =>
    rcases row with ⟨r,m⟩
    have s : Sorted k m := by
      cases m <;> exact w _ List.mem_cons_self
    have t := ih (fun a h => w a (List.mem_cons_of_mem _ h))
    exact ⟨⟨s,trivial⟩,soundE.lift _ t _⟩

#print axioms line_ok
#print axioms soundV.lift
#print axioms seeded

end StockSponsor.Live.Display


/-!
**Search terms** · subject reduction | all eager commands | type safety of
captures | hidden slots | arbitrary beta zigzags | arithmetic continuation

The invariant is preserved by the independent eager relation including
both branches of a split and the optional identity contraction.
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

variable {n : Nat} {l : Role}

theorem exec_ok (p : SourceTree k F) (g : Env k C F) (h : soundE g) :
    Preserved (execStep p g) := by
  cases p with
  | cut _ _ _ w _ _ => exact ⟨⟨OK.ofCheck w,h⟩,h⟩
  | andT _ _ _ _ d _ => exact ⟨h.read d,(h.read d).sorted,h⟩
  | andF a b _ _ d _ _ =>
    have v : OK k [] (.conj a b) .fm := (h.read d).sorted
    cases v with
    | conj x y => exact ⟨⟨OK.conj x y,⟨x,h⟩,y,h⟩,h.read d⟩
  | fresh _ _ _ _ d _ _ => exact ⟨⟨(h.read d).sorted,h⟩,h.read d⟩
  | betaT _ _ _ _ d _ | betaF _ _ _ _ d _ =>
    exact ⟨⟨betaOpened (h.read d).sorted,h.read d⟩,h⟩
  | thin mp _ => exact h.pull mp
  | bot d => exact ⟨h.read d,(h.read d).sorted,trivial⟩
  | ident _ _ a b => exact ⟨h.read a,h.read b⟩
  | clashE _ d => exact ⟨h,h.read d⟩
  | impossible => exact ⟨h,trivial⟩
  | notT a _ d _ | notF a _ d _ =>
    have v : OK k [] (.neg a) .fm := (h.read d).sorted
    cases v with
    | neg x => exact ⟨⟨x,h.read d⟩,h⟩
  | allT s a _ _ d e _ =>
    have v : OK k [] (.all s a) .fm := (h.read d).sorted
    cases v with
    | all _ u => exact ⟨⟨opened u (.ofCheck e),h.read d⟩,h⟩

theorem arith_ok (d : ILine k F x y) (g : Env k C F) (j : LineK k C x y)
    (h : soundE g) (w : soundK j) : Preserved (arithStep d g j) := by
  cases d
  case hyp e => exact ⟨h.read e,(h.read e).sorted,w⟩
  case trans | add | mul => exact ⟨h,h,w⟩
  case sym | succ | inj => exact ⟨h,w⟩
  all_goals exact w

theorem return_ok (hk : 1 < k) (wf : typed k (bracket C))
    (d : ILine k C x y) (j : LineK k C x y) (h : soundK j) :
    Preserved (retLineStep d j) := by
  cases j
  case use => exact ⟨⟨line_ok hk wf d,trivial⟩,h⟩
  case refute => trivial
  case transL | addL | mulL => exact ⟨h.1,h.2⟩
  all_goals exact h

theorem emitP_ok (p : PCore k C a) (q : Read C r (neg a)) (h : soundV p.value) :
    Preserved (emitPosCore p q) := by
  cases p with
  | pair u v =>
    exact ⟨⟨soundV.lift u h.2.1 _,h.2.1.sorted,trivial⟩,
      soundV.lift v h.2.2 _,h.2.2.sorted,trivial⟩
  | @family s n a F l hf ha T g =>
    have v : OK k [] (.all s a) .fm := h.sorted
    cases v with
    | all t u => exact ⟨⟨opened u (.p t),trivial⟩,soundE.lift g h.2 _⟩
  | deny v => exact ⟨⟨h.2.sorted,trivial⟩,soundV.lift v h.2 _⟩
  | line => trivial

theorem emitN_ok (p : Read C r (pos a)) (q : NCore k C a) (h : soundV q.value) :
    Preserved (emitNegCore p q) := by
  cases q with
  | @split a b F l m T g =>
    have v : OK k [] (.conj a b) .fm := h.sorted
    cases v with
    | conj x y =>
      exact ⟨⟨x,trivial⟩,⟨y,trivial⟩,soundE.lift _ (soundE.lift g h.2 _) _⟩
  | request _ _ v => exact ⟨⟨h.2.sorted,trivial⟩,soundV.lift v h.2 _⟩
  | affirm v => exact ⟨soundV.lift v h.2 _,h.2.sorted,trivial⟩
  | takeLine => exact h.2
  | stop => trivial

theorem emitBPos_ok (p : Read C r (pos a)) (e : rootBeta a = some x)
    (q : Value k C (neg b)) (z : Zig rootBeta x b n)
    (u : OK k [] a .fm) (v : soundV q) :
    Preserved (exposeBetaT p e q z) := by
  unfold exposeBetaT
  obtain ⟨s,body,t,rfl,rfl⟩ := betaHead e
  exact ⟨⟨betaOpened u,trivial⟩,soundV.lift q v _⟩

theorem emitBNeg_ok (q : Read C r (neg b)) (e : rootBeta b = some y)
    (p : Value k C (pos a)) (z : Zig rootBeta a y n)
    (u : soundV p) (v : OK k [] b .fm) :
    Preserved (exposeBetaF q e p z) := by
  unfold exposeBetaF
  obtain ⟨s,body,t,rfl,rfl⟩ := betaHead e
  exact ⟨soundV.lift p u _,betaOpened v,trivial⟩


theorem principal_ok (p : PCore k C a) (q : NCore k C a) (u : soundV p.value)
    (v : soundV q.value) : Preserved (coreToCore p q) := by
  cases p <;> cases q
  · exact ⟨u.2.1,u.2.2,v.2⟩
  · exact ⟨v.2,u.2⟩
  · exact ⟨v.2,u.2⟩
  · exact v.2

theorem neutral_ok {i j : Nat} (p : Read C l (pos a)) (q : Read C r (neg b))
    (x : Path rootBeta a t i) (y : Path rootBeta b t j)
    (u : OK k [] a .fm) (v : OK k [] b .fm) :
    Preserved (neutralPaths (k:=k) p q x y) := by
  cases x with
  | nil =>
    cases y with
    | nil => trivial
    | cons => exact emitBNeg_ok _ _ _ _ ⟨u,trivial⟩ v
  | cons => exact emitBPos_ok _ _ _ _ u ⟨v,trivial⟩

theorem throughP_ok (p : PCore k C a) (q : Read C r (neg b))
    (z : Zig rootBeta a b n) (u : soundV p.value) (v : OK k [] b .fm) :
    Preserved (coreToNeutral p q z) := by
  unfold coreToNeutral
  obtain ⟨⟨_,path⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases path with
  | nil => exact emitP_ok p q u
  | cons e s => exact emitBNeg_ok q e _ _ u v

theorem throughN_ok (p : Read C l (pos a)) (q : NCore k C b)
    (z : Zig rootBeta a b n) (u : OK k [] a .fm) (v : soundV q.value) :
    Preserved (neutralToCore p q z) := by
  unfold neutralToCore
  obtain ⟨⟨_,path⟩,_⟩ := z.toRigid q.rigid
  cases path with
  | nil => exact emitN_ok p q v
  | cons e s => exact emitBPos_ok p e _ _ u v

theorem heads_ok (p : PHead k C a) (q : NHead k C b) (z : Zig rootBeta a b n)
    (u : soundV p.value) (v : soundV q.value) :
    Preserved (heads p q z) := by
  cases p with
  | neutral hp =>
    cases q with
    | neutral hn => exact neutral_ok hp hn z.valley.left z.valley.right u.sorted v.sorted
    | negOut => exact ⟨v.2,v.2.sorted,v.1,u⟩
    | core w => exact throughN_ok hp w z u.sorted v
  | suspend => exact ⟨⟨u.1,v⟩,u.2⟩
  | posOut => exact ⟨⟨u.2.sorted,u.1,v⟩,u.2⟩
  | specOut => exact ⟨u.2,u.2.sorted,u.1,v⟩
  | core pc =>
    cases q with
    | neutral hn => exact throughP_ok pc hn z u v.sorted
    | negOut => exact ⟨v.2,v.2.sorted,v.1,u⟩
    | core nc =>
      unfold heads
      have same := rigidEq z pc.rigid nc.rigid
      cases same
      exact principal_ok pc nc u v

def bare : {m : Signed} → Value k C m → Prop
  | .pos _, p => soundV (signedView p).head.value
  | .neg _, p => soundV (signedView p).head.value

theorem viewed {m : Signed} (p : Value k C m) (h : soundV p) :
    bare p :=
  match p with
  | .castP _ q | .castN _ q => viewed q h.2
  | @Value.neutral _ _ (.pos _) _ _ | @Value.neutral _ _ (.neg _) _ _
  | .suspend .. | .pair .. | .family .. | .line .. | .split .. | .affirm ..
  | .request .. | .takeLine .. | .stop | .deny .. | .negOut .. | .posOut .. | .specOut .. => h
termination_by structural p

theorem preserves (hk : 1 < k) (w : typed k (bracket C)) {c : Cmd k C} {u : Action k C}
    (d : Eager.Redex k C c u) (h : Legal c) : Preserved u := by
  cases d with
  | eta p q g _ => exact ⟨soundE.read h p,soundE.read h q⟩
  | ready =>
    cases c with
    | exec p g => exact exec_ok p g h
    | arith d g j => exact arith_ok d g j h.1 h.2
    | retLine d j => exact return_ok hk w d j h
    | play p q z =>
      exact heads_ok (signedView p).head (signedView q).head
        (appendZig (appendZig (signedView p).path z) (reverseZig (signedView q).path))
        (viewed p h.1) (viewed q h.2)

#print axioms principal_ok
#print axioms heads_ok
#print axioms preserves

end StockSponsor.Live.Display


/-!
**Search terms** · readback of explicit substitutions | ordered simultaneous
cut | polarity reversal | loan versus alias | seed identity on the nose

Residuating a signed value reverses its sign. A value carries its own
cut role, which need not equal the receiving slot's role. Closing a
frame proceeds from the tail with the entire ordered prefix in scope.
No command transition or normalization enters this construction.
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

def dual : Signed → Signed
  | .pos a => .neg a
  | .neg a => .pos a

structure Evidence (k : Nat) (C : Frame) (m : Signed) where
  role : Role
  ok : Sorted k m
  proof : SourceTree k (⟨role,dual m⟩::C)

def Evidence.feed (v : Evidence k C m) (p : SourceTree k (⟨r,m⟩::C)) : SourceTree k C :=
  match m with
  | .pos a => .cut a v.role r (OK.check v.ok) v.proof p
  | .neg a => .cut a r v.role (OK.check v.ok) p v.proof

def across (D : Frame) (mp : ThinMap C F) : ThinMap (D++C) F :=
  match D with
  | [] => mp
  | x::xs => Thin.front x (across xs mp)

def along (D : Frame) (mp : ThinMap C F) : ThinMap (D++C) (D++F) :=
  match D with
  | [] => mp
  | x::xs => .cons ⟨0,rfl⟩ (Thin.front x (along xs mp))

def Evidence.rehost (v : Evidence k C m) (mp : ThinMap D C) : Evidence k D m :=
  ⟨v.role,v.ok,.thin (along [_] mp) v.proof⟩

def Evidence.lift (v : Evidence k C m) (b : Row) : Evidence k (b::C) m :=
  v.rehost (Thin.front b (same C))

def meetId (p : Read C l (pos a)) (q : Read C r (neg a))
    (w : OK k [] a .fm) : SourceTree k C :=
  .thin (pick p q) (expandId l r w)

def offered (p : Read C r m) (w : Sorted k m) : Evidence k C m :=
  match m with
  | .pos _ => ⟨r,w,meetId (liftRead p _) ⟨0,rfl⟩ w⟩
  | .neg _ => ⟨r,w,meetId ⟨0,rfl⟩ (liftRead p _) w⟩

/-- The prefix can contain any outstanding cut operands or rule premises. -/
abbrev Plug (k : Nat) (C F : Frame) :=
  (D : Frame) → SourceTree k (D++F) → SourceTree k (D++C)

def empty : Plug k C [] :=
  fun D t => .thin (along D .nil) t

def bind (v : Evidence k C m) (g : Plug k C F) : Plug k C (⟨r,m⟩::F) :=
  fun D t =>
    let e : (D++[⟨r,m⟩])++F = D++⟨r,m⟩::F := by simp
    let a := g (D++[⟨r,m⟩]) (transport e.symm t)
    let b : SourceTree k (D++⟨r,m⟩::C) := transport (by simp) a
    let c : SourceTree k (⟨r,m⟩::(D++C)) := .thin (Thin.rotate _ D C) b
    (v.rehost (across D (same C))).feed c

/-- Preserve matching aliases as structural substitutions. The test checks
the role of the actual read in addition to its signed formula. -/
def alias (p : Read C r m) (g : Plug k C F) : Plug k C (⟨r,m⟩::F) :=
  fun D t =>
    let e : (D++[⟨r,m⟩])++F = D++⟨r,m⟩::F := by simp
    let a := g (D++[⟨r,m⟩]) (transport e.symm t)
    let b : SourceTree k (D++⟨r,m⟩::C) := transport (by simp) a
    .thin (along D (.cons p (same C))) b

def insert {row : Row} (v : Value k C row.sign) (d : Evidence k C row.sign)
    (g : Plug k C F) : Plug k C (row::F) := by
  rcases row with ⟨l,m⟩
  refine match v with
  | @Value.neutral _ _ _ r p =>
    if e : r = l then alias (e ▸ p) g else bind d g
  | _ => bind d g

def atSlot (i : Nat) : {m : Signed} → Value k C m → Bool
  | _, .neutral p => p.slot == i
  | _, _ => false

def straight {F : Frame} (g : Env k C F) (i : Nat) : Bool :=
  match g with
  | .nil => true
  | .cons v q => atSlot i v && straight q (i+1)
termination_by structural g

theorem slot_lift (v : Value k C m) (b : Row) (i : Nat) :
    atSlot (i+1) (v.lift b) = atSlot i v := by
  cases v <;> rfl

theorem straight_lift {F : Frame} (g : Env k C F) (i : Nat) (b : Row) :
    straight (g.lift b) (i+1) = straight g i := by
  cases g with
  | nil => rfl
  | cons v t =>
    rw [Env.lift,straight,straight,slot_lift,straight_lift t]
termination_by structural g

theorem straight_seed (C : Frame) : straight (k:=k) (Env.seed C) 0 = true := by
  induction C with
  | nil => rfl
  | cons row C ih =>
    rw [Env.seed,straight,straight_lift,ih]
    rfl

theorem slot_eq (i : Nat) (v u : Value k C m)
    (hv : atSlot i v = true) (hu : atSlot i u = true) : v = u := by
  cases v <;> try contradiction
  cases u <;> try contradiction
  rename_i r p l q
  have e : p.slot = q.slot := (eq_of_beq hv).trans (eq_of_beq hu).symm
  obtain ⟨j,h⟩ := p
  obtain ⟨s,t⟩ := q
  change j = s at e
  subst s
  have f : r = l := congrArg Row.role (Option.some.inj (h.symm.trans t))
  subst l
  rfl

theorem straight_eq {F : Frame} (g h : Env k C F) (i : Nat)
    (u : straight g i = true) (v : straight h i = true) : g = h := by
  cases g with
  | nil => cases h; rfl
  | cons x t =>
    cases h with
    | cons y s =>
      rw [straight,Bool.and_eq_true] at u v
      rw [slot_eq i x y u.1 v.1,straight_eq t s (i+1) u.2 v.2]
termination_by structural g

theorem seed_iff (g : Env k C C) : straight g 0 = true ↔ g = Env.seed C :=
  ⟨fun e => straight_eq g (Env.seed C) 0 e (straight_seed C),
    fun e => by rw [e]; exact straight_seed C⟩

/-- Only the literal ordered identity environment is a no-op.
An exchange between two equal-print occurrences fails this test. -/
def fast (g : Env k C F) (f : Plug k C F) : Plug k C F :=
  if e : F = C then
    if straight g 0 then fun D t => transport (congrArg (D++·) e) t else f
  else f

theorem fast_seed (g : Plug k C C) (D : Frame) (t : SourceTree k (D++C)) :
    fast (Env.seed C) g D t = t := by simp [fast,straight_seed,transport]

#print axioms bind
#print axioms seed_iff
#print axioms fast_seed

end StockSponsor.Live.Display
