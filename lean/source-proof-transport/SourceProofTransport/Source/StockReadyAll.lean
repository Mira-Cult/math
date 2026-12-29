import GuardedSequentEditor.Interaction.Math
import SourceProofTransport.Source.StockArithmeticTerminal
import GuardedSequentEditor.Draft.Identity
set_option autoImplicit false
set_option warningAsError true
namespace StockReadyMath

universe u
variable {α : Type u} {f : α → Option α}

open RichGentzen
#print axioms Zig.valley
#print axioms Zig.toRigid
#print axioms betaSeed


def ar0 : E := .eq .zero .zero
def ar1 : E := .ap (.abs 0 (.eq (.slot 0) (.slot 0))) .zero
def ar2 : E := .ap (.abs 0 ar1) .zero

def spikeThenReal : Zig rootBeta ar1 ar0 3 :=
  .back (y := ar2) rfl (.forth (y := ar1) rfl (.forth rfl (.nil _)))

example : spikeThenReal.valley.meet = ar0 := rfl
example : spikeThenReal.valley.l = 1 := rfl
example : spikeThenReal.valley.r = 0 := rfl
example : (spikeThenReal.toRigid rfl).val.1 = 1 := rfl

#print axioms betaKind

open StockIndexedCutTree
open RichGentzen.Signed

/-- Pure typed table; this Lean test does not assert a codec or a machine. -/
def Table (V : Signed → Type) (F : Frame) : Type :=
  ∀ (r : Role) (s : Signed), Read F r s → V s

def Table.push {V : Signed → Type} {F : Frame}
    (g : Table V F) (b : Row) (x : V b.sign) : Table V (b::F) :=
  fun r s h =>
    match e : h.slot with
    | 0 => by
      have eqRow : b = ⟨r,s⟩ := by simpa [e] using h.hit
      exact Eq.mp (congrArg (fun z : Row => V z.sign) eqRow) x
    | i+1 => by
      have hit : F[i]? = some ⟨r,s⟩ := by simpa [e] using h.hit
      exact g r s ⟨i,hit⟩

@[simp] theorem Table.push_top {V : Signed → Type} {F : Frame}
    (g : Table V F) (b : Row) (x : V b.sign) :
    g.push b x b.role b.sign ⟨0,rfl⟩ = x := by
  cases b; rfl

@[simp] theorem Table.push_old {V : Signed → Type} {F : Frame} {r : Role} {s : Signed}
    (g : Table V F) (b : Row) (x : V b.sign) (h : Read F r s) :
    g.push b x r s (liftRead h b) = g r s h := by
  cases h; rfl

/-- Just one exact Cut child placement using the actual indexed tree API. -/
def bindCut {V : Signed → Type} {k : Nat} {F : Frame} {A : E} {l r : Role}
    (g : Table V F)
    (L : Full.ITree k (⟨l,neg A⟩::F))
    (K : Full.ITree k (⟨r,pos A⟩::F))
    (delay : Full.ITree k (⟨l,neg A⟩::F) → Table V F → V (pos A)) :
    Full.ITree k (⟨r,pos A⟩::F) × Table V (⟨r,pos A⟩::F) :=
  ⟨K,g.push ⟨r,pos A⟩ (delay L g)⟩

theorem bindCut_right_fresh {V : Signed → Type} {k : Nat} {F : Frame} {A : E}
    {l r : Role} (g : Table V F) (L : Full.ITree k (⟨l,neg A⟩::F))
    (K : Full.ITree k (⟨r,pos A⟩::F))
    (delay : Full.ITree k (⟨l,neg A⟩::F) → Table V F → V (pos A)) :
    (bindCut g L K delay).2 r (pos A) ⟨0,rfl⟩ = delay L g :=
  g.push_top ⟨r,pos A⟩ (delay L g)

theorem bindCut_right_old {V : Signed → Type} {k : Nat} {F : Frame} {A : E}
    {l r u : Role} {s : Signed} (g : Table V F) (L : Full.ITree k (⟨l,neg A⟩::F))
    (K : Full.ITree k (⟨r,pos A⟩::F))
    (delay : Full.ITree k (⟨l,neg A⟩::F) → Table V F → V (pos A))
    (h : Read F u s) :
    (bindCut g L K delay).2 u s (liftRead h ⟨r,pos A⟩) = g u s h :=
  g.push_old ⟨r,pos A⟩ (delay L g) h

#print axioms Table.push_top
#print axioms Table.push_old
#print axioms bindCut_right_fresh
#print axioms bindCut_right_old

end StockReadyMath



set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace StockScopeReady
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame bracket Read ThinMap)
open StockIndexedCutTree.Full (ITree ILine)
open RichGentzen.Internal (paint paint_congr repaint room)

structure Binding (k : Nat) where
  sort : Nat
  key : Nat
  term : E
  typed : sort < k → OK k [] term (.obj sort)
  inert : ∀ (t : E) (d : Nat), E.plug t d term = term

def Binding.nominal (k s n m : Nat) : Binding k :=
  ⟨s,n,.p s m,OK.p,fun _ _ => rfl⟩

def Binding.actual {k s : Nat} (n : Nat) (t : E)
    (h : t.kind k [] = some (.obj s)) : Binding k :=
  let d := OK.ofCheck h
  ⟨s,n,t,fun _ => d,fun w j => d.plug_inert w j (Nat.zero_le _)⟩

abbrev Ren (k : Nat) := List (Binding k)

def lookup {k : Nat} (R : Ren k) (s n : Nat) : E :=
  match R with
  | [] => .p s n
  | b::tail => if (b.sort,b.key) = (s,n) then b.term else lookup tail s n

theorem lookup_inert {k : Nat} (R : Ren k) (s n : Nat) (t : E) (d : Nat) :
    E.plug t d (lookup R s n) = lookup R s n := by
  induction R with
  | nil => rfl
  | cons b _ ih =>
      by_cases e : (b.sort,b.key) = (s,n)
      · simpa [lookup,e] using b.inert t d
      · simpa [lookup,e] using ih

theorem lookup_typed {k : Nat} (R : Ren k) : Internal.Typed k (lookup R) := by
  intro s n h
  induction R with
  | nil => exact OK.p h
  | cons b _ ih =>
      by_cases e : (b.sort,b.key) = (s,n)
      · have p : b.sort = s := congrArg Prod.fst e
        rw [lookup,ite_eq_left e]
        simpa only [p] using b.typed (by simpa only [p] using h)
      · simpa [lookup,e] using ih

theorem paint_kind {k : Nat} (R : Ren k) {G : List Nat} {a : E} {t : Kind}
    (h : a.kind k G = some t) : (paint (lookup R) a).kind k G = some t :=
  (repaint (OK.ofCheck h) (lookup_typed R)).check

theorem paintPlug {k : Nat} (R : Ren k) (t a : E) (d : Nat) :
    paint (lookup R) (E.plug t d a) = E.plug (paint (lookup R) t) d (paint (lookup R) a) := by
  induction a generalizing d with
  | slot j => by_cases g : j=d <;> simp [E.plug,paint,g]
  | p s n => exact (lookup_inert R s n _ _).symm
  | zero | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => simp only [E.plug,paint,ih]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
      simp only [E.plug,paint,ih,jh]

def mapSign {k : Nat} (R : Ren k) : Signed → Signed
  | .pos a => .pos (paint (lookup R) a)
  | .neg a => .neg (paint (lookup R) a)

def mapRow {k : Nat} (R : Ren k) (q : Row) : Row := ⟨q.role,mapSign R q.sign⟩
def mapFrame {k : Nat} (R : Ren k) (F : Frame) : Frame := F.map (mapRow R)

theorem paint_unchanged {k : Nat} (b : Binding k) (R : Ren k) (a : E)
    (h : a.roof ≤ b.key) : paint (lookup (b::R)) a = paint (lookup R) a := by
  apply paint_congr
  intro s i hi
  have ne : (b.sort,b.key) ≠ (s,i) := by
    intro e
    have q : b.key = i := congrArg Prod.snd e
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h) q
  simp only [lookup,ite_eq_right ne]

theorem map_unchanged {k : Nat} (b : Binding k) (R : Ren k) (F : Frame)
    (h : bound (bracket F) ≤ b.key) : mapFrame (b::R) F = mapFrame R F := by
  induction F with
  | nil => rfl
  | cons row tail ih =>
      rcases row with ⟨r,sgn⟩
      cases sgn with
      | pos a | neg a =>
        have both : max a.roof (bound (bracket tail)) ≤ b.key := h
        have lh : a.roof ≤ b.key := Nat.le_trans (Nat.le_max_left _ _) both
        have rh : bound (bracket tail) ≤ b.key := Nat.le_trans (Nat.le_max_right _ _) both
        simp [mapFrame,mapRow,mapSign,paint_unchanged b R a lh,mapFrame] at *
        -- The induction hypothesis has exactly the same ordered tail.
        exact ih rh

def readMap {k : Nat} (R : Ren k) {F : Frame} {r : Role} {m : Signed}
    (h : Read F r m) : Read (mapFrame R F) r (mapSign R m) :=
  ⟨h.slot,by simp [mapFrame,h.hit,mapRow]⟩

def thinMap {k : Nat} (R : Ren k) {F D : Frame} (mp : ThinMap F D) :
    ThinMap (mapFrame R F) (mapFrame R D) :=
  match mp with
  | .nil => .nil
  | .cons h more => .cons (readMap R h) (thinMap R more)
termination_by structural mp

def lineMap {k : Nat} (R : Ren k) {F : Frame} {a b : E} (d : ILine k F a b) :
    ILine k (mapFrame R F) (paint (lookup R) a) (paint (lookup R) b) :=
  match d with
  | .hyp x y h => .hyp (paint (lookup R) x) (paint (lookup R) y) (readMap R h)
  | .refl x h => .refl (paint (lookup R) x) (paint_kind R h)
  | .sym q => .sym (lineMap R q)
  | .trans q p => .trans (lineMap R q) (lineMap R p)
  | .succ q => .succ (lineMap R q)
  | .add q p => .add (lineMap R q) (lineMap R p)
  | .mul q p => .mul (lineMap R q) (lineMap R p)
  | .inj x y q => .inj (paint (lookup R) x) (paint (lookup R) y) (lineMap R q)
  | .addZ x h => .addZ (paint (lookup R) x) (paint_kind R h)
  | .addS x y h j => .addS (paint (lookup R) x) (paint (lookup R) y) (paint_kind R h) (paint_kind R j)
  | .mulZ x h => .mulZ (paint (lookup R) x) (paint_kind R h)
  | .mulS x y h j => .mulS (paint (lookup R) x) (paint (lookup R) y) (paint_kind R h) (paint_kind R j)
termination_by structural d

theorem paintBorn {k : Nat} (R : Ren k) (b : Binding k) (a : E)
    (h : a.roof ≤ b.key) :
    paint (lookup (b::R)) (E.plug (.p b.sort b.key) 0 a) =
      E.plug b.term 0 (paint (lookup R) a) := by
  rw [paintPlug,paint_unchanged b R a h]
  simp [paint,lookup]

def transport {k : Nat} {C D : Frame} (h : C = D) (p : ITree k C) : ITree k D :=
  h ▸ p


def treeMap {k : Nat} (R : Ren k) {F : Frame} (p : ITree k F) :
    ITree k (mapFrame R F) :=
  match p with
  | .bot h => .bot (readMap R h)
  | .ident x y h j => .ident (paint (lookup R) x) (paint (lookup R) y) (readMap R h) (readMap R j)
  | .clashE d h => .clashE (lineMap R d) (readMap R h)
  | .impossible x d => .impossible (paint (lookup R) x) (lineMap R d)
  | .notT a b h q => .notT (paint (lookup R) a) b (readMap R h) (treeMap R q)
  | .notF a b h q => .notF (paint (lookup R) a) b (readMap R h) (treeMap R q)
  | .andT a b l m h q =>
      .andT (paint (lookup R) a) (paint (lookup R) b) l m (readMap R h) (treeMap R q)
  | .andF a b l m h q v =>
      .andF (paint (lookup R) a) (paint (lookup R) b) l m (readMap R h) (treeMap R q) (treeMap R v)
  | .allT s a t b r h q =>
      ITree.allT s (paint (lookup R) a) (paint (lookup R) t) b (readMap R r) (paint_kind R h)
        (transport (by
          change (⟨b, pos (paint (lookup R) (E.plug t 0 a))⟩ :: mapFrame R _) = _
          rw [paintPlug]) (treeMap R q))
  | @ITree.fresh _ C _ s a n b r h q =>
      let m := bound (bracket (mapFrame R C))
      let e := Binding.nominal k s n m
      let q' := treeMap (e::R) q
      let sub := transport (by
        have bodyRoof := room r.mem h
        have op := paintBorn R e a bodyRoof
        have frame := map_unchanged e R C h
        have expr : paint (lookup (e::R)) (E.plug (.p s n) 0 a) =
            E.plug (.p s m) 0 (paint (lookup R) a) := op
        change (⟨b, neg (paint (lookup (e::R)) (E.plug (.p s n) 0 a))⟩ :: mapFrame (e::R) C) = _
        rw [expr,frame]) q'
      ITree.fresh s (paint (lookup R) a) m b (readMap R r) (Nat.le_refl _) sub
  | .betaT s a t b r q =>
      ITree.betaT s (paint (lookup R) a) (paint (lookup R) t) b (readMap R r)
        (transport (by
          change (⟨b, pos (paint (lookup R) (E.plug t 0 a))⟩ :: mapFrame R _) = _
          rw [paintPlug]) (treeMap R q))
  | .betaF s a t b r q =>
      ITree.betaF s (paint (lookup R) a) (paint (lookup R) t) b (readMap R r)
        (transport (by
          change (⟨b, neg (paint (lookup R) (E.plug t 0 a))⟩ :: mapFrame R _) = _
          rw [paintPlug]) (treeMap R q))
  | .thin mp q => .thin (thinMap R mp) (treeMap R q)
  | .cut a l r h q v =>
      .cut (paint (lookup R) a) l r (paint_kind R h) (treeMap R q) (treeMap R v)
termination_by structural p

theorem paint_empty {k : Nat} (a : E) :
    paint (lookup ([] : Ren k)) a = a := Internal.paint_id a

theorem frame_empty {k : Nat} (F : Frame) : mapFrame ([] : Ren k) F = F := by
  induction F with
  | nil => rfl
  | cons r F ih =>
    cases r with
    | mk role m =>
      cases m <;> simp [mapFrame,mapRow,mapSign,paint_empty] at *
      all_goals exact ih

def specialize {k s n : Nat} {a t : E} {F : Frame} {r : Role}
    (p : ITree k (⟨r,neg (E.plug (.p s n) 0 a)⟩ :: F))
    (f : bound (bracket F) ≤ n) (g : a.roof ≤ n) (h : t.kind k [] = some (.obj s)) :
    ITree k (⟨r,neg (E.plug t 0 a)⟩ :: F) := by
  let e := Binding.actual n t h
  apply transport _ (treeMap [e] p)
  have op := paintBorn [] e a g
  have fr := (map_unchanged e [] F f).trans (frame_empty F)
  change (⟨r,neg (paint (lookup [e]) (E.plug (.p s n) 0 a))⟩ :: mapFrame [e] F) = _
  have expr : paint (lookup [e]) (E.plug (.p s n) 0 a) = E.plug t 0 a :=
    op.trans (by rw [paint_empty]; rfl)
  rw [expr,fr]


def rebase {k s n : Nat} {a : E} {F : Frame} {r : Role}
    (p : ITree k (⟨r,neg (E.plug (.p s n) 0 a)⟩ :: F))
    (f : bound (bracket F) ≤ n) (g : a.roof ≤ n) (m : Nat) :
    ITree k (⟨r,neg (E.plug (.p s m) 0 a)⟩ :: F) := by
  let e := Binding.nominal k s n m
  apply transport _ (treeMap [e] p)
  have op := paintBorn [] e a g
  have fr := (map_unchanged e [] F f).trans (frame_empty F)
  change (⟨r,neg (paint (lookup [e]) (E.plug (.p s n) 0 a))⟩ :: mapFrame [e] F) = _
  have expr : paint (lookup [e]) (E.plug (.p s n) 0 a) = E.plug (.p s m) 0 a :=
    op.trans (by rw [paint_empty]; rfl)
  rw [expr,fr]

#print axioms treeMap
#print axioms specialize
end StockScopeReady


namespace StockReadyAll
open StockReadyMath (Zig Path rootBeta betaSeed)
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)


-- The supported use site is an unchanged literal source subtree.
mutual
inductive Value (k : Nat) (C : Frame) : Signed → Type where
  | neutral {m : Signed} {r : Role} : Read C r m → Value k C m
  | suspend {A : E} {f : Frame} {r : Role} :
      StockIndexedCutTree.Full.ITree k (⟨r,neg A⟩ :: f) → Env k C f → Value k C (pos A)
  | pair {a b : E} : Value k C (pos a) → Value k C (pos b) →
      Value k C (pos (.conj a b))
  | split {a b : E} {f : Frame} {l r : Role} :
      StockIndexedCutTree.Full.ITree k (⟨l,pos a⟩ :: ⟨r,pos b⟩ :: f) → Env k C f →
      Value k C (neg (.conj a b))
  | family {s n : Nat} {a : E} {f : Frame} {r : Role} :
      bound (bracket f) ≤ n → a.roof ≤ n →
      StockIndexedCutTree.Full.ITree k (⟨r,neg (E.plug (.p s n) 0 a)⟩ :: f) →
      Env k C f → Value k C (pos (.all s a))
  | deny {a : E} : Value k C (neg a) → Value k C (pos (.neg a))
  | affirm {a : E} : Value k C (pos a) → Value k C (neg (.neg a))
  | negOut {a : E} : Value k C (pos (.neg a)) → Value k C (neg a)
  | posOut {a : E} : Value k C (neg (.neg a)) → Value k C (pos a)
  | specOut {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Value k C (pos (.all s a)) →
      Value k C (pos (E.plug t 0 a))
  | request {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Value k C (neg (E.plug t 0 a)) →
      Value k C (neg (.all s a))
  | line {x y : E} : ILine k C x y → Value k C (pos (.eq x y))
  | takeLine {x y : E} : LineK k C x y → Value k C (neg (.eq x y))
  | stop : Value k C (neg .bot)
  | castP {x y : E} {n : Nat} :
      Zig rootBeta x y n → Value k C (pos x) → Value k C (pos y)
  | castN {x y : E} {n : Nat} :
      Zig rootBeta x y n → Value k C (neg x) → Value k C (neg y)

inductive Env (k : Nat) (C : Frame) : Frame → Type where
  | nil : Env k C []
  | cons {f : Frame} {r : Row} :
      Value k C r.sign → Env k C f → Env k C (r :: f)

inductive LineK (k : Nat) (C : Frame) : E → E → Type where
  | use {x y : E} : Value k C (neg (.eq x y)) → LineK k C x y
  | refute (x : E) : LineK k C (.succ x) .zero
  | sym {x y : E} : LineK k C y x → LineK k C x y
  | succ {x y : E} : LineK k C (.succ x) (.succ y) → LineK k C x y
  | inj {x y : E} : LineK k C x y → LineK k C (.succ x) (.succ y)
  | transL {x y z : E} {F : Frame} :
      ILine k F y z → Env k C F → LineK k C x z → LineK k C x y
  | transR {x y z : E} : ILine k C x y → LineK k C x z → LineK k C y z
  | addL {x y u v : E} {F : Frame} :
      ILine k F u v → Env k C F → LineK k C (.add x u) (.add y v) → LineK k C x y
  | addR {x y u v : E} :
      ILine k C x y → LineK k C (.add x u) (.add y v) → LineK k C u v
  | mulL {x y u v : E} {F : Frame} :
      ILine k F u v → Env k C F → LineK k C (.mul x u) (.mul y v) → LineK k C x y
  | mulR {x y u v : E} :
      ILine k C x y → LineK k C (.mul x u) (.mul y v) → LineK k C u v
end

def Env.read {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env k C F) (h : Read F r m) : Value k C m :=
  match g with
  | .nil => by cases h; simp_all
  | @Env.cons _ _ f b v rest =>
      match e : h.slot with
      | 0 => by
          have q : b = ⟨r,m⟩ := by simpa [e] using h.hit
          exact Eq.mp (congrArg (fun z : Row => Value k C z.sign) q) v
      | i+1 =>
          rest.read ⟨i,by simpa [e] using h.hit⟩
termination_by structural g

mutual
def Value.lift {k : Nat} {C : Frame} {m : Signed}
    (v : Value k C m) (b : Row) : Value k (b::C) m :=
  match v with
  | .neutral r => .neutral (StockReadyMath.liftRead r b)
  | .suspend T g => .suspend T (g.lift b)
  | .pair a d => .pair (a.lift b) (d.lift b)
  | .split T g => .split T (g.lift b)
  | .family h j T g => .family h j T (g.lift b)
  | .deny p => .deny (p.lift b)
  | .affirm p => .affirm (p.lift b)
  | .negOut p => .negOut (p.lift b)
  | .posOut p => .posOut (p.lift b)
  | .specOut t h p => .specOut t h (p.lift b)
  | .request t h p => .request t h (p.lift b)
  | .line e => .line (lineLift e b)
  | .takeLine cont => .takeLine (cont.lift b)
  | .stop => .stop
  | .castP q p => .castP q (p.lift b)
  | .castN q p => .castN q (p.lift b)
termination_by structural v

def Env.lift {k : Nat} {C F : Frame} (g : Env k C F) (b : Row) : Env k (b::C) F :=
  match g with
  | .nil => .nil
  | .cons a rest => .cons (a.lift b) (rest.lift b)
termination_by structural g

def LineK.lift {k : Nat} {C : Frame} {x y : E} (j : LineK k C x y) (b : Row) :
    LineK k (b::C) x y :=
  match j with
  | .use p => .use (p.lift b)
  | .refute x => .refute x
  | .sym q => .sym (q.lift b)
  | .succ q => .succ (q.lift b)
  | .inj q => .inj (q.lift b)
  | .transL d g q => .transL d (g.lift b) (q.lift b)
  | .transR d q => .transR (lineLift d b) (q.lift b)
  | .addL d g q => .addL d (g.lift b) (q.lift b)
  | .addR d q => .addR (lineLift d b) (q.lift b)
  | .mulL d g q => .mulL d (g.lift b) (q.lift b)
  | .mulR d q => .mulR (lineLift d b) (q.lift b)
termination_by structural j
end

theorem Env.read_new {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env k C F) (v : Value k C m) :
    (Env.cons (r := ⟨r,m⟩) v g).read (r := r) (m := m) ⟨0,rfl⟩ = v := rfl

theorem Env.read_old {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env k C F) (b : Row) (v : Value k C b.sign) (h : Read F r m) :
    (Env.cons v g).read (StockReadyMath.liftRead h b) = g.read h := by
  cases h; rfl



inductive PCore (k : Nat) (C : Frame) : E → Type where
  | pair {a b : E} : Value k C (pos a) → Value k C (pos b) → PCore k C (.conj a b)
  | family {s n : Nat} {a : E} {f : Frame} {r : Role} :
      bound (bracket f) ≤ n → a.roof ≤ n →
      StockIndexedCutTree.Full.ITree k (⟨r,neg (E.plug (.p s n) 0 a)⟩ :: f) →
      Env k C f → PCore k C (.all s a)
  | deny {a : E} : Value k C (neg a) → PCore k C (.neg a)
  | line {x y : E} : ILine k C x y → PCore k C (.eq x y)

inductive NCore (k : Nat) (C : Frame) : E → Type where
  | split {a b : E} {f : Frame} {l r : Role} :
      StockIndexedCutTree.Full.ITree k (⟨l,pos a⟩ :: ⟨r,pos b⟩ :: f) →
      Env k C f → NCore k C (.conj a b)
  | request {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Value k C (neg (E.plug t 0 a)) → NCore k C (.all s a)
  | affirm {a : E} : Value k C (pos a) → NCore k C (.neg a)
  | takeLine {x y : E} : LineK k C x y → NCore k C (.eq x y)
  | stop : NCore k C .bot

def PCore.value {k : Nat} {C : Frame} {a : E} : PCore k C a → Value k C (pos a)
  | .pair u v => .pair u v
  | .family h j p g => .family h j p g
  | .deny q => .deny q
  | .line d => .line d

def NCore.value {k : Nat} {C : Frame} {a : E} : NCore k C a → Value k C (neg a)
  | .split K g => .split K g
  | .request t h q => .request t h q
  | .affirm q => .affirm q
  | .takeLine q => .takeLine q
  | .stop => .stop

theorem PCore.rigid {k : Nat} {C : Frame} {a : E} (p : PCore k C a) : rootBeta a = none := by
  cases p <;> rfl

theorem NCore.rigid {k : Nat} {C : Frame} {a : E} (p : NCore k C a) : rootBeta a = none := by
  cases p <;> rfl

inductive PHead (k : Nat) (C : Frame) : E → Type where
  | neutral {A : E} {r : Role} : Read C r (pos A) → PHead k C A
  | suspend {A : E} {f : Frame} {r : Role} :
      StockIndexedCutTree.Full.ITree k (⟨r,neg A⟩ :: f) → Env k C f → PHead k C A
  | posOut {a : E} : Value k C (neg (.neg a)) → PHead k C a
  | specOut {s : Nat} {a : E} (t : E) :
      t.kind k [] = some (.obj s) → Value k C (pos (.all s a)) → PHead k C (E.plug t 0 a)
  | core {a : E} : PCore k C a → PHead k C a

inductive NHead (k : Nat) (C : Frame) : E → Type where
  | neutral {A : E} {r : Role} : Read C r (neg A) → NHead k C A
  | negOut {a : E} : Value k C (pos (.neg a)) → NHead k C a
  | core {a : E} : NCore k C a → NHead k C a

def PHead.value {k : Nat} {C : Frame} {a : E} : PHead k C a → Value k C (pos a)
  | .neutral h => .neutral h
  | .suspend L g => .suspend L g
  | .posOut q => .posOut q
  | .specOut t h q => .specOut t h q
  | .core q => q.value

def NHead.value {k : Nat} {C : Frame} {a : E} : NHead k C a → Value k C (neg a)
  | .neutral h => .neutral h
  | .negOut q => .negOut q
  | .core q => q.value

structure View (H : E → Type) (A : E) where
  base : E
  n : Nat
  path : Zig rootBeta base A n
  head : H base

def ViewOf (k : Nat) (C : Frame) : Signed → Type
  | .pos a => View (PHead k C) a
  | .neg a => View (NHead k C) a

def signedView {k : Nat} {C : Frame} {m : Signed} (p : Value k C m) : ViewOf k C m :=
  match p with
  | @Value.neutral _ _ (.pos _) _ e => ⟨_,0,.nil _,.neutral e⟩
  | @Value.neutral _ _ (.neg _) _ e => ⟨_,0,.nil _,.neutral e⟩
  | .suspend L g => ⟨_,0,.nil _,.suspend L g⟩
  | .posOut q => ⟨_,0,.nil _,.posOut q⟩
  | .specOut t h q => ⟨_,0,.nil _,.specOut t h q⟩
  | .negOut q => ⟨_,0,.nil _,.negOut q⟩
  | .pair u v => ⟨_,0,.nil _,.core (.pair u v)⟩
  | .family h j F g => ⟨_,0,.nil _,.core (.family h j F g)⟩
  | .deny q => ⟨_,0,.nil _,.core (.deny q)⟩
  | .line d => ⟨_,0,.nil _,.core (.line d)⟩
  | .split L g => ⟨_,0,.nil _,.core (.split L g)⟩
  | .request t h q => ⟨_,0,.nil _,.core (.request t h q)⟩
  | .affirm q => ⟨_,0,.nil _,.core (.affirm q)⟩
  | .takeLine d => ⟨_,0,.nil _,.core (.takeLine d)⟩
  | .stop => ⟨_,0,.nil _,.core .stop⟩
  | .castP z v =>
      let d := signedView v
      ⟨d.base,_,appendZig d.path z,d.head⟩
  | .castN z v =>
      let d := signedView v
      ⟨d.base,_,appendZig d.path z,d.head⟩
termination_by structural p








abbrev SourceTree := StockIndexedCutTree.Full.ITree

inductive Cmd (k : Nat) (C : Frame) : Type where
  | exec {F : Frame} : SourceTree k F → Env k C F → Cmd k C
  | play {a b : E} {n : Nat} :
      Value k C (pos a) → Value k C (neg b) → Zig rootBeta a b n → Cmd k C
  | arith {F : Frame} {x y : E} : ILine k F x y → Env k C F → LineK k C x y → Cmd k C
  | retLine {x y : E} : ILine k C x y → LineK k C x y → Cmd k C

inductive Action (k : Nat) (C : Frame) : Type where
  | go : Cmd k C → Action k C
  | andT {r : Role} (a b : E) (x y : Role) : Read C r (pos (.conj a b)) →
      Cmd k (⟨x,pos a⟩ :: ⟨y,pos b⟩ :: C) → Action k C
  | andF {r : Role} (a b : E) (x y : Role) : Read C r (neg (.conj a b)) →
      Cmd k (⟨x,neg a⟩ :: C) → Cmd k (⟨y,neg b⟩ :: C) → Action k C
  | fresh {r : Role} (s : Nat) (a : E) (n : Nat) (x : Role) :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      Cmd k (⟨x,neg (E.plug (.p s n) 0 a)⟩ :: C) → Action k C
  | betaT {r : Role} (s : Nat) (a t : E) (x : Role) :
      Read C r (pos (.ap (.abs s a) t)) →
      Cmd k (⟨x,pos (E.plug t 0 a)⟩ :: C) → Action k C
  | betaF {r : Role} (s : Nat) (a t : E) (x : Role) :
      Read C r (neg (.ap (.abs s a) t)) →
      Cmd k (⟨x,neg (E.plug t 0 a)⟩ :: C) → Action k C
  | notT {r : Role} (a : E) (x : Role) : Read C r (pos (.neg a)) →
      Cmd k (⟨x,neg a⟩ :: C) → Action k C
  | notF {r : Role} (a : E) (x : Role) : Read C r (neg (.neg a)) →
      Cmd k (⟨x,pos a⟩ :: C) → Action k C
  | allT {r : Role} (s : Nat) (a t : E) (x : Role) : Read C r (pos (.all s a)) →
      t.kind k [] = some (.obj s) →
      Cmd k (⟨x,pos (E.plug t 0 a)⟩ :: C) → Action k C
  | done (t : Tree) : t.check k (bracket C) = true → Action k C
  | identity {r l : Role} {a : E} : Read C r (pos a) → Read C l (neg a) → Action k C

def Action.kind {k : Nat} {C : Frame} : Action k C → Nat
  | .go _ => 0
  | .andT .. => 1
  | .andF .. => 2
  | .fresh .. => 3
  | .betaT .. => 4
  | .betaF .. => 5
  | .notT .. => 6
  | .notF .. => 7
  | .allT .. => 8
  | .done .. => 9
  | .identity .. => 10

-- After a checked positive first edge, keep only the residual path and lift the exact other port.
def exposeBetaT {k : Nat} {C : Frame} {r : Role} {a x b : E} {n : Nat}
    (hp : Read C r (pos a)) (edge : rootBeta a = some x)
    (q : Value k C (neg b)) (rest : Zig rootBeta x b n) : Action k C := by
  obtain ⟨s,body,t,h0,h1⟩ := betaHead edge
  cases h0
  cases h1
  let l := newRole C r 0
  exact .betaT s body t l hp
    (.play (.neutral ⟨0,rfl⟩) (q.lift ⟨l,pos (E.plug t 0 body)⟩) rest)

def exposeBetaF {k : Nat} {C : Frame} {r : Role} {a b y : E} {n : Nat}
    (hn : Read C r (neg b)) (edge : rootBeta b = some y)
    (p : Value k C (pos a)) (rest : Zig rootBeta a y n) : Action k C := by
  obtain ⟨s,body,t,h0,h1⟩ := betaHead edge
  cases h0
  cases h1
  let l := newRole C r 0
  exact .betaF s body t l hn
    (.play (p.lift ⟨l,neg (E.plug t 0 body)⟩) (.neutral ⟨0,rfl⟩) rest)

def Env.pull {k : Nat} {C F D : Frame} (g : Env k C F) (map : ThinMap F D) :
    Env k C D :=
  match map with
  | .nil => .nil
  | .cons h t => .cons (g.read h) (g.pull t)
termination_by structural map

def Env.seed {k : Nat} (C : Frame) : Env k C C :=
  match C with
  | [] => .nil
  | x::xs => .cons (.neutral ⟨0,rfl⟩) ((Env.seed xs).lift x)

def kickoff {k : Nat} {F : Frame} (p : SourceTree k F) : Cmd k F := .exec p (Env.seed F)

def execStep {k : Nat} {C F : Frame} (p : SourceTree k F) (g : Env k C F) :
    Action k C :=
  match p with
  | .cut _ _ _ _ L R => .go (.exec R (.cons (.suspend L g) g))
  | .andT a b _ _ h K => .go (.play (g.read h) (.split K g) (.nil (E.conj a b)))
  | .andF a b _ _ h L R =>
      .go (.play (.pair (.suspend L g) (.suspend R g)) (g.read h) (.nil (E.conj a b)))
  | .fresh s a _ _ h fresh K =>
      .go (.play (.family fresh (RichGentzen.Internal.room h.mem fresh) K g) (g.read h) (.nil (E.all s a)))
  | .betaT _ _ _ _ h K => .go (.exec K (.cons (.castP (betaSeed) (g.read h)) g))
  | .betaF _ _ _ _ h K => .go (.exec K (.cons (.castN (betaSeed) (g.read h)) g))
  | .thin mp K => .go (.exec K (g.pull mp))
  | .bot h => .go (.play (g.read h) .stop (.nil E.bot))
  | .ident x y a b => .go (.play (g.read a) (g.read b) (.nil (E.ap x y)))
  | .clashE d h => .go (.arith d g (.use (g.read h)))
  | .impossible x d => .go (.arith d g (.refute x))
  | .notT _ _ h K => .go (.exec K (.cons (.negOut (g.read h)) g))
  | .notF _ _ h K => .go (.exec K (.cons (.posOut (g.read h)) g))
  | .allT _ _ t _ h w K => .go (.exec K (.cons (.specOut t w (g.read h)) g))

def arithStep {k : Nat} {C F : Frame} {x y : E}
    (d : ILine k F x y) (g : Env k C F) (j : LineK k C x y) : Action k C :=
  match d with
  | .hyp x y h => .go (.play (g.read h) (.takeLine j) (.nil (E.eq x y)))
  | .refl x h => .go (.retLine (.refl x h) j)
  | .sym v => .go (.arith v g (.sym j))
  | .trans p q => .go (.arith p g (.transL q g j))
  | .succ v => .go (.arith v g (.succ j))
  | .add p q => .go (.arith p g (.addL q g j))
  | .mul p q => .go (.arith p g (.mulL q g j))
  | .inj _ _ p => .go (.arith p g (.inj j))
  | .addZ x h => .go (.retLine (.addZ x h) j)
  | .addS x y h v => .go (.retLine (.addS x y h v) j)
  | .mulZ x h => .go (.retLine (.mulZ x h) j)
  | .mulS x y h v => .go (.retLine (.mulS x y h v) j)

def retLineStep {k : Nat} {C : Frame} {x y : E}
    (d : ILine k C x y) (j : LineK k C x y) : Action k C :=
  match j with
  | .use q => .go (.play (.line d) q (.nil (E.eq x y)))
  | .refute t => .done (.impossible t d.erase) (by simp [Tree.check,d.erase_check])
  | .sym z => .go (.retLine (.sym d) z)
  | .succ z => .go (.retLine (.succ d) z)
  | .inj z => .go (.retLine (.inj _ _ d) z)
  | .transL p g z => .go (.arith p g (.transR d z))
  | .transR p z => .go (.retLine (.trans p d) z)
  | .addL p g z => .go (.arith p g (.addR d z))
  | .addR p z => .go (.retLine (.add p d) z)
  | .mulL p g z => .go (.arith p g (.mulR d z))
  | .mulR p z => .go (.retLine (.mul p d) z)


def emitPosCore {k : Nat} {C : Frame} {r : Role} {A : E}
    (p : PCore k C A) (h : Read C r (neg A)) : Action k C := by
  cases p with
  | @pair a b u v =>
      let l := newRole C r 0
      let m := newRole C r 1
      exact .andF a b l m h
        (.play (u.lift ⟨l,neg a⟩) (.neutral ⟨0,rfl⟩) (.nil a))
        (.play (v.lift ⟨m,neg b⟩) (.neutral ⟨0,rfl⟩) (.nil b))
  | @family s old a F r' hf ha T g =>
      let m := bound (bracket C)
      let l := newRole C r 0
      let row : Row := ⟨l,neg (E.plug (.p s m) 0 a)⟩
      exact .fresh s a m l h (Nat.le_refl _)
        (.exec (StockScopeReady.rebase T hf ha m) (.cons (.neutral ⟨0,rfl⟩) (g.lift row)))
  | @deny a q =>
      let x := newRole C r 0
      let row : Row := ⟨x,pos a⟩
      exact .notF a x h (.play (.neutral ⟨0,rfl⟩) (q.lift row) (.nil a))
  | line d =>
      exact .done (.clashE d.erase) (by simp only [Tree.check,d.erase_check,d.erase_ends,h.mem,decide_true,Bool.true_and])

def emitNegCore {k : Nat} {C : Frame} {r : Role} {A : E}
    (h : Read C r (pos A)) (q : NCore k C A) : Action k C := by
  cases q with
  | @split a b F l m T g =>
      let x := newRole C r 0
      let y := newRole C r 1
      let p : Row := ⟨x,pos a⟩
      let q : Row := ⟨y,pos b⟩
      exact .andT a b x y h
        (.exec T (.cons (.neutral ⟨0,rfl⟩) (.cons (.neutral ⟨1,rfl⟩) ((g.lift q).lift p))))
  | @request s a t ht w =>
      let x := newRole C r 0
      let row : Row := ⟨x,pos (E.plug t 0 a)⟩
      exact .allT s a t x h ht (.play (.neutral ⟨0,rfl⟩) (w.lift row) (.nil (E.plug t 0 a)))
  | @affirm a w =>
      let x := newRole C r 0
      let row : Row := ⟨x,neg a⟩
      exact .notT a x h (.play (w.lift row) (.neutral ⟨0,rfl⟩) (.nil a))
  | @takeLine a b j => exact .go (.retLine (.hyp a b h) j)
  | stop => exact .done .bot (decide_eq_true h.mem)

def coreToNeutral {k : Nat} {C : Frame} {r : Role} {A B : E} {n : Nat}
    (p : PCore k C A) (h : Read C r (neg B)) (z : Zig rootBeta A B n) : Action k C := by
  obtain ⟨⟨_,walk⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil _ => exact emitPosCore p h
  | cons e q => exact exposeBetaF h e p.value (reverseZig (pathZig q))

def neutralToCore {k : Nat} {C : Frame} {r : Role} {A B : E} {n : Nat}
    (h : Read C r (pos A)) (q : NCore k C B) (z : Zig rootBeta A B n) : Action k C := by
  obtain ⟨⟨_,walk⟩,_⟩ := z.toRigid q.rigid
  cases walk with
  | nil _ => exact emitNegCore h q
  | cons e s => exact exposeBetaT h e q.value (pathZig s)

def coreToCore {k : Nat} {C : Frame} {A : E}
    (p : PCore k C A) (q : NCore k C A) : Action k C := by
  cases p with
  | pair u v =>
      cases q with
      | split K g => exact .go (.exec K (.cons u (.cons v g)))
  | family hf ha T g =>
      cases q with
      | request t ht q => exact .go (.exec (StockScopeReady.specialize T hf ha ht) (.cons q g))
  | deny n =>
      cases q with
      | affirm p => exact .go (.play p n (.nil _))
  | line d =>
      cases q with
      | takeLine j => exact .go (.retLine d j)

def neutralPaths {k : Nat} {C : Frame} {r l : Role} {a b meet : E} {n m : Nat}
    (hp : Read C r (pos a)) (hn : Read C l (neg b))
    (p : Path rootBeta a meet n) (q : Path rootBeta b meet m) : Action k C := by
  cases p with
  | nil _ =>
      cases q with
      | nil _ => exact .identity hp hn
      | cons e s => exact exposeBetaF hn e (.neutral hp) (reverseZig (pathZig s))
  | cons e s => exact exposeBetaT hp e (.neutral hn) (appendZig (pathZig s) (reverseZig (pathZig q)))

def runNegativeOut {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (p : Value k C (pos A)) (w : Value k C (pos (.neg B)))
    (z : Zig rootBeta A B n) : Action k C :=
  .go (.play w (.affirm (.castP z p)) (.nil (E.neg B)))

def heads {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (p : PHead k C A) (q : NHead k C B) (z : Zig rootBeta A B n) : Action k C := by
  cases p with
  | neutral hp =>
      cases q with
      | neutral hn =>
          let w := z.valley
          exact neutralPaths hp hn w.left w.right
      | negOut w => exact runNegativeOut (.neutral hp) w z
      | core w => exact neutralToCore hp w z
  | suspend L g =>
      exact .go (.exec L (.cons (.castN (reverseZig z) q.value) g))
  | posOut w =>
      exact .go (.play (.deny (.castN (reverseZig z) q.value)) w (.nil _))
  | @specOut s a t ht w =>
      exact .go (.play w (.request t ht (.castN (reverseZig z) q.value)) (.nil (E.all s a)))
  | core w =>
      cases q with
      | neutral hn => exact coreToNeutral w hn z
      | negOut q => exact runNegativeOut w.value q z
      | core q =>
          have h := rigidEq z w.rigid q.rigid
          exact coreToCore w (h.symm ▸ q)

def playStep {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (p : Value k C (pos A)) (q : Value k C (neg B)) (z : Zig rootBeta A B n) : Action k C :=
  let l := signedView p
  let r := signedView q
  heads l.head r.head (appendZig (appendZig l.path z) (reverseZig r.path))

def step {k : Nat} {C : Frame} : Cmd k C → Action k C
  | .exec p g => execStep p g
  | .play p q z => playStep p q z
  | .arith d g j => arithStep d g j
  | .retLine d j => retLineStep d j


/-- Raw boundary packet: only neutrals require inspecting a current output slot.
The other constructor contains previously checked first-order evidence, not an oracle. -/
inductive CellInput (k : Nat) (C : Frame) where
  | port (row : Row) (slot : Nat)
  | held (row : Row) (value : Value k C row.sign)

def CellInput.header {k : Nat} {C : Frame} : CellInput k C → Row
  | .port row _ | .held row _ => row

def CellInput.check {k : Nat} {C : Frame} (x : CellInput k C) :
    Option (Value k C x.header.sign) :=
  match x with
  | .port row i => (readAt C row.role row.sign i).map Value.neutral
  | .held _ v => some v

theorem checkPort_iff {k : Nat} {C : Frame} (row : Row) (i : Nat) :
    ((CellInput.port (k := k) (C := C) row i).check).isSome = true ↔ C[i]? = some row := by
  cases row
  simp [CellInput.header,CellInput.check]

def checkVector {k : Nat} {C : Frame} (F : Frame) (xs : List (CellInput k C)) :
    Option (Env k C F) :=
  match F,xs with
  | [],[] => some .nil
  | b::rest, x::tail =>
      if h : x.header = b then
        do
          let v ← x.check
          let g ← checkVector rest tail
          pure (.cons (h ▸ v) g)
      else none
  | _,_ => none
termination_by structural F

def readyExec {k : Nat} {C F : Frame} (p : SourceTree k F) (xs : List (CellInput k C)) :
    Option (Cmd k C) :=
  (checkVector F xs).map (Cmd.exec p)

structure EdgeInput where
  backwards : Bool
  target : E
  deriving Repr

def checkZig (a : E) (word : List EdgeInput) : Option (Σ b : E, Zig rootBeta a b word.length) :=
  match word with
  | [] => some ⟨a,.nil a⟩
  | e::es =>
      if e.backwards then
        if h : rootBeta e.target = some a then
          (checkZig e.target es).map (fun v => ⟨v.1,.back h v.2⟩)
        else none
      else
        if h : rootBeta a = some e.target then
          (checkZig e.target es).map (fun v => ⟨v.1,.forth h v.2⟩)
        else none
termination_by structural word

def readyPlay {k : Nat} {C : Frame} (p n : CellInput k C) (word : List EdgeInput) :
    Option (Cmd k C) := do
  let u ← p.check
  let v ← n.check
  match hp : p.header.sign, hn : n.header.sign with
  | .pos a, .neg b =>
      let z ← checkZig a word
      if h : z.1 = b then
        some (.play (hp ▸ u) (hn ▸ v) (h ▸ z.2))
      else none
  | _,_ => none

-- Local shell correctness only. No premise is inferred from eventual successful output.
def Action.Sound {k : Nat} {C : Frame} : Action k C → Prop
  | .andT a b x y _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,pos a⟩ :: ⟨y,pos b⟩ :: C)) = true →
        (Tree.andT a b p).check k (bracket C) = true
  | .andF a b x y _ _ _ =>
      ∀ p q : Tree,
        p.check k (bracket (⟨x,neg a⟩ :: C)) = true →
        q.check k (bracket (⟨y,neg b⟩ :: C)) = true →
        (Tree.andF a b p q).check k (bracket C) = true
  | .fresh s a n x _ _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,neg (E.plug (.p s n) 0 a)⟩ :: C)) = true →
        (Tree.fresh s a n p).check k (bracket C) = true
  | .betaT s a t x _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,pos (E.plug t 0 a)⟩ :: C)) = true →
        (Tree.betaT s a t p).check k (bracket C) = true
  | .betaF s a t x _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,neg (E.plug t 0 a)⟩ :: C)) = true →
        (Tree.betaF s a t p).check k (bracket C) = true
  | .notT a x _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,neg a⟩ :: C)) = true →
        (Tree.notT a p).check k (bracket C) = true
  | .notF a x _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,pos a⟩ :: C)) = true →
        (Tree.notF a p).check k (bracket C) = true
  | .allT s a t x _ _ _ =>
      ∀ p : Tree, p.check k (bracket (⟨x,pos (E.plug t 0 a)⟩ :: C)) = true →
        (Tree.allT s a t p).check k (bracket C) = true
  | .done t _ => t.check k (bracket C) = true
  | .identity p n => ∀ wc : well k (bracket C) = true,
      (completeId (k := k) p n wc).val.check k (bracket C) = true
  | .go _ => True

theorem Action.sound {k : Nat} {C : Frame} (a : Action k C) : a.Sound := by
  cases a with
  | go _ => trivial
  | done t h => exact h
  | identity p n => intro w; exact (completeId p n w).property
  | notT _ _ h _ | notF _ _ h _ =>
      intro _ rec
      simpa only [Tree.check,h.mem,decide_true,Bool.true_and,StockIndexedCutTree.ITree.bracket_cons] using rec
  | allT _ _ _ _ h w _ =>
      intro _ rec
      simpa only [Tree.check,h.mem,w,decide_true,Bool.true_and,StockIndexedCutTree.ITree.bracket_cons] using rec
  | andT _ _ _ _ h _ =>
      intro _ rec
      simpa only [Tree.check,h.mem,decide_true,Bool.true_and,StockIndexedCutTree.ITree.bracket_cons] using rec
  | andF _ _ _ _ h _ _ =>
      intro _ _ left right
      simpa only [Tree.check,h.mem,decide_true,Bool.true_and,Bool.and_eq_true,StockIndexedCutTree.ITree.bracket_cons] using And.intro left right
  | fresh _ _ _ _ h b _ =>
      intro _ rec
      simpa only [Tree.check,h.mem,b,decide_true,Bool.true_and,StockIndexedCutTree.ITree.bracket_cons] using rec
  | betaT _ _ _ _ h _ | betaF _ _ _ _ h _ =>
      intro _ rec
      simpa only [Tree.check,h.mem,decide_true,Bool.true_and,StockIndexedCutTree.ITree.bracket_cons] using rec

theorem step_sound {k : Nat} {C : Frame} (j : Cmd k C) : (step j).Sound :=
  (step j).sound


open StockArithmeticTerminal (bad badRoof badPositive badNegative badCons noTree)

def Action.badSuccessor {k : Nat} {C : Frame} (a : Action k C)
    (old : badRoof (bracket C) = true) :
    Σ D : Frame, {_j : Cmd k D // badRoof (bracket D) = true} := by
  cases a with
  | go j => exact ⟨C,⟨j,old⟩⟩
  | andF x y l r focus left right =>
      if h : bad y = true then
        exact ⟨⟨r,neg y⟩::C,⟨right,badCons old h⟩⟩
      else
        have choice : (bad x || bad y) = true := badNegative old focus.mem
        have hx : bad x = true := by
          rcases Bool.or_eq_true_iff.mp choice with p | q
          · exact p
          · exact False.elim (h q)
        exact ⟨⟨l,neg x⟩::C,⟨left,badCons old hx⟩⟩
  | andT _ _ _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | fresh s f _ _ r _ _ =>
      have impossible : bad (E.all s f) = true := badNegative old r.mem
      cases impossible
  | betaT _ _ _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | betaF s f t _ r _ =>
      have impossible : bad (E.ap (E.abs s f) t) = true := badNegative old r.mem
      cases impossible
  | notT _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | notF f _ r _ =>
      have impossible : bad (E.neg f) = true := badNegative old r.mem
      cases impossible
  | allT _ _ _ _ r _ _ => exact False.elim (badPositive old _ r.mem)
  | done t h => exact False.elim (noTree t old h)
  | identity r _ => exact False.elim (badPositive old _ r.mem)

def badNext {k : Nat} {C : Frame} (j : Cmd k C)
    (old : badRoof (bracket C) = true) :
    Σ D : Frame, {_j : Cmd k D // badRoof (bracket D) = true} :=
  (step j).badSuccessor old

abbrev BadState (k : Nat) := Σ D : Frame, {_j : Cmd k D // badRoof (bracket D) = true}

def nextBadState {k : Nat} (s : BadState k) : BadState k :=
  badNext s.2.val s.2.property

def iterateBad {k : Nat} (s : BadState k) : Nat → BadState k
  | 0 => s
  | n+1 => nextBadState (iterateBad s n)

theorem exactBadRoof01 (k : Nat) :
    badRoof (translate (Z3Source.Ctx.empty k)
      ⟨[],[Z3Source.Fm.eq .nat (.num .zero) (.num (.succ .zero))]⟩) = true := by
  have h := StockArithmeticTerminal.badEq E.zero (.succ .zero) (by decide)
  simpa [translate,guards_empty,form,obj,num] using h

def launchBad01 {k : Nat} {F : Frame} (p : SourceTree k F)
    (root : bracket F = translate (Z3Source.Ctx.empty k)
      ⟨[],[Z3Source.Fm.eq .nat (.num .zero) (.num (.succ .zero))]⟩) : BadState k :=
  ⟨F,⟨kickoff p,root ▸ exactBadRoof01 k⟩⟩


theorem Action.badSuccessor_well {k : Nat} {C : Frame} (a : Action k C)
    (old : badRoof (bracket C) = true) (w : well k (bracket C) = true) :
    well k (bracket (a.badSuccessor old).1) = true := by
  cases a with
  | go j => exact w
  | andF x y l r focus left right =>
      have sorted := (well_iff.mp w) _ focus.mem
      cases sorted with
      | conj wx wy =>
          by_cases h : bad y = true
          · simp [Action.badSuccessor,h,bracket,well,wy.check] at *
            exact w
          · simp [Action.badSuccessor,h,bracket,well,wx.check] at *
            exact w
  | andT _ _ _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | fresh s f _ _ r _ _ =>
      have impossible : bad (E.all s f) = true := badNegative old r.mem
      cases impossible
  | betaT _ _ _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | betaF s f t _ r _ =>
      have impossible : bad (E.ap (E.abs s f) t) = true := badNegative old r.mem
      cases impossible
  | notT _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | notF f _ r _ =>
      have impossible : bad (E.neg f) = true := badNegative old r.mem
      cases impossible
  | allT _ _ _ _ r _ _ => exact False.elim (badPositive old _ r.mem)
  | done t h => exact False.elim (noTree t old h)
  | identity r _ => exact False.elim (badPositive old _ r.mem)

theorem badNext_well {k : Nat} {C : Frame} (j : Cmd k C)
    (old : badRoof (bracket C) = true) (w : well k (bracket C) = true) :
    well k (bracket (badNext j old).1) = true :=
  (step j).badSuccessor_well old w

#print axioms completeId
#print axioms execStep
#print axioms step_sound
#print axioms badNext
#print axioms launchBad01


def selectedAt {k : Nat} {C : Frame} {A : E} (q : Value k C (neg A)) :
    Value k C (neg A) :=
  let v := signedView q
  .castN (reverseZig (reverseZig v.path)) v.head.value

theorem cutStep {k : Nat} {C F : Frame} {a : E} {l r : Role}
    (wf : a.kind k [] = some .fm) (L : SourceTree k (⟨l,neg a⟩::F))
    (R : SourceTree k (⟨r,pos a⟩::F)) (g : Env k C F) :
    step (.exec (.cut a l r wf L R) g) = .go (.exec R (.cons (.suspend L g) g)) := rfl

theorem cutBadNext {k : Nat} {C F : Frame} {a : E} {l r : Role}
    (wf : a.kind k [] = some .fm) (L : SourceTree k (⟨l,neg a⟩::F))
    (R : SourceTree k (⟨r,pos a⟩::F)) (g : Env k C F)
    (badC : badRoof (bracket C) = true) :
    badNext (.exec (.cut a l r wf L R) g) badC =
      ⟨C,⟨.exec R (.cons (.suspend L g) g),badC⟩⟩ := rfl

theorem forceStep {k : Nat} {C F : Frame} {a : E} {l : Role}
    (L : SourceTree k (⟨l,neg a⟩::F)) (g : Env k C F)
    (q : Value k C (neg a)) :
    step (.play (.suspend L g) q (.nil a)) =
      .go (.exec L (.cons (selectedAt q) g)) := rfl

theorem forceBadNext {k : Nat} {C F : Frame} {a : E} {l : Role}
    (L : SourceTree k (⟨l,neg a⟩::F)) (g : Env k C F)
    (q : Value k C (neg a)) (badC : badRoof (bracket C) = true) :
    badNext (.play (.suspend L g) q (.nil a)) badC =
      ⟨C,⟨.exec L (.cons (selectedAt q) g),badC⟩⟩ := rfl

theorem selectedActual {k : Nat} {C : Frame} {a : E} {l : Role}
    (h : Read C l (neg a)) :
    selectedAt (Value.neutral (k := k) h) = .castN (.nil a) (.neutral h) := rfl

#print axioms cutBadNext
#print axioms forceBadNext


namespace Smoke
open StockIndexedCutTree.Smoke (old shadow goal child twins atom head betaBody cutTest pairTest)
open StockIndexedCutTree.Full.ITree (fromSmall)
open StockIndexedCutTree.Full.Smoke (equationFrame closeEq impossibleTest negateTest)

def goStar {k : Nat} {C : Frame} : Nat → Cmd k C → Option (Cmd k C)
  | 0, j => some j
  | n+1, j =>
      match step j with
      | .go q => goStar n q
      | _ => none

def viewKind {k : Nat} {C : Frame} (j : Cmd k C) (t : Nat) : Option Nat :=
  (goStar t j).map fun a => (step a).kind

example : viewKind (kickoff (fromSmall cutTest)) 0 = some 0 := rfl
example : viewKind (kickoff (fromSmall pairTest)) 1 = some 2 := rfl
example : viewKind (kickoff negateTest) 4 = some 7 := rfl
example : viewKind (kickoff closeEq) 4 = some 9 := rfl
example : viewKind (kickoff impossibleTest) 3 = some 9 := rfl

def eqOwner : Option (List (Role × Nat)) := do
  let j ← goStar 3 (kickoff closeEq)
  match j with
  | .retLine d _ => some d.hypotheses
  | _ => none

example : eqOwner = some [(old,0)] := rfl
example : eqOwner ≠ some [(shadow,1)] := by decide

def allFrame : Frame := [⟨old,pos (.all 0 betaBody)⟩,⟨goal,neg (.all 0 betaBody)⟩]
def oldAge : Nat := bound (bracket allFrame)
def openedBody : E := E.plug (.p 0 oldAge) 0 betaBody
def familyBody : SourceTree 2 (⟨child,neg openedBody⟩::allFrame) :=
  .allT 0 betaBody (.p 0 oldAge) shadow (r := old) ⟨1,rfl⟩ (by decide)
    (.ident head (.p 0 oldAge) (r := shadow) (n := child) ⟨0,rfl⟩ ⟨1,rfl⟩)
def originalFresh : SourceTree 2 allFrame :=
  .fresh 0 betaBody oldAge child (r := goal) ⟨1,rfl⟩ (Nat.le_refl _) familyBody

def highRow : Row := ⟨shadow,pos (.eq (.p 0 99) (.p 0 99))⟩
def highFresh : Cmd 2 (highRow :: allFrame) :=
  .exec originalFresh ((Env.seed allFrame).lift highRow)

def freshThenUse : Option (Nat × E) := do
  let j ← goStar 1 highFresh
  match step j with
  | .fresh _ _ actual _ _ _ q =>
      let k ← goStar 3 q
      match step k with
      | .allT _ _ t _ _ _ _ => some (actual,t)
      | _ => none
  | _ => none

-- The actual inherited source AllT is repainted under the real changed binder.
example : freshThenUse = some (100,.p 0 100) := rfl

def zeroRow : Row := ⟨child,neg (E.plug .zero 0 betaBody)⟩
def zeroUse : Cmd 2 (zeroRow::allFrame) :=
  .play
    (.family (Nat.le_refl _) (by decide) familyBody ((Env.seed allFrame).lift zeroRow))
    (.request (s := 0) (a := betaBody) .zero (by decide)
      (.neutral (r := child) ⟨0,rfl⟩))
    (.nil (E.all 0 betaBody))

def directWitness : Option E := do
  let j ← goStar 4 zeroUse
  match step j with
  | .allT _ _ t _ _ _ _ => some t
  | _ => none

-- Arbitrary ground specialization is not restricted to alpha-renaming a nominal.
example : directWitness = some .zero := rfl


def deepLine : ILine 2 [⟨goal,neg (.eq
    StockIndexedCutTree.Full.Smoke.allArithmetic.erase.ends.1
    StockIndexedCutTree.Full.Smoke.allArithmetic.erase.ends.2)⟩]
    StockIndexedCutTree.Full.Smoke.allArithmetic.erase.ends.1
    StockIndexedCutTree.Full.Smoke.allArithmetic.erase.ends.2 :=
  lineLift StockIndexedCutTree.Full.Smoke.allArithmetic _

def compositeInput : SourceTree 2 [⟨goal,neg (.eq
    StockIndexedCutTree.Full.Smoke.allArithmetic.erase.ends.1
    StockIndexedCutTree.Full.Smoke.allArithmetic.erase.ends.2)⟩] :=
  .clashE deepLine (r := goal) ⟨0,rfl⟩

example : viewKind (kickoff compositeInput) 19 = some 9 := rfl

def twinsReadyCheck (i : Nat) : Bool :=
  (readyExec (C := twins) (fromSmall StockIndexedCutTree.Smoke.thinTest)
    [.port ⟨old,pos atom⟩ i,.port ⟨shadow,pos atom⟩ 1,.port ⟨goal,neg atom⟩ 2]).isSome
example : twinsReadyCheck 0 = true := rfl
example : twinsReadyCheck 1 = false := rfl


def eq0 : E := .eq .zero .zero
def eqCutFrame : Frame := [⟨goal,neg eq0⟩]
def eqCutSource : SourceTree 2 eqCutFrame :=
  .cut eq0 old shadow (by decide)
    (.clashE (.refl .zero (by decide)) (r := old) ⟨0,rfl⟩)
    (.clashE (.sym (.hyp .zero .zero (r := shadow) ⟨0,rfl⟩)) (r := goal) ⟨1,rfl⟩)

def resumedEqReceiver : Option Nat := do
  let j ← goStar 9 (kickoff eqCutSource)
  match j with
  | .retLine (.refl .zero _) (.sym (.use (.neutral h))) => some h.slot
  | _ => none

-- The left producer returns to the authentic right-hand Sym/use continuation.
example : resumedEqReceiver = some 0 := rfl
example : viewKind (kickoff eqCutSource) 11 = some 9 := rfl

end Smoke

end StockReadyAll

