import SourceProofTransport.Source.StockReadyAll
import SourceProofTransport.Indexed.StockIndexedEnvGraft

/-! Scope morphisms for actual StockScopeReady.treeMap. This file does not
advance a runtime, mint grants or identify readings by signed equality. -/
namespace StockIndexedCutTree.Full.Graft.Scope

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read bracket)
open StockIndexedCutTree.Full.Graft.Env (Store push Selected)
open StockIndexedCutTree.AndGate (read_ext)
open StockScopeReady (Ren Binding lookup mapFrame mapRow mapSign readMap treeMap transport)

structure Original {k : Nat} (R : Ren k) (F : Frame) (r : Role) (i : Nat) where
  sign : Signed
  read : Read F r sign
  atSlot : read.slot = i

def original {k : Nat} (R : Ren k) {F : Frame} {r s} (d : Read (mapFrame R F) r s) :
    Original R F r d.slot := by
  have h := d.hit
  change (F.map (mapRow R))[d.slot]? = some ⟨r,s⟩ at h
  rw [List.getElem?_map] at h
  cases e : F[d.slot]? with
  | none => simp [e] at h
  | some z =>
    have eq : mapRow R z = ⟨r,s⟩ := Option.some.inj (by simpa [e] using h)
    have same : z.role = r := congrArg Row.role eq
    exact ⟨z.sign,⟨d.slot,by
      rw [e]
      cases z
      simp_all⟩,rfl⟩

def captureMap {k : Nat} {V : Role → Type} (R : Ren k) {F : Frame} (e : Store V F) :
    Store V (mapFrame R F) :=
  fun d => e (original R d).read

theorem atSame {V : Role → Type} {F : Frame} (e : Store V F) {r s t}
    (d : Read F r s) (q : Read F r t) (atSlot : d.slot = q.slot) : e d = e q := by
  have h := d.hit
  rw [atSlot,q.hit] at h
  have equal : t = s := congrArg Row.sign (Option.some.inj h)
  subst t
  rw [read_ext d q atSlot]

theorem captureMap_read {k : Nat} {V : Role → Type} (R : Ren k) {F : Frame}
    (e : Store V F) {r s} (d : Read F r s) : captureMap R e (readMap R d) = e d :=
  atSame e (original R (readMap R d)).read d (original R (readMap R d)).atSlot

def reframe {V : Role → Type} {C D : Frame} (h : C = D) (e : Store V C) : Store V D :=
  fun d => e (h.symm ▸ d)

def readReframe {C D : Frame} {r s} (h : C = D) (d : Read C r s) : Read D r s := h ▸ d

theorem readReframe_slot {C D : Frame} {r s} (h : C = D) (d : Read C r s) :
    (readReframe h d).slot = d.slot := by cases h; rfl

theorem reframe_read {V : Role → Type} {C D : Frame} (h : C = D) (e : Store V C)
    {r s} (d : Read C r s) : reframe h e (readReframe h d) = e d := by cases h; rfl

theorem captureMap_push_read {k : Nat} {V : Role → Type} (R : Ren k) {F : Frame}
    (b : Row) (v : V b.role) (e : Store V F) {r s} (d : Read (b::F) r s) :
    push (mapRow R b) v (captureMap R e) (readMap R d) = push b v e d := by
  cases hs : d.slot with
  | zero =>
    have oldHit := d.hit
    rw [hs] at oldHit
    have old : b = ⟨r,s⟩ := Option.some.inj oldHit
    cases old
    have e₁ : d = (⟨0,rfl⟩ : Read (⟨r,s⟩::F) r s) := read_ext _ _ hs
    rw [e₁]
    exact (Env.push_head (mapRow R ⟨r,s⟩) v (captureMap R e)).trans
      (Env.push_head ⟨r,s⟩ v e).symm
  | succ i =>
    have oldHit := d.hit
    rw [hs] at oldHit
    let q : Read F r s := ⟨i,oldHit⟩
    have e₁ : d = (⟨q.slot+1,q.hit⟩ : Read (b::F) r s) := read_ext _ _ hs
    rw [e₁]
    exact captureMap_read R e q

theorem captureMap_push {k : Nat} {V : Role → Type} (R : Ren k) {F : Frame}
    (b : Row) (v : V b.role) (e : Store V F) :
    (@captureMap k V R (b::F) (fun d => push b v e d)) =
      (@push V (mapFrame R F) (mapRow R b) v (fun d => captureMap R e d)) := by
  funext r s d
  let q := original R d
  have same : (readMap R q.read).slot = d.slot := q.atSlot
  rw [← atSame (fun d => captureMap R (fun d => push b v e d) d) (readMap R q.read) d same]
  rw [← atSame (fun d => push (mapRow R b) v (captureMap R e) d) (readMap R q.read) d same]
  exact (captureMap_read R (fun d => push b v e d) q.read).trans
    (captureMap_push_read R b v e q.read).symm


def born {k : Nat} (R : Ren k) (C : Frame) (s n : Nat) : Binding k :=
  Binding.nominal k s n (bound (bracket (mapFrame R C)))

abbrev FreshFrame (C : Frame) (s : Nat) (a : E) (n : Nat) (b : Role) : Frame :=
  ⟨b,neg (E.plug (.p s n) 0 a)⟩ :: C

theorem freshFrameEq {k : Nat} (R : Ren k) {C : Frame} {r b : Role} {s n : Nat} {a : E}
    (h : Read C r (neg (.all s a))) (f : bound (bracket C) ≤ n) :
    mapFrame (born R C s n :: R) (FreshFrame C s a n b) =
      FreshFrame (mapFrame R C) s (paint (lookup R) a)
        (bound (bracket (mapFrame R C))) b := by
  have op := StockScopeReady.paintBorn R (born R C s n) a (room h.mem f)
  have frame := StockScopeReady.map_unchanged (born R C s n) R C f
  change (⟨b,neg (paint (lookup (born R C s n :: R)) (E.plug (.p s n) 0 a))⟩ ::
    mapFrame (born R C s n :: R) C) = _
  have expr : paint (lookup (born R C s n :: R)) (E.plug (.p s n) 0 a) =
      E.plug (.p s (bound (bracket (mapFrame R C)))) 0 (paint (lookup R) a) := op
  rw [expr,frame]

def wrapMappedFresh {k : Nat} (R : Ren k) {C : Frame} {r b : Role} {s n : Nat} {a : E}
    (h : Read C r (neg (.all s a))) (f : bound (bracket C) ≤ n)
    (body : ITree k (mapFrame (born R C s n :: R) (FreshFrame C s a n b))) :
    ITree k (mapFrame R C) :=
  .fresh s (paint (lookup R) a) _ b (readMap R h) (Nat.le_refl _)
    (transport (freshFrameEq R (b:=b) h f) body)

theorem treeMap_fresh {k : Nat} (R : Ren k) {C : Frame} {r b : Role} {s n : Nat} {a : E}
    (h : Read C r (neg (.all s a))) (f : bound (bracket C) ≤ n)
    (p : ITree k (FreshFrame C s a n b)) :
    treeMap R (.fresh s a n b h f p) =
      wrapMappedFresh R h f (treeMap (born R C s n :: R) p) := rfl

/-- A scope prefix of unrestricted finite depth. Its endpoint can be any
ordered multi-hole proof context, not just a focused atomic leaf. -/
inductive Nest (k : Nat) : Frame → Frame → Type where
  | endAt {C} : Nest k C C
  | introAt {C F} {r b : Role} {s n : Nat} {a : E} :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      Nest k (FreshFrame C s a n b) F → Nest k C F

def Nest.context {k C F S} (A : Nest k C F) (tail : Context k S F) : Context k S C :=
  match A with
  | .endAt => tail
  | .introAt (b := b) (s := s) (n := n) (a := a) h f q =>
      .one (.fresh s a n b h f) (q.context tail)
termination_by structural A

def Nest.ren {k C F} (A : Nest k C F) (R : Ren k) : Ren k :=
  match A with
  | .endAt => R
  | @Nest.introAt _ C _ _ _ s n _ _ _ tail => tail.ren (born R C s n :: R)
termination_by structural A

def Nest.wrapMapped {k C F} (A : Nest k C F) (R : Ren k)
    (t : ITree k (mapFrame (A.ren R) F)) : ITree k (mapFrame R C) :=
  match A with
  | .endAt => t
  | @Nest.introAt _ C _ _ b s n _ h f tail =>
      wrapMappedFresh R (b:=b) h f (tail.wrapMapped (born R C s n :: R) t)
termination_by structural A

theorem Nest.context_graft {k C F S} (A : Nest k C F)
    (p : Context k S F) (f : Subst k S) :
    graft (A.context p) f = A.context (graft p f) := by
  induction A with
  | endAt => rfl
  | introAt h fresh A ih =>
    simp only [Nest.context,graft]
    rw [ih]

theorem Nest.treeMap_context {k C F S} (A : Nest k C F) (R : Ren k)
    (p : Context k S F) (x : Slots (ITree k) S) :
    treeMap R (fill (A.context p) x) =
      A.wrapMapped R (treeMap (A.ren R) (fill p x)) := by
  induction A generalizing R with
  | endAt => rfl
  | introAt h f _ ih =>
    simp only [Nest.context,fill,One.wrap,Nest.wrapMapped,Nest.ren]
    rw [treeMap_fresh,ih]

theorem Nest.treeMap_graft {k C F S} (A : Nest k C F) (R : Ren k)
    (p : Context k S F) (f : Subst k S) (x : Slots (ITree k) (residual S f)) :
    treeMap R (fill (graft (A.context p) f) x) =
      A.wrapMapped R (treeMap (A.ren R) (fill p (subFill S f x))) := by
  rw [A.context_graft,A.treeMap_context,fill_graft]

def Nest.Holdings {k C F} (V : Role → Type) (A : Nest k C F) : Type :=
  match A with
  | .endAt => PUnit
  | .introAt (b := b) _ _ tail => V b × tail.Holdings V
termination_by structural A

def Nest.hold {k C F} {V : Role → Type} (A : Nest k C F) (x : A.Holdings V)
    (e : Store V C) : Store V F :=
  match A with
  | .endAt => e
  | @Nest.introAt _ C _ _ b s n a _ _ tail =>
      tail.hold x.2 (push ⟨b,neg (E.plug (.p s n) 0 a)⟩ x.1 e)
termination_by structural A

/-- A source-depth-first reading is determined by its original ordered slot.
The return value is indexed only by the immutable role: no new permission. -/
theorem Nest.receipt {k C F} {V : Role → Type} (A : Nest k C F) (R : Ren k)
    (x : A.Holdings V) (e : Store V C) {r s} (d : Read F r s) :
    captureMap (A.ren R) (A.hold x e) (readMap (A.ren R) d) = A.hold x e d :=
  captureMap_read (A.ren R) (A.hold x e) d


theorem reframe_map {k : Nat} {V : Role → Type} {R T : Ren k} {F : Frame}
    (h : mapFrame R F = mapFrame T F) (e : Store V F) {r s}
    (d : Read (mapFrame T F) r s) :
    reframe h (captureMap R e) d = captureMap T e d := by
  apply atSame e
  exact ((original R (readReframe h.symm d)).atSlot.trans (readReframe_slot h.symm d)).trans
    (original T d).atSlot.symm

theorem consEq {C D : Frame} {b c : Row} (j : b = c) (h : C = D) :
    b :: C = c :: D := by cases j; cases h; rfl

theorem reframe_push {V : Role → Type} {C D : Frame} {b c : Row}
    (h : C = D) (j : b = c) (v : V b.role) (e : Store V C) {r s}
    (d : Read (c::D) r s) :
    reframe (consEq j h) (push b v e) d =
       push c (cast (congrArg V (congrArg Row.role j)) v) (reframe h e) d := by
  cases h
  cases j
  rfl

/-- The actual treeMap Fresh row is pushed over the same ordered capture.
Neither the painted formula, nor even the Fresh name, is the identity of a
preexisting or newly supplied receipt. -/
theorem fresh_capture {k : Nat} {V : Role → Type} (R : Ren k) {C : Frame}
    {r b : Role} {s n : Nat} {a : E} (h : Read C r (neg (.all s a)))
    (f : bound (bracket C) ≤ n) (v : V b) (e : Store V C)
    {readRole readSign} (d : Read (FreshFrame (mapFrame R C) s (paint (lookup R) a)
      (bound (bracket (mapFrame R C))) b) readRole readSign) :
    reframe (freshFrameEq R (b:=b) h f)
      (captureMap (born R C s n :: R) (push ⟨b,neg (E.plug (.p s n) 0 a)⟩ v e)) d =
    push ⟨b,neg (E.plug (.p s (bound (bracket (mapFrame R C)))) 0 (paint (lookup R) a))⟩
      v (captureMap R e) d := by
  let T := born R C s n :: R
  let old : Row := ⟨b,neg (E.plug (.p s n) 0 a)⟩
  let new : Row := ⟨b,neg (E.plug (.p s (bound (bracket (mapFrame R C)))) 0 (paint (lookup R) a))⟩
  have tail : mapFrame T C = mapFrame R C :=
    StockScopeReady.map_unchanged (born R C s n) R C f
  have head : mapRow T old = new :=
    congrArg (fun expr => Row.mk b (neg expr))
      (StockScopeReady.paintBorn R (born R C s n) a (room h.mem f))
  have eqTail : (@reframe V _ _ tail (fun d => captureMap T e d)) = (@captureMap k V R C e) := by
    funext u t z
    exact reframe_map tail e z
  change reframe (consEq head tail) (captureMap T (push old v e)) d =
    push new v (captureMap R e) d
  have eqEnv := captureMap_push T old v e
  change (@reframe V _ _ (consEq head tail) (@captureMap k V T _ (fun d => push old v e d))) d = _
  rw [eqEnv]
  have comm := @reframe_push V (mapFrame T C) (mapFrame R C) (mapRow T old) new
    tail head v (fun d => captureMap T e d) readRole readSign d
  refine comm.trans ?_
  change (@push V _ new v (@reframe V _ _ tail (fun d => captureMap T e d))) d = _
  rw [eqTail]

open StockIndexedCutTree (ThinMap)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index Pick)
open StockIndexedCutForkGate (focusedFull)

theorem parentIndex_map {k : Nat} (R : Ren k) {C D : Frame} (t : ThinMap C D) (i : Nat) :
    parentIndex (StockScopeReady.thinMap R t) i = parentIndex t i := by
  induction t generalizing i with
  | nil => rfl
  | cons h t ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem readParent_map {k : Nat} (R : Ren k) {C D : Frame} (t : ThinMap C D)
    {r s} (d : Read D r s) :
    readParent (StockScopeReady.thinMap R t) (readMap R d) = readMap R (readParent t d) := by
  apply read_ext
  have h := readParent_index (StockScopeReady.thinMap R t) (readMap R d)
  have j := readParent_index t d
  change parentIndex (StockScopeReady.thinMap R t) d.slot = _ at h
  rw [parentIndex_map,j] at h
  exact (Option.some.inj h).symm

def pickMap {k : Nat} {F : Frame} (R : Ren k) (d : Pick F) : Pick (mapFrame R F) :=
  ⟨d.role,paint (lookup R) d.atom,readMap R d.selection⟩

theorem focused_map {k : Nat} (R : Ren k) {F : Frame} (p : ITree k F) :
    focusedFull (treeMap R p) = (focusedFull p).map (pickMap R) := by
  induction p generalizing R <;> try rfl
  case thin route u ih =>
    simp only [treeMap,focusedFull,ih,Option.map_map,Function.comp_def]
    congr 1
    funext x
    change (⟨x.role,paint (lookup R) x.atom,
      readParent (StockScopeReady.thinMap R route) (readMap R x.selection)⟩ : Pick _) = _
    exact congrArg (fun d => Pick.mk x.role (paint (lookup R) x.atom) d)
      (readParent_map R route x.selection)

theorem observe_mapped {k : Nat} {V : Role → Type} (R : Ren k) {F : Frame}
    (p : ITree k F) (e : Store V F) :
    (focusedFull (treeMap R p)).map (Env.resolve (captureMap R e)) =
      (focusedFull p).map (Env.resolve e) := by
  rw [focused_map,Option.map_map]
  congr 1
  funext d
  change (⟨d.role,captureMap R e (readMap R d.selection)⟩ : Selected V) =
    ⟨d.role,e d.selection⟩
  rw [captureMap_read]

theorem Nest.observe_graft {k C F S} {V : Role → Type} (A : Nest k C F) (R : Ren k)
    (p : Context k S F) (f : Subst k S) (x : Slots (ITree k) (residual S f))
    (holds : A.Holdings V) (e : Store V C) :
    let b := fill (graft p f) x
    let mapped := treeMap (A.ren R) b
    treeMap R (fill (graft (A.context p) f) x) = A.wrapMapped R mapped ∧
    (focusedFull mapped).map (Env.resolve (captureMap (A.ren R) (A.hold holds e))) =
       (focusedFull (fill p (subFill S f x))).map (Env.resolve (A.hold holds e)) := by
  dsimp only
  exact ⟨by rw [A.treeMap_graft,fill_graft],by rw [observe_mapped,fill_graft]⟩



theorem roleFold {k : Nat} (R : Ren k) (F : Frame) (n : Nat) :
    (mapFrame R F).foldl (fun v row => max v row.role.localPath.length) n =
      F.foldl (fun v row => max v row.role.localPath.length) n := by
  induction F generalizing n with
  | nil => rfl
  | cons a F ih =>
    change (mapFrame R F).foldl (fun v row => max v row.role.localPath.length)
      (max n a.role.localPath.length) = _
    exact ih _

/-- The actual v2 runtime-generated role is stable under mere nominal
painting of the frame. This does not mint or align activation epochs. -/
theorem generatedRole_map {k : Nat} (R : Ren k) (F : Frame) (r : Role) (side : Nat) :
    StockReadyAll.newRole (mapFrame R F) r side = StockReadyAll.newRole F r side := by
  unfold StockReadyAll.newRole
  rw [roleFold]

#print axioms generatedRole_map
namespace Smoke

def hAtom : E := .p 1 0
def matrix : E := .ap hAtom (.add (.slot 1) (.slot 0))
def quantify : E := .all 0 matrix
def sentence : E := .all 0 quantify
def pR : Role := ⟨[0],[]⟩
def nR : Role := ⟨[1],[]⟩
def support : Role := ⟨[2],[]⟩
def outer : Role := ⟨[3],[]⟩
def inner : Role := ⟨[4],[]⟩
def posFirst : Role := ⟨[5],[]⟩
def posSecond : Role := ⟨[6],[]⟩
def C : Frame := [⟨pR,pos sentence⟩,⟨nR,neg sentence⟩,
  ⟨support,pos (.eq (.p 0 1) (.p 0 1))⟩]
def opened : E := .ap hAtom (.add (.p 0 2) (.slot 0))
def F₁ : Frame := FreshFrame C 0 quantify 2 outer
def F₂ : Frame := FreshFrame F₁ 0 opened 3 inner
def nested : Nest 2 C F₂ :=
  .introAt (r:=nR) (b:=outer) (s:=0) (n:=2) (a:=quantify) ⟨1,rfl⟩ (by decide)
    (.introAt (r:=outer) (b:=inner) (s:=0) (n:=3) (a:=opened) ⟨0,rfl⟩ (by decide)
      .endAt)
def tail : ITree 2 F₂ :=
  .allT 0 quantify (.p 0 2) posFirst (r:=pR) ⟨2,rfl⟩ (by decide)
    (.allT 0 opened (.p 0 3) posSecond (r:=posFirst) ⟨0,rfl⟩ (by decide)
      (.ident hAtom (.add (.p 0 2) (.p 0 3)) (r:=posSecond) (n:=inner)
        ⟨0,rfl⟩ ⟨2,rfl⟩))
def rebaseSupport : Ren 2 := [Binding.nominal 2 0 1 8]
def base : Store (fun _ => Nat) C := fun d => d.slot + 60
def held : nested.Holdings (fun _ => Nat) := (40,50,PUnit.unit)
def oldProof : ITree 2 C := fill (nested.context .hole) tail
def mappedProof := treeMap rebaseSupport oldProof

theorem realNestedAudit :
    oldProof.erase.audit 2 (bracket C) = true ∧
    mappedProof.erase.audit 2 (bracket (mapFrame rebaseSupport C)) = true := by decide

theorem bothBindersAndExactRead :
    let R := nested.ren rebaseSupport
    lookup R 0 2 = .p 0 9 ∧ lookup R 0 3 = .p 0 10 ∧
    captureMap R (nested.hold held base) (readMap R (⟨0,rfl⟩ : Read F₂ inner
      (neg (.ap hAtom (.add (.p 0 2) (.p 0 3)))))) = 50 ∧
    captureMap R (nested.hold held base) (readMap R (⟨4,rfl⟩ : Read F₂ support
      (pos (.eq (.p 0 1) (.p 0 1))))) = 62 := by
  dsimp only
  exact ⟨rfl,rfl,(nested.receipt rebaseSupport held base ⟨0,rfl⟩).trans rfl,
    (nested.receipt rebaseSupport held base ⟨4,rfl⟩).trans rfl⟩

end Smoke

#print axioms Smoke.realNestedAudit
#print axioms Smoke.bothBindersAndExactRead
#print axioms fresh_capture
#print axioms focused_map
#print axioms Nest.observe_graft
#print axioms captureMap_push
#print axioms treeMap_fresh
#print axioms Nest.treeMap_graft
#print axioms Nest.receipt
end StockIndexedCutTree.Full.Graft.Scope


