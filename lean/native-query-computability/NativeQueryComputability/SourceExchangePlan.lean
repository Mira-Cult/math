import NativeQueryComputability.SourceExchangeEvents
import NativeQueryComputability.SourceExchangeEnvironment

/-! Finite first-order descriptions of the actual Exchange routes.
Each description carries the exact source input/output types. No
proof-valued Link fields occur in the evaluator. -/
namespace NativeQuery.SourceExchangePlan
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open NativeQuery.SourceExchangeEvents NativeQuery.SourceExchangeEnvironment
open NativeQuery.FrameAddressMachine (History Represents lookup lookupExact)
local infixr:67 " +: " => Frame.push

inductive EvidencePlan where
  | number (t : NumTm) (i j : Nat)
  | head (t : SortTy) (i j x : Nat)
  | arg (t : SortTy) (i j z : Nat)

def evidenceEvents (p : EvidencePlan) (h : History) (f : Nat) : Events :=
  match p with
  | .number t i j=>bindE G (biT (.var i) (.var j)) (numberEvents h t) (callE (f+1) 0)
  | .head t i j x=>headPairE t.level i j x f (lookup 1 t.level h x) (lookup 2 t.level h x)
  | .arg t i j z=>guardE t.level z i j (lookup 2 (t.level+1) h z) (lookup 1 t.level h i) (lookup 2 t.level h i)
      (lookup 1 t.level h j) (lookup 2 t.level h j) f

inductive Plan where
  | keep (a : Ty)
  | arrow (a b u w : Ty) (p q : Plan)
  | number (a b : Ty) (p : Plan)
  | set (j : Nat) (a b : Ty) (p : Plan)
  | atom (rev : Bool) (a b : Fm) (p : EvidencePlan)

def src : Plan→Ty
  | .keep a=>a
  | .arrow a _ u _ _ _=>fn a u
  | .number a _ _=>fn G a
  | .set j a _ _=>allT j a
  | .atom rev a b _=>side rev (ty a) (ty b)

def dst : Plan→Ty
  | .keep a=>a
  | .arrow _ b _ w _ _=>fn b w
  | .number _ b _=>fn G b
  | .set j _ b _=>allT j b
  | .atom rev a b _=>side rev (ty b) (ty a)

def emit : Plan→History→Nat→Nat→Events
  | .keep a,_,_,x=>retE a x
  | .arrow a b u w p q,h,f,x=>arrowE a b u w x (emit p ((0,0)::h) (f+1) 0)
      (emit q ((0,0)::(0,0)::(0,0)::h) (f+3) 0)
  | .number a b p,h,f,x=>numbersE a b x (emit p ((0,0)::(1,0)::h) (f+2) 0)
  | .set j a b p,h,f,x=>setsE j a b x (emit p ((0,0)::(2,j)::h) (f+3) 0)
  | .atom rev a b p,h,f,x=>selectE rev (ty a) (ty b) x (evidenceEvents p h f)
      (stableEvents ((0,0)::h) (side rev b a))

abbrev PairPlan := Plan×Plan

def keepP (a : Ty) : PairPlan := (.keep a,.keep a)
def arrowP (p q : Plan) : Plan := .arrow (dst p) (src p) (src q) (dst q) p q
def impP (p q : PairPlan) : PairPlan := (arrowP p.2 q.1,arrowP p.1 q.2)
def negP (p : PairPlan) : PairPlan := impP p (keepP G)
def andP (p q : PairPlan) : PairPlan := negP (impP p (negP q))
def orP (p q : PairPlan) : PairPlan := impP (negP p) (negP (negP q))
def iffP (p q : PairPlan) : PairPlan := andP (impP p q) (impP q p)
def allP (s : SortTy) (p : PairPlan) : PairPlan :=
  match s with
  | .nat => (.number (src p.1) (dst p.1) p.1,.number (src p.2) (dst p.2) p.2)
  | .set t => (.set t.level (src p.1) (dst p.1) p.1,.set t.level (src p.2) (dst p.2) p.2)
def exP (s : SortTy) (p : PairPlan) : PairPlan := negP (allP s (negP p))
def bothP (a b : Fm) (p : EvidencePlan) : PairPlan := (.atom false a b p,.atom true a b p)

def lowP (i j : Nat) (n : NumTm) : PairPlan :=
  if i=j then keepP (ty (.memN n i))
  else bothP (.memN n i) (.memN n j) (.number n i j)

def higherP (t : SortTy) (i j x y : Nat) : PairPlan :=
  if i=j then
    if x=y then keepP (point t.level x i)
    else bothP (member t i x) (member t j y) (.head t x y i)
  else bothP (member t i x) (member t j y) (.arg t i j x)

def lIndex (p : PairEnv) (t : SortTy) (i : Nat) := interpret p.1 t.level i
def rIndex (p : PairEnv) (t : SortTy) (i : Nat) := interpret p.2 t.level i

def eqLowP (p : PairEnv) (i j : Nat) : PairPlan :=
  allP .nat (iffP (lowP (lIndex p .nat i) (rIndex p .nat i) (.var 0)) (lowP (lIndex p .nat j) (rIndex p .nat j) (.var 0)))

def eqHighP (t : SortTy) (p : PairEnv) (i j : Nat) : PairPlan :=
  allP (.set t) (iffP (higherP t 0 0 (lIndex p (.set t) i) (rIndex p (.set t) i))
    (higherP t 0 0 (lIndex p (.set t) j) (rIndex p (.set t) j)))

def changeP (p : PairEnv) : Fm→PairPlan
  | .bot=>keepP G
  | .eq .nat _ _=>keepP (jt G)
  | .eq (.set .nat) (.setVar _ i) (.setVar _ j)=>eqLowP p i j
  | .eq (.set (.set t)) (.setVar _ i) (.setVar _ j)=>eqHighP t p i j
  | .mem .nat (.num n) (.setVar _ i)=>lowP (lIndex p .nat i) (rIndex p .nat i) n
  | .mem (.set t) (.setVar _ i) (.setVar _ j)=>
      higherP t (lIndex p t i) (rIndex p t i) (lIndex p (.set t) j) (rIndex p (.set t) j)
  | .neg a=>negP (changeP p a)
  | .imp a b=>impP (changeP p a) (changeP p b)
  | .and a b=>andP (changeP p a) (changeP p b)
  | .or a b=>orP (changeP p a) (changeP p b)
  | .all s a=>allP s (changeP (belowPair p s) a)
  | .ex s a=>exP s (changeP (belowPair p s) a)
  | _=>keepP G

variable {c : Ctx} {e a b u w : Fm}

structure Matches {A B : Ty} {P Q : Aperture.Descent.Stream→PRel→Assignment→PRel}
    (p : Plan) (q : Route c e A B P Q) : Prop where
  source : src p=A
  target : dst p=B
  events : ∀ (Δ : Frame c) (h : History), Represents h Δ→∀ f x he hx,
    emit p h f x=NativeQuery.SourceCheckEvents.events (q.typed Δ f x he hx).typing

abbrev MatchesPair (p : PairPlan) (q : Change c e a b) := Matches p.1 q.1 ∧ Matches p.2 q.2

theorem keepMatches (c : Ctx) (e a : Fm) : MatchesPair (keepP (ty a)) (keep c e a) :=
  ⟨⟨rfl,rfl,fun _ _ _ _ _ _ _=>rfl⟩,⟨rfl,rfl,fun _ _ _ _ _ _ _=>rfl⟩⟩

theorem arrowMatches {p q : Plan} {x : To c e b a} {y : To c e u w}
    (hp : Matches p x) (hq : Matches q y) : Matches (arrowP p q) (arrow x y) := by
  constructor
  · change fn (dst p) (src q)=_; rw [hp.target,hq.source];rfl
  · change fn (src p) (dst q)=_; rw [hp.source,hq.target];rfl
  · intro Δ h R f i he hi
    change emit (arrowP p q) h f i=emitRoute (arrow x y) Δ f i he hi
    rw [arrowExact]
    simp only [arrowP,emit,hp.source,hp.target,hq.source,hq.target,emitRoute]
    rw [hp.events _ _ (NativeQuery.FrameAddressMachine.push R (ty b)) _ _ he rfl]
    rw [hq.events _ _ (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty b)) (ty a)) (ty u)) _ _ he rfl]

theorem impMatches {p q : PairPlan} {x : Change c e a b} {y : Change c e u w}
    (hp : MatchesPair p x) (hq : MatchesPair q y) : MatchesPair (impP p q) (imp x y) :=
  ⟨arrowMatches hp.2 hq.1,arrowMatches hp.1 hq.2⟩
theorem negMatches {p : PairPlan} {x : Change c e a b} (hp : MatchesPair p x) : MatchesPair (negP p) (neg x) :=
  impMatches hp (keepMatches c e .bot)
theorem andMatches {p q : PairPlan} {x : Change c e a b} {y : Change c e u w}
    (hp : MatchesPair p x) (hq : MatchesPair q y) : MatchesPair (andP p q) («and» x y) :=
  negMatches (impMatches hp (negMatches hq))
theorem orMatches {p q : PairPlan} {x : Change c e a b} {y : Change c e u w}
    (hp : MatchesPair p x) (hq : MatchesPair q y) : MatchesPair (orP p q) («or» x y) :=
  impMatches (negMatches hp) (negMatches (negMatches hq))
theorem iffMatches {p q : PairPlan} {x : Change c e a b} {y : Change c e u w}
    (hp : MatchesPair p x) (hq : MatchesPair q y) : MatchesPair (iffP p q) (iff x y) :=
  andMatches (impMatches hp hq) (impMatches hq hp)

theorem numbersMatches {p : Plan} (h : c.allows .nat=true) {x : To (c.push .nat) (e.lift .nat 0) a b}
    (hp : Matches p x) : Matches (.number (src p) (dst p) p) (numbers h x) := by
  constructor
  · change fn G (src p)=_; rw [hp.source];rfl
  · change fn G (dst p)=_; rw [hp.target];rfl
  · intro Δ h' R f i he hi
    change emit (.number (src p) (dst p) p) h' f i=emitRoute (numbers h x) Δ f i he hi
    rw [numbersExact]
    simp only [emit,hp.source,hp.target,emitRoute]
    rw [hp.events _ _ (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.pushNum R h) (ty a)) _ _ (by erw [Num.tyLift];exact he) rfl]

theorem setsMatches {p : Plan} (t : SortTy) (h : c.allows (.set t)=true)
    {x : To (c.push (.set t)) (e.lift (.set t) 0) a b} (hp : Matches p x) :
    Matches (.set t.level (src p) (dst p) p) (sets t h x) := by
  constructor
  · change allT t.level (src p)=_; rw [hp.source];rfl
  · change allT t.level (dst p)=_; rw [hp.target];rfl
  · intro Δ h' R f i he hi
    change emit (.set t.level (src p) (dst p) p) h' f i=emitRoute (sets t h x) Δ f i he hi
    rw [setsExact]
    simp only [emit,hp.source,hp.target,emitRoute]
    rw [hp.events _ _ (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.enter R t h) (ty a)) _ _ (by
      have ee:=shifted t.level he
      rw [←liftTy] at ee
      exact ee) rfl]

theorem allMatches {s : SortTy} (hs : c.allows s=true) {p : PairPlan} {x : Change (c.push s) (e.lift s 0) a b}
    (hp : MatchesPair p x) : MatchesPair (allP s p) (all s hs x) := by
  cases s with
  | nat=>exact ⟨numbersMatches hs hp.1,numbersMatches hs hp.2⟩
  | set t=>exact ⟨setsMatches t hs hp.1,setsMatches t hs hp.2⟩

theorem exMatches {s : SortTy} (hs : c.allows s=true) {p : PairPlan} {x : Change (c.push s) (e.lift s 0) a b}
    (hp : MatchesPair p x) : MatchesPair (exP s p) (ex s hs x) :=
  negMatches (allMatches hs (negMatches hp))

-- For atoms, the same evidence is used by both actual directions.
theorem bothMatches (p : EvidencePlan) (q : Evidence c e a b) (l : Stable c a) (r : Stable c b)
    (he : ∀ (Δ : Frame c) (h : History), Represents h Δ→∀ f hf,
      evidenceEvents p h f=emitEvidence q Δ f hf)
    (hl : ∀ (Δ : Frame c) (h : History), Represents h Δ→
      stableEvents h a=emitStable l Δ)
    (hr : ∀ (Δ : Frame c) (h : History), Represents h Δ→
      stableEvents h b=emitStable r Δ) :
    MatchesPair (bothP a b p) (both q l r) := by
  constructor
  · refine ⟨rfl,rfl,?_⟩
    intro Δ h R f x hf hx
    change emit (.atom false a b p) h f x=emitRoute (select false q r) Δ f x hf hx
    erw [selectExact]
    simp only [emit,side,Bool.false_eq_true,ite_false]
    rw [he _ _ R _ hf,hr _ _ (NativeQuery.FrameAddressMachine.push R (biT (ty a) (ty b)))]
  · refine ⟨rfl,rfl,?_⟩
    intro Δ h R f x hf hx
    change emit (.atom true a b p) h f x=emitRoute (select true q l) Δ f x hf hx
    erw [selectExact]
    simp only [emit,side,ite_true]
    rw [he _ _ R _ hf,hl _ _ (NativeQuery.FrameAddressMachine.push R (biT (ty a) (ty b)))]

theorem lowMatches {i j : Nat} (col : Column e .nat (c.depth .real) i j)
    (t : NumTm) (ht : t.wf c=true) :
    MatchesPair (lowP i j t) (lowAt col t ht) := by
  by_cases h : i=j
  · subst j
    simpa only [lowP,lowAt,dite_true,ite_true] using keepMatches c e (.memN t i)
  · rw [lowP,ite_eq_right h]
    have eq:=col.use h
    subst e
    simp only [lowAt,dite_eq_right h]
    apply bothMatches
    · intro Δ h R f hf
      rw [numberPairExact]
      simp only [evidenceEvents,numberEventsFrame R t ht]
    · intro Δ h R
      exact (memNumberExact R t i ht col.left).symm
    · intro Δ h R
      exact (memNumberExact R t j ht col.right).symm

theorem higherMatches (t : SortTy) (allow : c.allows (.set (.set t))=true) {i j x y : Nat}
    (p : Column e t (c.depth (.set t)) i j)
    (q : Column e (.set t) (c.depth (.set (.set t))) x y) :
    MatchesPair (higherP t i j x y) (higherAt t allow p q) := by
  by_cases h : i=j
  · subst j
    by_cases k:x=y
    · subst y
      simp only [higherP,higherAt,dite_true,ite_true]
      rw [←memberTy]
      exact keepMatches c e (member t i x)
    · have eq:=q.use k
      subst e
      simp only [higherP,higherAt,dite_true,dite_eq_right k,ite_true,ite_eq_right k]
      apply bothMatches
      · intro Δ h R f hf
        rw [headPairExact]
        simp only [evidenceEvents,lookupExact,R.st,R.gd]
      · intro Δ h R
        exact (memSetExact R t i x allow p.left q.left).symm
      · intro Δ h R
        exact (memSetExact R t i y allow p.left q.right).symm
  · have sameHead : x=y := by
      by_contra k
      have contra := (p.use h).symm.trans (q.use k)
      have eq := SortTy.set.inj (Fm.eq.inj contra).1
      exact (Nat.ne_of_lt (Nat.lt_succ_self t.level) (congrArg SortTy.level eq))
    subst y
    have eq:=p.use h
    subst e
    simp only [higherP,higherAt,dite_eq_right h,ite_eq_right h]
    apply bothMatches
    · intro Δ h R f hf
      rw [argPairExact]
      simp only [evidenceEvents,lookupExact,R.st,R.gd]
      erw [R.gd (.set t) x]
    · intro Δ h R
      exact (memSetExact R t i x allow p.left q.left).symm
    · intro Δ h R
      exact (memSetExact R t j x allow p.right q.left).symm

variable {d : Ctx} {l r : Rename}

theorem eqLowMatches (p : PairEnv) (h : Link d c e (interpret p.1) (interpret p.2))
    (allow : d.allows .real=true) (i j : Nat)
    (hi : i<d.depth .real) (hj : j<d.depth .real) :
    MatchesPair (eqLowP p i j) (eqLow h allow hi hj) := by
  unfold eqLow eqLowP
  apply allMatches
  apply iffMatches
  · apply lowMatches
  · apply lowMatches

theorem asEqMatches {p : Plan} (t : SortTy) {i j x y : Nat}
    {q : To c e (across t i j) (across t x y)}
    (hp : Matches p q) : Matches p (asEq t q) := by
  constructor
  · rw [acrossTy];exact hp.source
  · rw [acrossTy];exact hp.target
  · intro Δ h R f z he hz
    have hh : Δ.types[z]?=some (ty (across t i j)) := by rwa [←acrossTy]
    rw [hp.events Δ h R f z he hh]
    unfold asEq
    erw [eventsTameMprOf _ _ (acrossTy t x y)]
    exact congrArg (fun A=>Tame.Check (grade c) Δ.types (q.term Δ f z) A) (acrossTy t x y)

theorem higherMatchesCast (t : SortTy) (allow : c.allows (.set (.set t))=true)
    {x y x' y' : Nat} (p : Column e t (c.depth (.set t)) 0 0)
    (q : Column e (.set t) (c.depth (.set (.set t))) x y)
    (ex : x=x') (ey : y=y')
    (h₁ : Change c e (member t 0 x) (member t 0 y) =
      Change c e (member t 0 x') (member t 0 y))
    (h₂ : Change c e (member t 0 x') (member t 0 y) =
      Change c e (member t 0 x') (member t 0 y')) :
    MatchesPair (higherP t 0 0 x' y') (h₂.mp (h₁.mp (higherAt t allow p q))) := by
  subst x';subst y'
  exact higherMatches t allow p q

set_option maxHeartbeats 500000 in
theorem eqHighMatches (p : PairEnv) (t : SortTy) (h : Link d c e (interpret p.1) (interpret p.2))
    (allow : d.allows (.set (.set t))=true) (i j : Nat)
    (hi : i<d.depth (.set (.set t))) (hj : j<d.depth (.set (.set t))) :
    MatchesPair (eqHighP t p i j) (eqHigh t h allow hi hj) := by
  unfold eqHigh eqHighP
  dsimp only
  let hs := inner allow
  let hc := h.allow _ hs
  let hp := h.under (.set t) hs
  have hb : (c.push (.set t)).allows (.set (.set t))=true := by
    unfold Ctx.allows;rw [Ctx.push_length];exact h.allow _ allow
  have heq : (d.push (.set t)).depth (.set (.set t))=d.depth (.set (.set t)) := by
    rw [deeper hs]
    exact ite_eq_right (fun q=>Nat.ne_of_lt (Nat.lt_succ_self t.level) (congrArg SortTy.level (SortTy.set.inj q.symm)))
  have ok : 0<(c.push (.set t)).depth (.set t) := by
    rw [deeper hc,ite_eq_left rfl];exact Nat.succ_pos _
  have offset (m : Aperture.Tier.Rename) : Over m (.set t) (SortTy.set t).level = m (t.level+1) :=
    ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self t.level))
  have castL (k : Nat) := congrFun (offset (interpret p.1)) k
  have castR (k : Nat) := congrFun (offset (interpret p.2)) k
  let am := higherMatchesCast t hb (same ok) (hp.col (.set t) i (heq ▸ hi))
    (castL i) (castR i)
    (congrArg (fun n=>Change (c.push (.set t)) (e.lift (.set t) 0)
      (member t 0 n) (member t 0 (Over (interpret p.2) (.set t) (SortTy.set t).level i))) (castL i))
    (congrArg (fun n=>Change (c.push (.set t)) (e.lift (.set t) 0)
      (member t 0 (lIndex p (.set t) i)) (member t 0 n)) (castR i))
  let bm := higherMatchesCast t hb (same ok) (hp.col (.set t) j (heq ▸ hj))
    (castL j) (castR j)
    (congrArg (fun n=>Change (c.push (.set t)) (e.lift (.set t) 0)
      (member t 0 n) (member t 0 (Over (interpret p.2) (.set t) (SortTy.set t).level j))) (castL j))
    (congrArg (fun n=>Change (c.push (.set t)) (e.lift (.set t) 0)
      (member t 0 (lIndex p (.set t) j)) (member t 0 n)) (castR j))
  have ab := allMatches hc (iffMatches am bm)
  exact ⟨asEqMatches t ab.1,asEqMatches t ab.2⟩

theorem changeMatches {l r : Aperture.Tier.Rename} (h : Link d c e l r)
    (p : PairEnv) (hl : l=interpret p.1) (hr : r=interpret p.2)
    (a : Fm) (hw : a.wf d=true) :
    MatchesPair (changeP p a) (Exchange.change h a hw) := by
  induction a generalizing d c e l r p with
  | bot=>exact keepMatches c e .bot
  | eq s x y =>
    subst l;subst r
    obtain ⟨left,hy⟩:=Bool.and_eq_true_iff.mp hw
    obtain ⟨allow,hx⟩:=Bool.and_eq_true_iff.mp left
    cases s with
    | nat=>
      obtain ⟨m,rfl,_⟩:=numericCell _ x hx
      obtain ⟨n,rfl,_⟩:=numericCell _ y hy
      exact keepMatches c e (.eqN m n)
    | set t=>
      obtain ⟨i,rfl,hi⟩:=namedCell _ _ x hx
      obtain ⟨j,rfl,hj⟩:=namedCell _ _ y hy
      cases t with
      | nat=>exact eqLowMatches p h allow i j hi hj
      | set t=>exact eqHighMatches p t h allow i j hi hj
  | mem s x y =>
    subst l;subst r
    obtain ⟨left,hy⟩:=Bool.and_eq_true_iff.mp hw
    obtain ⟨allow,hx⟩:=Bool.and_eq_true_iff.mp left
    obtain ⟨j,rfl,hj⟩:=namedCell _ _ y hy
    cases s with
    | nat=>
      obtain ⟨t,rfl,ht⟩:=numericCell _ x hx
      rw [h.number] at ht
      exact lowMatches (h.col .nat j hj) t ht
    | set t=>
      obtain ⟨i,rfl,hi⟩:=namedCell _ _ x hx
      exact higherMatches t (h.allow _ allow) (h.col t i hi) (h.col (.set t) j hj)
  | neg a ih=>exact negMatches (ih h p hl hr hw)
  | imp a b ia ib=>
    exact impMatches (ia h p hl hr (Bool.and_eq_true_iff.mp hw).1)
      (ib h p hl hr (Bool.and_eq_true_iff.mp hw).2)
  | and a b ia ib=>
    exact andMatches (ia h p hl hr (Bool.and_eq_true_iff.mp hw).1)
      (ib h p hl hr (Bool.and_eq_true_iff.mp hw).2)
  | or a b ia ib=>
    exact orMatches (ia h p hl hr (Bool.and_eq_true_iff.mp hw).1)
      (ib h p hl hr (Bool.and_eq_true_iff.mp hw).2)
  | all s a ih=>
    let ok:=Bool.and_eq_true_iff.mp hw
    exact allMatches (h.allow s ok.1) (ih (h.under s ok.1) (belowPair p s)
      (by rw [hl];exact (belowExact _ _).symm) (by rw [hr];exact (belowExact _ _).symm) ok.2)
  | ex s a ih=>
    let ok:=Bool.and_eq_true_iff.mp hw
    exact exMatches (h.allow s ok.1) (ih (h.under s ok.1) (belowPair p s)
      (by rw [hl];exact (belowExact _ _).symm) (by rw [hr];exact (belowExact _ _).symm) ok.2)

#print axioms changeMatches
#print axioms eqLowMatches
#print axioms eqHighMatches
#print axioms bothMatches
#print axioms lowMatches
#print axioms higherMatches
#print axioms arrowMatches
#print axioms allMatches
end NativeQuery.SourceExchangePlan
