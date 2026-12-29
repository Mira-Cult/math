import SourceProofTransport.Lazy.StockLazyReachedExt

set_option warningAsError true

namespace StockLazySourceSafe
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyAll (Value Env LineK)
open StockReadyMath (Zig Path rootBeta)
open StockLazyReachedLex (Good Fixed suspension)
open StockLazyLexSafe (denial)

mutual
def Deep {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) : Prop :=
  match v with
  | .neutral _ | .line _ | .stop => True
  | .suspend _ g | .split _ g | .family _ _ _ g => Captured g
  | .pair p q => suspension p ∧ suspension q ∧ Deep p ∧ Deep q
  | .deny p => Deep p
  | .affirm p => Deep p
  | .negOut p => denial p = false ∧ Deep p
  | .posOut p => Deep p
  | .specOut _ _ p => Deep p
  | .request _ _ p => Deep p
  | .takeLine j => Cont j
  | .castP _ p => Deep p
  | .castN _ p => Deep p
termination_by structural v

def Captured {k : Nat} {C F : Frame} (g : Env k C F) : Prop :=
  match g with
  | .nil => True
  | .cons v t => denial v = false ∧ Deep v ∧ Captured t
termination_by structural g

def Cont {k : Nat} {C : Frame} {x y : E} (j : LineK k C x y) : Prop :=
  match j with
  | .use p => Deep p
  | .refute _ => True
  | .sym z => Cont z
  | .succ z => Cont z
  | .inj z => Cont z
  | .transL _ g z => Captured g ∧ Cont z
  | .transR _ z => Cont z
  | .addL _ g z => Captured g ∧ Cont z
  | .addR _ z => Cont z
  | .mulL _ g z => Captured g ∧ Cont z
  | .mulR _ z => Cont z
termination_by structural j
end

def Lex {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) : Prop :=
  denial v = false ∧ Deep v

theorem nonDenialOfNegative {k : Nat} {C : Frame} {a : E} (v : Value k C (neg a)) :
    denial v = false := by cases v <;> rfl

theorem suspension_lift {k : Nat} {C : Frame} {m : Signed} (v : Value k C m)
    (b : Row) (h : suspension v) : suspension (v.lift b) := by cases v <;> exact h

mutual
theorem deep_lift {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) (b : Row)
    (hv : Deep v) : Deep (v.lift b) :=
  match v with
  | .neutral _ | .line _ | .stop => True.intro
  | .suspend _ g => captured_lift g b hv
  | .split _ g => captured_lift g b hv
  | .family _ _ _ g => captured_lift g b hv
  | .pair p q =>
    ⟨suspension_lift p b hv.1,suspension_lift q b hv.2.1,
      deep_lift p b hv.2.2.1,deep_lift q b hv.2.2.2⟩
  | .negOut p => ⟨(StockLazyLexSafe.denialLift p b).trans hv.1,deep_lift p b hv.2⟩
  | .takeLine j => cont_lift j b hv
  | .deny p => deep_lift p b hv
  | .affirm p => deep_lift p b hv
  | .posOut p => deep_lift p b hv
  | .specOut _ _ p => deep_lift p b hv
  | .request _ _ p => deep_lift p b hv
  | .castP _ p => deep_lift p b hv
  | .castN _ p => deep_lift p b hv
termination_by structural v

theorem captured_lift {k : Nat} {C F : Frame} (g : Env k C F) (b : Row)
    (hg : Captured g) : Captured (g.lift b) :=
  match g with
  | .nil => True.intro
  | .cons v t =>
    ⟨(StockLazyLexSafe.denialLift v b).trans hg.1,deep_lift v b hg.2.1,
      captured_lift t b hg.2.2⟩
termination_by structural g

theorem cont_lift {k : Nat} {C : Frame} {x y : E} (j : LineK k C x y)
    (b : Row) (hj : Cont j) : Cont (j.lift b) :=
  match j with
  | .use q => deep_lift q b hj
  | .refute _ => True.intro
  | .transL _ g q => ⟨captured_lift g b hj.1,cont_lift q b hj.2⟩
  | .addL _ g q => ⟨captured_lift g b hj.1,cont_lift q b hj.2⟩
  | .mulL _ g q => ⟨captured_lift g b hj.1,cont_lift q b hj.2⟩
  | .sym q => cont_lift q b hj
  | .succ q => cont_lift q b hj
  | .inj q => cont_lift q b hj
  | .transR _ q => cont_lift q b hj
  | .addR _ q => cont_lift q b hj
  | .mulR _ q => cont_lift q b hj
termination_by structural j
end

theorem read {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env k C F) (q : Read F r m) (safe : Captured g) : Lex (g.read q) := by
  cases g with
  | nil => have h := q.hit; simp at h
  | @cons D row v t =>
    rcases q with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : row = ⟨r,m⟩ := Option.some.inj hit
      cases e
      exact ⟨safe.1,safe.2.1⟩
    | succ i => exact read t ⟨i,hit⟩ safe.2.2
termination_by structural g

theorem pull {k : Nat} {C F D : Frame} (g : Env k C F) (p : ThinMap F D)
    (h : Captured g) : Captured (g.pull p) := by
  induction p with
  | nil => exact True.intro
  | cons q t ih => exact ⟨(read g q h).1,(read g q h).2,ih⟩

theorem seed {k : Nat} (C : Frame) : Captured (Env.seed (k:=k) C) := by
  induction C with
  | nil => exact True.intro
  | cons b C ih => exact ⟨rfl,trivial,captured_lift _ _ ih⟩

theorem negSource {k : Nat} {C : Frame} {m : Signed} (v : Value k C m)
    (h : Deep v) : StockLazyReachedLex.negOutSource v := by
  cases v
  case negOut => exact h.1
  case castN _ p => exact negSource p h
  all_goals trivial
termination_by structural v

theorem weakGood {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) (h : Lex v) :
    Good v := by
  refine ⟨h.1,?_,negSource v h.2⟩
  cases v
  case pair => exact ⟨h.2.1,h.2.2.1⟩
  all_goals trivial

theorem fixed {k : Nat} {C F : Frame} (g : Env k C F) (h : Captured g) : Fixed g := by
  cases g with
  | nil => exact True.intro
  | cons p t => exact ⟨weakGood p ⟨h.1,h.2.1⟩,fixed t h.2.2⟩
termination_by structural g

def Strong {k : Nat} {C : Frame} (c : StockReadyAll.Cmd k C) : Prop :=
  match c with
  | .exec _ g => Captured g
  | .play p q _ => Deep p ∧ Deep q
  | .arith _ g j => Captured g ∧ Cont j
  | .retLine _ j => Cont j

def Keeps {k : Nat} {C : Frame} (a : StockReadyAll.Action k C) : Prop :=
  match a with
  | .go c => Strong c
  | .andF _ _ _ _ _ l r => Strong l ∧ Strong r
  | .andT _ _ _ _ _ c => Strong c
  | .notT _ _ _ c => Strong c
  | .notF _ _ _ c => Strong c
  | .allT _ _ _ _ _ _ c => Strong c
  | .fresh _ _ _ _ _ _ c => Strong c
  | .betaT _ _ _ _ _ c => Strong c
  | .betaF _ _ _ _ _ c => Strong c
  | _ => True

theorem preserveExec {k : Nat} {C F : Frame} (p : StockReadyAll.SourceTree k F)
    (g : Env k C F) (h : Captured g) : Keeps (StockReadyAll.execStep p g) := by
  cases p
  case cut => exact ⟨rfl,h,h⟩
  case andT a b l r q K => exact ⟨(read g q h).2,h⟩
  case andF a b l r q L R => exact ⟨⟨trivial,trivial,h,h⟩,(read g q h).2⟩
  case fresh s a n f q _ K => exact ⟨h,(read g q h).2⟩
  case betaT s a t r q K => exact ⟨(read g q h).1,(read g q h).2,h⟩
  case betaF s a t r q K => exact ⟨rfl,(read g q h).2,h⟩
  case thin => exact pull g (by assumption) h
  case bot q => exact ⟨(read g q h).2,trivial⟩
  case ident a b q r => exact ⟨(read g q h).2,(read g r h).2⟩
  case clashE _ q => exact ⟨h,(read g q h).2⟩
  case impossible => exact ⟨h,trivial⟩
  case notT a r q K => exact ⟨rfl,(read g q h),h⟩
  case notF a r q K => exact ⟨rfl,(read g q h).2,h⟩
  case allT =>
    simp only [StockReadyAll.execStep,Keeps,Strong,Captured,Deep]
    exact ⟨rfl,(read g (by assumption) h).2,h⟩

theorem preserveArith {k : Nat} {C F : Frame} {x y : E}
    (p : Full.ILine k F x y) (g : Env k C F) (j : LineK k C x y)
    (h : Captured g) (hj : Cont j) : Keeps (StockReadyAll.arithStep p g j) := by
  cases p
  case hyp => exact ⟨(read g (by assumption) h).2,hj⟩
  case trans => exact ⟨h,h,hj⟩
  case add => exact ⟨h,h,hj⟩
  case mul => exact ⟨h,h,hj⟩
  all_goals first | exact ⟨h,hj⟩ | simpa only [StockReadyAll.arithStep,Keeps,Strong] using hj

theorem preserveLine {k : Nat} {C : Frame} {x y : E}
    (p : Full.ILine k C x y) (j : LineK k C x y)
    (hj : Cont j) : Keeps (StockReadyAll.retLineStep p j) := by
  cases j
  case use => exact ⟨True.intro,hj⟩
  case refute => simp only [StockReadyAll.retLineStep,Keeps]
  all_goals simpa only [StockReadyAll.retLineStep,Keeps,Strong,Cont] using hj

theorem viewDeep {k : Nat} {C : Frame} {m : Signed} (v : Value k C m)
    (safe : Deep v) :
    (match m, StockReadyAll.signedView v with
     | .pos _, w => Deep w.head.value
     | .neg _, w => Deep w.head.value) := by
  cases v
  case neutral => cases m <;> exact safe
  case castP z p => exact viewDeep p safe
  case castN z p => exact viewDeep p safe
  all_goals exact safe
termination_by structural v

theorem exposeT {k : Nat} {C : Frame} {r : Role} {a x b : E} {n : Nat}
    (p : Read C r (pos a)) (edge : rootBeta a = some x)
    (q : Value k C (neg b)) (rest : Zig rootBeta x b n) (ok : Deep q) :
    Keeps (StockReadyAll.exposeBetaT p edge q rest) := by
  unfold StockReadyAll.exposeBetaT
  obtain ⟨s,body,t,h0,h1⟩ := StockReadyAll.betaHead edge
  cases h0; cases h1
  exact ⟨True.intro,deep_lift _ _ ok⟩

theorem exposeF {k : Nat} {C : Frame} {r : Role} {a b y : E} {n : Nat}
    (p : Read C r (neg b)) (edge : rootBeta b = some y)
    (q : Value k C (pos a)) (rest : Zig rootBeta a y n) (ok : Deep q) :
    Keeps (StockReadyAll.exposeBetaF p edge q rest) := by
  unfold StockReadyAll.exposeBetaF
  obtain ⟨s,body,t,h0,h1⟩ := StockReadyAll.betaHead edge
  cases h0; cases h1
  exact ⟨deep_lift _ _ ok,True.intro⟩

theorem emitP {k : Nat} {C : Frame} {r : Role} {a : E}
    (p : StockReadyAll.PCore k C a) (q : Read C r (neg a)) (ok : Deep p.value) :
    Keeps (StockReadyAll.emitPosCore p q) := by
  cases p
  case pair x y u v => exact ⟨⟨deep_lift _ _ ok.2.2.1,trivial⟩,⟨deep_lift _ _ ok.2.2.2,trivial⟩⟩
  case family => exact ⟨rfl,trivial,captured_lift _ _ ok⟩
  case deny => exact ⟨True.intro,deep_lift _ _ ok⟩
  case line => simp only [StockReadyAll.emitPosCore,Keeps]

theorem emitN {k : Nat} {C : Frame} {r : Role} {a : E}
    (p : Read C r (pos a)) (q : StockReadyAll.NCore k C a) (ok : Deep q.value) :
    Keeps (StockReadyAll.emitNegCore p q) := by
  cases q
  case split => exact ⟨rfl,trivial,rfl,trivial,captured_lift _ _ (captured_lift _ _ ok)⟩
  case request => exact ⟨True.intro,deep_lift _ _ ok⟩
  case affirm => exact ⟨deep_lift _ _ ok,True.intro⟩
  case takeLine => simpa only [StockReadyAll.emitNegCore,Keeps,Strong,StockReadyAll.NCore.value,Deep] using ok
  case stop => simp only [StockReadyAll.emitNegCore,Keeps]

theorem coreP {k : Nat} {C : Frame} {r : Role} {a b : E} {n : Nat}
    (p : StockReadyAll.PCore k C a) (q : Read C r (neg b))
    (z : Zig rootBeta a b n) (ok : Deep p.value) :
    Keeps (StockReadyAll.coreToNeutral p q z) := by
  unfold StockReadyAll.coreToNeutral
  obtain ⟨⟨_,walk⟩,_⟩ := (StockReadyAll.reverseZig z).toRigid p.rigid
  cases walk
  case nil => exact emitP p q ok
  case cons => exact exposeF _ _ _ _ ok

theorem coreN {k : Nat} {C : Frame} {r : Role} {a b : E} {n : Nat}
    (p : Read C r (pos a)) (q : StockReadyAll.NCore k C b)
    (z : Zig rootBeta a b n) (ok : Deep q.value) :
    Keeps (StockReadyAll.neutralToCore p q z) := by
  unfold StockReadyAll.neutralToCore
  obtain ⟨⟨_,walk⟩,_⟩ := z.toRigid q.rigid
  cases walk
  case nil => exact emitN p q ok
  case cons => exact exposeT _ _ _ _ ok

theorem suspendedDenial {k : Nat} {C : Frame} {m : Signed} (p : Value k C m)
    (h : suspension p) : denial p = false := by
  cases p <;> first | rfl | exact False.elim h

theorem coreBoth {k : Nat} {C : Frame} {a : E}
    (p : StockReadyAll.PCore k C a) (q : StockReadyAll.NCore k C a)
    (okP : Deep p.value) (okQ : Deep q.value) :
    Keeps (StockReadyAll.coreToCore p q) := by
  cases p <;> cases q
  case pair.split a b u v F l r K g =>
    exact ⟨suspendedDenial u okP.1,okP.2.2.1,suspendedDenial v okP.2.1,okP.2.2.2,okQ⟩
  case family.request => exact ⟨nonDenialOfNegative _ ,okQ, okP⟩
  case deny.affirm => exact ⟨okQ,okP⟩
  case line.takeLine => simpa only [StockReadyAll.coreToCore,E.eq.noConfusion,E.noConfusion,id,Keeps,Strong,StockReadyAll.NCore.value,Deep] using okQ

theorem pathsBoth {k : Nat} {C : Frame} {p n : Role} {a b m : E} {i j : Nat}
    (x : Read C p (pos a)) (y : Read C n (neg b))
    (left : Path rootBeta a m i) (right : Path rootBeta b m j) :
    Keeps (StockReadyAll.neutralPaths (k:=k) x y left right) := by
  cases left
  case nil =>
    cases right
    case nil => trivial
    case cons => exact exposeF _ _ _ _ (by trivial)
  case cons => exact exposeT _ _ _ _ (by trivial)

theorem preserveHeads {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (p : StockReadyAll.PHead k C a) (q : StockReadyAll.NHead k C b) (z : Zig rootBeta a b n)
    (lp : Deep p.value) (lq : Deep q.value) : Keeps (StockReadyAll.heads p q z) := by
  cases p
  case suspend L g => exact ⟨rfl,lq,lp⟩
  case posOut => exact ⟨lq,lp⟩
  case specOut => exact ⟨lp,lq⟩
  case neutral hp =>
    cases q
    case neutral hn => exact pathsBoth hp hn _ _
    case negOut => exact ⟨lq.2,lp⟩
    case core => exact coreN _ _ _ lq
  case core cp =>
    cases q
    case neutral => exact coreP _ _ _ lp
    case negOut => exact ⟨lq.2,lp⟩
    case core cn =>
      unfold StockReadyAll.heads
      have h := StockReadyAll.rigidEq z cp.rigid cn.rigid
      cases h
      exact coreBoth cp cn lp lq

theorem preserve {k : Nat} {C : Frame} (c : StockReadyAll.Cmd k C) (ok : Strong c) :
    Keeps (StockReadyAll.step c) := by
  cases c
  case exec p g => exact preserveExec p g ok
  case arith p g j => exact preserveArith p g j ok.1 ok.2
  case retLine d j => exact preserveLine d j ok
  case play p q z => exact preserveHeads _ _ _ (viewDeep p ok.1) (viewDeep q ok.2)

def children {k : Nat} {C : Frame} (a : StockReadyAll.Action k C) :
    List (Σ F, StockReadyAll.Cmd k F) :=
  match a with
  | .go c => [⟨C,c⟩]
  | .andF _ _ _ _ _ l r => [⟨_,l⟩,⟨_,r⟩]
  | .andT _ _ _ _ _ c => [⟨_,c⟩]
  | .notT _ _ _ c => [⟨_,c⟩]
  | .notF _ _ _ c => [⟨_,c⟩]
  | .allT _ _ _ _ _ _ c => [⟨_,c⟩]
  | .fresh _ _ _ _ _ _ c => [⟨_,c⟩]
  | .betaT _ _ _ _ _ c => [⟨_,c⟩]
  | .betaF _ _ _ _ _ c => [⟨_,c⟩]
  | _ => []

theorem keepsMember {k : Nat} {C D : Frame} (a : StockReadyAll.Action k C)
    (x : StockReadyAll.Cmd k D) (safe : Keeps a) (m : ⟨D,x⟩ ∈ children a) : Strong x := by
  cases a <;> simp only [children,List.mem_cons,List.not_mem_nil,or_false] at m
  case andF =>
    rcases m with e|e
    · cases e; exact safe.1
    · cases e; exact safe.2
  all_goals first | contradiction | cases m; exact safe

/-- Exact output roster of the current source command contains the
chosen next command. This includes both proof arms; a bad selector
proves membership of its one chosen arm rather than rebuilding it. -/
inductive Actual {k : Nat} : {C : Frame} → StockReadyAll.Cmd k C → Prop where
  | seed {F : Frame} (p : StockReadyAll.SourceTree k F) : Actual (StockReadyAll.kickoff p)
  | next {C D : Frame} {old : StockReadyAll.Cmd k C} {new : StockReadyAll.Cmd k D} :
      Actual old → ⟨D,new⟩ ∈ children (StockReadyAll.step old) → Actual new

theorem reached {k : Nat} {C : Frame} {c : StockReadyAll.Cmd k C} (h : Actual c) : Strong c := by
  induction h with
  | seed _ => exact seed _
  | next _ h ih => exact keepsMember _ _ (preserve _ ih) h

#print axioms captured_lift
#print axioms weakGood
#print axioms preserve
#print axioms reached
end StockLazySourceSafe
