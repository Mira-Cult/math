import GradedClocks.Internal.ApertureTierDelivery

/-! The independent clock with maximum colour 1 presents the two-colour
clock. Only wire menus need reindexing. Blank may occur with different
multiplicity, so the comparison concerns successor sets, not literal
equality of indexed trees. -/
namespace Aperture.TwoColour

def bit : Bool → Nat
  | false => 0
  | true => 1

def link : Link → Graded.Link
  | .shift k => .shift k
  | .lift false l => .lift none (link l)
  | .lift true l => .lift (some 0) (link l)
  | .wrongPin l => .lift (some 1) (link l)

theorem get (l : Link) (r b : Bool) (i : Nat) :
    (link l).get r (bit b) i = l.get r b i := by
  induction l generalizing i with
  | shift => rfl
  | lift p l ih => cases p <;> cases b <;> cases i <;> simp [link,bit,Link.get,Graded.Link.get,← ih]
  | wrongPin l ih => cases b <;> cases i <;> simp [link,bit,Link.get,Graded.Link.get,← ih]

theorem gap (z : Nat) : link (Aperture.gap z) = Graded.gap z := by
  induction z <;> simp_all [Aperture.gap,Graded.gap,link]

mutual
def box (x : V) : Graded.V :=
  match x with
  | .dot => .dot
  | .endMark => .endMark
  | .gate f => .gate (box f)
  | .tag c i u => .tag (bit c) i (box u)
  | .clos p l => .clos p (boxes l)
  | .arr u v z r f => .arr u v z r (box f)
  | .pair u z r f => .pair u z r (box f)
  | .num n b => .num n b
  | .iter n f => .iter n (box f)
  | .guard h m r f => .guard h (link m) r (box f)

def boxes : List V → List Graded.V
  | [] => []
  | x::xs => box x :: boxes xs
end

theorem boxesMap (l : List V) : boxes l = l.map box := by
  induction l <;> simp_all [boxes]

def op : I → Graded.I
  | .launch => .launch
  | .build p l => .build p (l.map box)
  | .second p l => .second p (l.map box)
  | .call f => .call (box f)
  | .opening => .opening
  | .unseal => .unseal
  | .transport h m r => .transport h (link m) r
  | .wire u z r => .wire u z r
  | .loop n f => .loop n (box f)
  | .observe => .observe
  | .ask f => .ask (box f)

def state : State Nat Nat → Graded.State Nat Nat
  | .blocked => .blocked
  | .run x k => .run (box x) (k.map op)

theorem atomMap (x : V) :
    Graded.atom (box x) = (atom x).map (fun (c,i,u) => (bit c,i,box u)) := by
  cases x with
  | guard h m r f =>
    simp only [box,atom,Graded.atom,atomMap f]
    cases atom f with
    | none => rfl
    | some a =>
      obtain ⟨c,i,u⟩ := a
      simp only [Option.map,Option.bind_eq_bind,Option.bind_some,get]
      cases m.get r c i with
      | none => rfl
      | some j =>
        cases c with
        | false => rfl
        | true =>
          simp only [show bit true - 1 = bit false from rfl,get]
          cases m.get r false 0 <;> simp [bit]
          split <;> rfl
  | _ => rfl
termination_by x

theorem savedMap (x : V) : Graded.saved (box x) = saved x := by cases x <;> rfl

theorem hitMap (d z : Nat) (x : V) (r c : Bool) (k : List I) :
    state (hit d z r c x k) = Graded.hit d z r (bit c) (box x) (k.map op) := by
  unfold hit Graded.hit
  rw [show Graded.wrap d (box x) = box (wrap d x) from rfl, atomMap]
  cases r <;> cases c <;> cases z <;> try rfl
  all_goals
    cases atom (wrap d x) with
    | none => rfl
    | some a =>
      obtain ⟨b,i,u⟩ := a
      cases b <;> simp [savedMap,bit] <;> try rfl
      all_goals split <;> try rfl
      all_goals split <;> rfl

def decision : Decision Nat → Graded.Decision Nat
  | .blank => .blank
  | .hit c => .hit (bit c)
  | .arrow x y => .arrow x y
  | .paired z => .paired z

def action : Action Nat Nat → Graded.Action Nat Nat
  | .pick i => .pick i
  | .bind p => .bind p
  | .feed p q => .feed p q
  | .seal p w => .seal p w
  | .replay p => .replay p

theorem select (d p l a) :
    (Graded.clock 1 d).select p l a = action ((clock d).select p l a) := by
  cases p with
  | zero => rfl
  | succ n =>
    simp only [clock,Graded.clock]
    generalize a % 5 = t
    match t with
    | 0 | 1 | 2 | 3 | _+4 => rfl

def encode : Nat → Nat → Nat
  | 0, a => a % 3
  | _+1, a => match a % 5 with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 1
    | _ => 2

def decode : Nat → Nat → Nat
  | _, 0 => 0
  | 0, a+1 => (a % 2)+1
  | _+1, 1 => 3
  | _+1, 2 => 4
  | _+1, a+3 => (a % 2)+1

theorem encoded (d w a) :
    (Graded.clock 1 d).decide w (encode w a) = decision ((clock d).decide w a) := by
  cases w with
  | zero =>
    simp only [clock,Graded.clock,encode,ite_true]
    have h := Nat.mod_lt a (by decide : 0 < 3)
    generalize a % 3 = t at h ⊢
    match t with
    | 0 | 1 | 2 => rfl
    | _+3 => omega
  | succ n =>
    simp only [clock,Graded.clock,encode,Nat.succ_ne_zero,ite_false]
    have h := Nat.mod_lt a (by decide : 0 < 5)
    generalize a % 5 = t at h ⊢
    match t with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _+5 => omega

theorem decoded (d w a) :
    (Graded.clock 1 d).decide w a = decision ((clock d).decide w (decode w a)) := by
  have two (n : Nat) : n%2 = 0 ∨ n%2 = 1 := by omega
  match w,a with
  | 0,0 | _+1,0 | _+1,1 | _+1,2 => rfl
  | 0,a+1 | _+1,a+3 =>
    simp only [clock,Graded.clock,decode]
    rcases two a with h|h <;> rw [h] <;> rfl

def up : I → Nat → Nat
  | .wire w _ _, a => encode w a
  | _, a => a

def down : I → Nat → Nat
  | .wire w _ _, a => decode w a
  | _, a => a

def Agree (d : Nat) : I → Nat → Nat → Prop
  | .wire w _ _, a,b => (Graded.clock 1 d).decide w b = decision ((clock d).decide w a)
  | _, a,b => b = a

theorem agreeUp (d : Nat) (o : I) (a : Nat) : Agree d o a (up o a) := by
  cases o <;> first | rfl | exact encoded _ _ _

theorem agreeDown (d : Nat) (o : I) (a : Nat) : Agree d o (down o a) a := by
  cases o <;> first | rfl | exact decoded _ _ _

theorem sync {d : Nat} (o : I) (x : V) (k : List I) {a b : Nat} (h : Agree d o a b) :
    state (step (clock d) x k a o) =
    Graded.step (Graded.clock 1 d) (box x) (k.map op) b (op o) := by
  cases o with
  | launch => change b = a at h; subst b; rfl
  | ask => change b = a at h; subst b; rfl
  | build p l =>
    change b = a at h; subst b
    simp only [op,step,Graded.step,List.length_map,select]
    cases (clock d).select p l.length a with
    | pick i =>
      simp only [action,pick,Graded.pick,List.getElem?_map]
      cases l[i]? <;> rfl
    | bind => simp [state,wrap,box,boxesMap,action,clock,Graded.clock,Graded.wrap,link]
    | replay => simp [state,action,op,gap,clock,Graded.clock]
    | _ => rfl
  | wire w z r =>
    simp only [Agree] at h
    simp only [op,step,Graded.step,h]
    cases (clock d).decide w a with
    | blank => simp [decision,state,box,gap,clock,Graded.clock]
    | hit c => exact hitMap d z x r c k
    | _ => rfl
  | call f =>
    cases f with
    | guard n _ _ _ => cases n <;> rfl
    | clos => simp [state,box,boxesMap,step,Graded.step,op]
    | _ => rfl
  | opening =>
    cases x with
    | guard n _ _ _ => cases n <;> rfl
    | num _ first => cases first <;> rfl
    | clos p l =>
      simp [step,Graded.step,state,box,boxesMap,op,clock,Graded.clock,List.map_map,
        Function.comp_def,link]
    | _ => rfl
  | observe =>
    simp only [step,Graded.step,op,show (clock d).d = d from rfl,
      show (Graded.clock 1 d).d = d from rfl,
      show Graded.wrap d (box x) = box (wrap d x) from rfl,atomMap]
    cases atom (wrap d x) with
    | none => rfl
    | some v =>
      obtain ⟨c,i,u⟩ := v
      cases c <;> cases i <;> cases u <;> rfl
  | loop n => cases n <;> rfl
  | _ => rfl

theorem syncUp (d : Nat) (o : I) (x : V) (k : List I) (a : Nat) :
    state (step (clock d) x k a o) =
      Graded.step (Graded.clock 1 d) (box x) (k.map op) (up o a) (op o) :=
  sync o x k (agreeUp _ _ _)

theorem syncDown (d : Nat) (o : I) (x : V) (k : List I) (a : Nat) :
    state (step (clock d) x k (down o a) o) =
      Graded.step (Graded.clock 1 d) (box x) (k.map op) a (op o) :=
  sync o x k (agreeDown _ _ _)

theorem upZero (o : I) : up o 0 = 0 := by
  cases o <;> try rfl
  case wire w _ _ => cases w <;> rfl

theorem downZero (o : I) : down o 0 = 0 := by
  cases o <;> rfl

theorem prompt (o : I) : Graded.prompt (op o) = Aperture.prompt o := by cases o <;> rfl

open Tree

def Mutual (x y : Tree Nat) := x ≼ y ∧ y ≼ x

theorem compare {d : Nat} {s : State Nat Nat} (full : Bool) (p : Stops (clock d) s)
    (q : Acc (Graded.Edge (Graded.clock 1 d)) (state s)) :
    Mutual (branch (fun o => full || Aperture.prompt o) s (accessible p))
      (Graded.branch (fun o => full || Graded.prompt o) (state s) q) := by
  induction p with
  | blocked =>
    generalize accessible (Stops.blocked (R:=clock d)) = h
    cases h; cases q; exact ⟨trivial,trivial⟩
  | done x =>
    generalize accessible (Stops.done (R:=clock d) x) = h
    cases h; cases q; exact ⟨trivial,trivial⟩
  | @next x k o all ih =>
    let F := fun i => full || Aperture.prompt i
    let G := fun i => full || Graded.prompt i
    let f := fun a => branch F _ (accessible (all a))
    let h := fun b => Graded.branch G _ (q.inv (.move (box x) (k.map op) (op o) b))
    have pair (a b : Nat) (e : Agree d o a b) : Mutual (f a) (h b) := by
      unfold h
      generalize q.inv (.move (box x) (k.map op) (op o) b) = r
      revert r
      rw [← sync o x k e]
      exact ih a
    change Mutual (branch F (.run x (o::k)) _)
      (Graded.branch G (.run (box x) (op o :: k.map op)) q)
    rw [unfoldBranch,Graded.unfoldBranch G _ _ _ q]
    change Mutual (if F o then .node f else f 0) (if G (op o) then .node h else h 0)
    rw [show G (op o) = F o by simp [G,F,prompt]]
    split
    · exact ⟨fun a => ⟨_,(pair a _ (agreeUp _ _ a)).1⟩,
        fun b => ⟨_,(pair _ b (agreeDown _ _ b)).2⟩⟩
    · simpa only [upZero] using pair 0 _ (agreeUp _ _ 0)

theorem caps (d : Nat) (full : Bool) :
    cap d full ≼ Graded.cap 1 d full ∧ Graded.cap 1 d full ≼ cap d full :=
  compare full (clockStops d) (Graded.accessible (Graded.clockStops 1 d))

theorem joins {x y u v : Tree Nat} (h : x ≼ y) (q : u ≼ v) : join x u ≼ join y v := by
  intro a
  refine ⟨a,?_⟩
  dsimp only
  split <;> assumption

theorem stages (d : Nat) (full : Bool) :
    Q full d ≼ Graded.Q 1 full d ∧ Graded.Q 1 full d ≼ Q full d := by
  induction d with
  | zero => exact caps 0 full
  | succ d ih =>
    have c := caps (d+1) full
    exact ⟨joins ih.1 c.1,joins ih.2 c.2⟩

theorem endMark (x : V) (d : Nat) :
    Graded.Delivered d (box x) ↔ atom (wrap d x) = some (false,0,.endMark) := by
  unfold Graded.Delivered
  rw [show Graded.wrap d (box x) = box (wrap d x) from rfl,atomMap]
  cases atom (wrap d x) with
  | none => simp
  | some y =>
    obtain ⟨c,i,u⟩ := y
    cases c <;> cases i <;> cases u <;> simp [box,bit]

theorem back {d : Nat} {s : State Nat Nat} {t : Graded.State Nat Nat} {es}
    (run : Graded.Trace (Graded.clock 1 d) Graded.clockLabel (state s) es t) :
    ∃ x xs, t = state x ∧ Trace (clock d) clockLabel s xs x ∧
      xs.map Event.external = es.map Event.external ∧ xs.length = es.length ∧
      xs.flatMap Event.answers = es.flatMap Event.answers := by
  generalize eq : state s = u at run
  induction run generalizing s with
  | nil => exact ⟨s,[],eq.symm,.nil _,rfl,rfl,rfl⟩
  | @cons x k o a es t rest ih =>
    cases s with
    | blocked => contradiction
    | run y l =>
      cases l with
      | nil => simp [state] at eq
      | cons z l =>
        simp only [state,List.map_cons,Graded.State.run.injEq,List.cons.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        obtain ⟨u,xs,et,h,e,m,f⟩ := ih (syncDown d z y l a)
        refine ⟨_,_,et,.cons h,?_,by simp [m],?_⟩
        · simp only [List.map_cons,e]; cases z <;> rfl
        · simp only [List.flatMap_cons,f]; cases z <;> rfl

theorem terminal {d : Nat} {x : Graded.V} {es}
    (run : Graded.Trace (Graded.clock 1 d) Graded.clockLabel Graded.start es (.run x []))
    (ok : Graded.Delivered d x) :
    ∃ y xs, x = box y ∧ Trace (clock d) clockLabel start xs (.run y []) ∧
      atom (wrap d y) = some (false,0,.endMark) ∧
      xs.map Event.external = es.map Event.external ∧ xs.length = es.length ∧
      xs.flatMap Event.answers = es.flatMap Event.answers := by
  obtain ⟨s,xs,e,t,h⟩ := back (s:=start) run
  cases s with
  | blocked => contradiction
  | run y k =>
    cases k with
    | nil =>
      have eq := (Graded.State.run.inj e).1
      exact ⟨y,xs,eq,t,(endMark y d).mp (eq ▸ ok),h⟩
    | cons => simp [state] at e

theorem forward {d : Nat} {s t : State Nat Nat} {es}
    (run : Trace (clock d) clockLabel s es t) :
    ∃ xs, Graded.Trace (Graded.clock 1 d) Graded.clockLabel (state s) xs (state t) ∧
      xs.map Event.external = es.map Event.external ∧ xs.length = es.length ∧
      xs.flatMap Event.answers = es.flatMap Event.answers := by
  induction run with
  | nil => exact ⟨[],.nil _,rfl,rfl,rfl⟩
  | @cons x k o a es t rest ih =>
    obtain ⟨xs,h,he,hl,ha⟩ := ih
    rw [syncUp] at h
    refine ⟨_,.cons h,?_,by simp [hl],?_⟩
    · simp only [List.map_cons,he]; cases o <;> rfl
    · simp only [List.flatMap_cons,ha]; cases o <;> rfl

theorem forwardTerminal {d : Nat} {x : V} {es}
    (run : Trace (clock d) clockLabel start es (.run x []))
    (ok : atom (wrap d x) = some (false,0,.endMark)) :
    ∃ xs, Graded.Trace (Graded.clock 1 d) Graded.clockLabel Graded.start xs (.run (box x) []) ∧
      Graded.Delivered d (box x) ∧
      xs.map Event.external = es.map Event.external ∧ xs.length = es.length ∧
      xs.flatMap Event.answers = es.flatMap Event.answers := by
  obtain ⟨xs,h,he,hl,ha⟩ := forward run
  exact ⟨xs,h,(endMark x d).mpr ok,he,hl,ha⟩

theorem common (full : Bool) (t : Tree Nat) :
    (∀ d, cap d full ≼ t) ↔ ∀ d, Graded.cap 1 d full ≼ t :=
  ⟨fun h d => Tree.trans (caps d full).2 (h d),fun h d => Tree.trans (caps d full).1 (h d)⟩

theorem stageCommon (full : Bool) (t : Tree Nat) :
    (∀ d, Q full d ≼ t) ↔ ∀ d, Graded.Q 1 full d ≼ t :=
  ⟨fun h d => Tree.trans (stages d full).2 (h d),fun h d => Tree.trans (stages d full).1 (h d)⟩
end Aperture.TwoColour
