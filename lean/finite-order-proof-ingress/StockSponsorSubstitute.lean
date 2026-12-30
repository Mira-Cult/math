import StockSponsorStack

/-!
**Search terms** · substitution cost | static syntax bound | primitive
recursion over a word | frame preservation | lexical captures

Two ticks per syntax node suffice. The bound is deliberately coarse:
the input word dominates this cost even when deposits are shared by
multiple occurrences. No size bound on a *filled result* is required.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Number
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRScaffold
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectNode inspectVec
  matchTag matchTagRun valueRun unaryExact)
open StockIndexedUnifiedPRSourceArena (vecInjective nodeEq)
open StockIndexedUnifiedPRTable (triLower)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact)
open StockIndexedSourcePRSubst (four runFour)
open StockIndexedUnifiedPRArithmetic renaming unary → node1
open StockIndexedUnifiedPRTableAt (three run3 runThree)

variable {m : Nat}


variable {a b c i j : Nat}

def To (a b : Nat) (n : Nat) :=
  ∃ k, k ≤ n ∧ walk (unary tick) a k = b

theorem To.mono (p : To a b i) (h : i ≤ j) : To a b j := by
  obtain ⟨k,e,t⟩ := p
  exact ⟨k,Nat.le_trans e h,t⟩

theorem To.thenDo (p : To a b i) (q : To b c j) : To a c (i+j) := by
  obtain ⟨n,e,r⟩ := p
  obtain ⟨k,h,t⟩ := q
  have seq : walk (unary tick) a (n+k) = walk (unary tick) b k := by
    clear h t
    induction k with
    | zero => exact r
    | succ k ih => exact congrArg (unary tick) ih
  exact ⟨n+k,Nat.add_le_add e h,seq.trans t⟩

theorem To.pre (p : To b c i) (e : unary tick a = b) : To a c (i+1) := by
  obtain ⟨n,h,w⟩ := p
  exact ⟨n+1,Nat.succ_le_succ h,by rw [← walkAfterFirst,e,w]⟩

theorem To.post (p : To a b i) (e : unary tick b = c) : To a c (i+1) := by
  obtain ⟨n,h,w⟩ := p
  exact ⟨n+1,Nat.succ_le_succ h,by rw [walk,w,e]⟩

theorem To.single (e : unary tick a = b) (h : 0 < i) : To a b i := ⟨1,h,e⟩

def Sub (x : Nat) (g : Store) (r d : List Nat) (out : Nat) :=
  To (state (job x (store g)::r) d) (state r (out::d)) (2*x)

theorem to_job (x g : Nat) (r d : List Nat) :
    unary tick (state (job x g :: r) d) = goTo x g (vec r) (vec d) := by
  rw [step]
  simp [action,job,inspectNode]

theorem tail_vec (x : Nat) (d : List Nat) : tail (vec (x::d)) = vec d := tail_add _ _

theorem fork_work {x y X Y tag : Nat} {g : Store} {r d : List Nat}
    (op : Nat)
    (l : Sub x g (job y (store g)::op::r) d X)
    (t : Sub y g (op::r) (X::d) Y)
    (ini : goTo a (store g) (vec r) (vec d) =
      state (job x (store g)::job y (store g)::op::r) d)
    (endAt : unary tick (state (op::r) (Y::X::d)) = state r (tag::d))
    (small : x+y+1 ≤ a) : Sub a g r d tag := by
  unfold Sub at *
  exact (((l.thenDo t).pre ((to_job ..).trans ini)).post endAt).mono (by omega)

theorem single_work {x X tag : Nat} {g : Store} {r d : List Nat}
    (op : Nat) (l : Sub x g (op::r) d X)
    (ini : goTo a (store g) (vec r) (vec d) = state (job x (store g)::op::r) d)
    (endAt : unary tick (state (op::r) (X::d)) = state r (tag::d))
    (small : x+1 ≤ a) : Sub a g r d tag := by
  unfold Sub at *
  exact ((l.pre ((to_job ..).trans ini)).post endAt).mono (by omega)

theorem immediate {x tag : Nat} {g : Store} {r d : List Nat}
    (ini : goTo x (store g) (vec r) (vec d) = state r (tag::d)) (h : x ≠ 0) :
    Sub x g r d tag :=
  To.single ((to_job ..).trans ini) (by omega)

theorem arg_sub (x : Arg) (g : Store) (r d : List Nat) :
    Sub (arg x) g r d (value (x.fill g)) := by
  cases x with
  | slot i =>
    apply immediate _ (by rw [arg]; exact node_pos)
    simp [arg,goTo,inspectNode,lookup,Arg.fill]; rfl
  | unit =>
    apply immediate _ (by rw [arg]; exact node_pos)
    simp [arg,goTo,inspectNode]; rfl
  | pair x y =>
    apply fork_work (nodeCode 1 []) (arg_sub x g _ _) (arg_sub y g _ _)
    · simp [arg,goTo,inspectNode]; rfl
    · simp [step,action,inspectNode,inspectVec,tail_vec]; rfl
    · exact two_lower ..
  | fn p =>
    apply immediate _ (by rw [arg]; exact node_pos)
    simp [arg,goTo,inspectNode]; rfl
  | one p x =>
    apply single_work (nodeCode 2 [plan p]) (arg_sub x g _ _)
    · simp [arg,goTo,inspectNode]; rfl
    · simp [step,action,inspectNode,inspectVec,tail_vec]; rfl
    · rw [arg]; have := two_lower 4 (plan p) (arg x); omega
  | two p x y =>
    apply fork_work (nodeCode 3 [plan p]) (arg_sub x g _ _) (arg_sub y g _ _)
    · simp [arg,goTo,inspectNode]; rfl
    · simp [step,action,inspectNode,inspectVec,tail_vec]; rfl
    · rw [arg]; have := three_lower 5 (plan p) (arg x) (arg y); omega
termination_by structural x

theorem plan_sub (p : Plan) (g : Store) (r d : List Nat) :
    Sub (plan p) g r d (bill (p.fill g)) := by
  cases p with
  | stop =>
    apply immediate _ (by rw [plan]; exact node_pos)
    simp [plan,goTo,inspectNode]; rfl
  | reserve p =>
    apply single_work (nodeCode 4 []) (plan_sub p g _ _)
    · simp [plan,goTo,inspectNode]; rfl
    · simp [step,action,inspectNode,inspectVec,tail_vec]; rfl
    · exact one_lower ..
  | both b p q =>
    apply fork_work (nodeCode 5 [b.toNat]) (plan_sub p g _ _) (plan_sub q g _ _)
    · simp [plan,goTo,inspectNode]; rfl
    · simp [step,action,inspectNode,inspectVec,tail_vec]; rfl
    · rw [plan]; have := three_lower 8 b.toNat (plan p) (plan q); omega
  | use f x =>
    apply fork_work (nodeCode 6 []) (arg_sub f g _ _) (arg_sub x g _ _)
    · simp [plan,goTo,inspectNode]; rfl
    · simp [step,action,inspectNode,inspectVec,tail_vec]; rfl
    · exact two_lower ..
  | push x p =>
    let op := nodeCode 7 [plan p,store g]
    have ex := arg_sub x g (op::r) d
    have ep := plan_sub p (x.fill g::g) r d
    have a : unary tick (state (job (plan (.push x p)) (store g)::r) d) =
        state (job (arg x) (store g)::op::r) d := by
      simp [to_job,goTo,plan,inspectNode]; rfl
    have e : unary tick (state (op::r) (value (x.fill g)::d)) =
        state (job (plan p) (store (x.fill g::g))::r) d := by
      simp [step,action,op,inspectNode,inspectVec,tail_vec]; rfl
    unfold Sub at *
    exact (((ex.pre a).post e).thenDo ep).mono
      (by rw [plan]; have := two_lower 10 (arg x) (plan p); omega)
  | route is p =>
    have w := plan_sub p (is.map (get g)) r d
    have e : unary tick (state (job (plan (.route is p)) (store g)::r) d) =
        state (job (plan p) (store (is.map (get g)))::r) d := by
      simp [to_job,goTo,plan,inspectNode,selected_exact]; rfl
    unfold Sub at *
    exact (w.pre e).mono (by rw [plan]; have := two_lower 11 (vec is) (plan p); omega)
  | split p =>
    cases g with
    | nil =>
      apply immediate _ (by rw [plan]; exact node_pos)
      simp [goTo,plan,inspectNode,store_vec,inspectVec]; rfl
    | cons v g =>
      cases v with
      | unit | fn =>
        apply immediate _ (by rw [plan]; exact node_pos)
        simp [goTo,plan,inspectNode,store_vec,inspectVec,value]; rfl
      | pair x y =>
        have w := plan_sub p (x::y::g) r d
        have e : unary tick (state (job (plan (.split p)) (store (.pair x y::g))::r) d) =
            state (job (plan p) (store (x::y::g))::r) d := by
          simp [to_job,goTo,plan,inspectNode,store_vec,inspectVec,tail_vec,value]; rfl
        unfold Sub at *
        exact (w.pre e).mono (by rw [plan]; have := one_lower 12 (plan p); omega)
termination_by structural p

#print axioms arg_sub
#print axioms plan_sub

end StockSponsor.Number
