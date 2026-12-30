import NativeSemanticSafeLift
namespace NativeLazyReceipt.Semantic
set_option maxHeartbeats 1000000

/-- Active-game extension, not a full pointed homomorphism:
    already-active old actors preserve their action on old inputs;
    an absent root with admitted children and nonleaf right child
    remains absent. The latter protects terminal successors. -/
structure Extension (M N : Carrier) : Prop where
  incl : ∀ t, M t → N t
  preserve : ∀ {a b t z}, M (.pair a b) → M t → F M a b t z → F N a b t z
  terminal : ∀ {a b}, M a → M b → ¬ M (.pair a b) → b ≠ .leaf → ¬ N (.pair a b)

theorem Extension.refl (M : Carrier) : Extension M M :=
  ⟨fun _ h => h,fun _ _ h => h,fun _ _ h _ => h⟩

theorem Extension.trans {M N P : Carrier} (e : Extension M N) (f : Extension N P) :
    Extension M P := by
  exact ⟨fun t h => f.incl t (e.incl t h),
    fun ha ht h => f.preserve (e.incl _ ha) (e.incl _ ht) (e.preserve ha ht h),
    fun ha hb h ne => f.terminal (e.incl _ ha) (e.incl _ hb) (e.terminal ha hb h ne) ne⟩

theorem F.pure_lift {M : Carrier} {reserve a b t z : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf))
    (h : F M a b t z) (ha : M a) (hb : M b) (ht : M t)
    (hreg : NTerm.pair a b ≠ NTerm.pair reserve .leaf) :
    F (Lift M (.pair reserve .leaf)) a b t z := by
  induction h with
  | inactive h =>
    apply F.inactive
    unfold Lift
    rw [project_pair_ne hreg,project_old G.down hi ha,project_old G.down hi hb]
    exact h
  | leaf h => exact .leaf (old_member_lift G.down hi h)
  | @node a b x y u v z h hx hy hz ix iy iz =>
    obtain ⟨hxm,hym⟩ := G.down x y ht
    have hu := hx.member hxm
    have hv := hy.member hym
    have hne : NTerm.pair u v ≠ NTerm.pair reserve .leaf := by
      intro eq
      injection eq with _ ev
      exact hy.active_nonleaf h ev
    exact .node (old_member_lift G.down hi h) (ix ha hb hxm hreg) (iy ha hb hym hreg)
      (iz hu hv h hne)

theorem Extension.safe_lift {M : Carrier} {reserve : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) :
    Extension M (Lift M (.pair reserve .leaf)) := by
  refine ⟨fun _ h => old_member_lift G.down hi h,?_,?_⟩
  · intro a b t z ha ht h
    have reg : NTerm.pair a b ≠ NTerm.pair reserve .leaf := fun e => hi (e ▸ ha)
    exact F.pure_lift G hi h (G.down a b ha).1 (G.down a b ha).2 ht reg
  · intro a b ha hb h ne
    have reg : NTerm.pair a b ≠ NTerm.pair reserve .leaf := by
      intro e
      injection e with _ eb
      exact ne eb
    unfold Lift
    rw [project_pair_ne reg,project_old G.down hi ha,project_old G.down hi hb]
    exact h

def Chain (M : Nat → Carrier) : Prop := ∀ n, Extension (M n) (M (n+1))
def Union (M : Nat → Carrier) : Carrier := fun t => ∃ n, M n t

theorem Chain.extension {M : Nat → Carrier} (C : Chain M) {n m : Nat} (h : n ≤ m) :
    Extension (M n) (M m) := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact Extension.refl _
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact Extension.refl _
    · exact (ih (by omega)).trans (C m)

theorem Chain.finite_cover {M : Nat → Carrier} (C : Chain M) (ts : List NTerm) :
    ∃ n, ∀ t, t ∈ ts → Union M t → M n t := by
  classical
  induction ts with
  | nil => exact ⟨0,fun _ h => False.elim (by cases h)⟩
  | cons t ts ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases e : Union M t
    · obtain ⟨m,hm⟩ := e
      refine ⟨max m n,?_⟩
      intro s hs hu
      cases List.mem_cons.mp hs with
      | inl eq =>
        subst s
        exact (C.extension (Nat.le_max_left _ _)).incl t hm
      | inr ht => exact (C.extension (Nat.le_max_right _ _)).incl s (hn s ht hu)
    · refine ⟨n,?_⟩
      intro s hs hu
      cases List.mem_cons.mp hs with
      | inl eq => subst s; exact False.elim (e hu)
      | inr ht => exact hn s ht hu

theorem Chain.terminal_union {M : Nat → Carrier} (C : Chain M) {n a b}
    (ha : M n a) (hb : M n b) (hi : ¬ M n (.pair a b)) (hne : b ≠ .leaf) :
    ¬ Union M (.pair a b) := by
  rintro ⟨m,hm⟩
  by_cases e : n≤m
  · exact (C.extension e).terminal ha hb hi hne hm
  · exact hi ((C.extension (m:=n) (by omega)).incl _ hm)

theorem Chain.union_down {M : Nat → Carrier} (goods : ∀ n, Good (M n)) : Down (Union M) := by
  intro a b h
  obtain ⟨n,hn⟩ := h
  exact ⟨⟨n,(goods n).down a b hn |>.1⟩,⟨n,(goods n).down a b hn |>.2⟩⟩

theorem F.to_direct_union {M : Nat → Carrier} (C : Chain M) (Gs : ∀ n, Good (M n))
    {n : Nat} {a b t z : NTerm} (h : F (M n) a b t z)
    (ha : M n a) (hb : M n b) (ht : M n t)
    (persist : ¬ M n (.pair a b) → ¬ Union M (.pair a b)) :
    F (Union M) a b t z := by
  induction h with
  | inactive h => exact .inactive (persist h)
  | leaf h => exact .leaf ⟨n,h⟩
  | @node a b x y u v z h hx hy hz ix iy iz =>
    obtain ⟨hxm,hym⟩ := (Gs n).down x y ht
    have hu := hx.member hxm
    have hv := hy.member hym
    exact .node ⟨n,h⟩ (ix ha hb hxm persist) (iy ha hb hym persist)
      (iz hu hv h (fun hf => C.terminal_union hu hv hf (hy.active_nonleaf h)))

theorem Extension.into_union {M : Nat → Carrier} (C : Chain M) (Gs : ∀ n, Good (M n))
    (n : Nat) : Extension (M n) (Union M) := by
  refine ⟨fun t h => ⟨n,h⟩,?_,?_⟩
  · intro a b t z ha ht h
    exact F.to_direct_union C Gs h ((Gs n).down a b ha).1 ((Gs n).down a b ha).2 ht
      (fun hf => False.elim (hf ha))
  · intro a b ha hb hi hne
    exact C.terminal_union ha hb hi hne

theorem F.union_total {M : Nat → Carrier} (C : Chain M) (Gs : ∀ n, Good (M n))
    {a b t : NTerm} (ht : Union M t) : ∃ z, F (Union M) a b t z ∧ Union M z := by
  classical
  by_cases act : Union M (.pair a b)
  · obtain ⟨n,hn⟩ := C.finite_cover [.pair a b,t]
    have hm := hn (.pair a b) (by simp) act
    have htm := hn t (by simp) ht
    obtain ⟨z,hz,hzm⟩ := F.total (Gs n).down (Gs n).wf (a,b) t htm
    exact ⟨z,(Extension.into_union C Gs n).preserve hm htm hz,⟨n,hzm⟩⟩
  · exact ⟨t,.inactive act,ht⟩

theorem F.from_direct_union {M : Nat → Carrier} (C : Chain M) (Gs : ∀ n, Good (M n))
    {n : Nat} {a b t z : NTerm} (h : F (Union M) a b t z)
    (ha : M n a) (hb : M n b) (ht : M n t)
    (active : Union M (.pair a b) → M n (.pair a b)) :
    F (M n) a b t z := by
  obtain ⟨z',hz',_⟩ := F.total (Gs n).down (Gs n).wf (a,b) t ht
  have h' := F.to_direct_union C Gs hz' ha hb ht (fun hf hu => hf (active hu))
  have eq := F.det h' h
  rw [eq] at hz'
  exact hz'

theorem Extension.union_reflect {M : Nat → Carrier} (C : Chain M) (Gs : ∀ n, Good (M n)) :
    Reflect (Union M) := by
  intro a b x y u v ha hb hx hy fx fy hi hv
  obtain ⟨n,hn⟩ := C.finite_cover [a,b,x,y,.pair a b,.pair u v]
  have ham := hn a (by simp) ha
  have hbm := hn b (by simp) hb
  have hxm := hn x (by simp) hx
  have hym := hn y (by simp) hy
  have act := hn (.pair a b) (by simp)
  have f1 := F.from_direct_union C Gs fx ham hbm hxm act
  have f2 := F.from_direct_union C Gs fy ham hbm hym act
  exact (Gs n).reflect ham hbm hxm hym f1 f2 (fun p => hi ⟨n,p⟩)
    (hn (.pair u v) (by simp) hv)

theorem Extension.union_ld {M : Nat → Carrier} (C : Chain M) (Gs : ∀ n, Good (M n)) :
    LD (Union M) := by
  intro a b x y t u v w p z ha hb hx hy ht fx fy fw fp fz
  obtain ⟨n,hn⟩ := C.finite_cover [a,b,x,y,t,u,v,w,p,.pair a b,.pair x y,.pair u v]
  have am := hn a (by simp) ha
  have bm := hn b (by simp) hb
  have xm := hn x (by simp) hx
  have ym := hn y (by simp) hy
  have tm := hn t (by simp) ht
  have um := hn u (by simp) (fx.member hx)
  have vm := hn v (by simp) (fy.member hy)
  have wm := hn w (by simp) (fw.member ht)
  have pm := hn p (by simp) (fp.member ht)
  have actAB := hn (.pair a b) (by simp)
  have actXY := hn (.pair x y) (by simp)
  have actUV := hn (.pair u v) (by simp)
  have f1 := F.from_direct_union C Gs fx am bm xm actAB
  have f2 := F.from_direct_union C Gs fy am bm ym actAB
  have f3 := F.from_direct_union C Gs fw xm ym tm actXY
  have f4 := F.from_direct_union C Gs fp am bm tm actAB
  have f5 := F.from_direct_union C Gs fz um vm pm actUV
  have fl := (Gs n).ld am bm xm ym tm f1 f2 f3 f4 f5
  exact F.to_direct_union C Gs fl am bm wm (fun h e => h (actAB e))


structure Scale (α : Type) where
  lt : α → α → Prop
  wf : WellFounded lt
  zero : α
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a=b ∨ lt b a
  zero_min : ∀ a, ¬ lt a zero

def Scale.le {α : Type} (O : Scale α) (a b : α) : Prop := O.lt a b ∨ a=b

theorem Scale.irrefl {α : Type} (O : Scale α) (a : α) : ¬ O.lt a a := by
  have h := O.wf.apply a
  induction h with
  | intro x h ih => intro e; exact ih x e e

structure RankSpec {α : Type} (O : Scale α) (M : Carrier) (rank : Actor → α) : Prop where
  inactive : ∀ q, ¬ M (actorRoot q) ↔ rank q = O.zero
  strict : ∀ p q, Step M p q → O.lt (rank p) (rank q)
  allLower : ∀ q k, O.lt k (rank q) → ∃ p, Step M p q ∧ rank p = k

def Attained {α : Type} (M : Carrier) (rank : Actor → α) (k : α) : Prop :=
  ∃ q : Actor, M q.1 ∧ M q.2 ∧ rank q = k

def CoveredBelow {α : Type} (O : Scale α) (M : Carrier) (rank : Actor → α) (top : α) : Prop :=
  ∀ k, O.lt k top → Attained M rank k

noncomputable def liftRank {α : Type} (rank : Actor → α) (reserve : NTerm) (top : α)
    (q : Actor) : α :=
  if actorRoot q = NTerm.pair reserve .leaf then top else
    rank (actorProject (.pair reserve .leaf) q)

theorem liftRank_section {α : Type} (rank : Actor → α) (reserve : NTerm) (top : α) (q : Actor) :
    liftRank rank reserve top (actorSection (.pair reserve .leaf) q) = rank q := by
  have hne : actorRoot (actorSection (.pair reserve .leaf) q) ≠ NTerm.pair reserve .leaf :=
    section_pair_ne_r _ _ _
  unfold liftRank
  rw [ite_eq_right hne,actorProject_section]

theorem RankSpec.lift {α : Type} {O : Scale α} {M : Carrier} {rank : Actor → α}
    {reserve : NTerm} {top : α} (G : Good M) (R : RankSpec O M rank)
    (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve) (topne : top ≠ O.zero)
    (bound : ∀ q, O.lt (rank q) top) (cover : CoveredBelow O M rank top) :
    RankSpec O (Lift M (.pair reserve .leaf)) (liftRank rank reserve top) := by
  let r := NTerm.pair reserve .leaf
  refine ⟨?_,?_,?_⟩
  · intro q
    by_cases e : actorRoot q = r
    · unfold liftRank
      rw [ite_eq_left e,e]
      exact ⟨fun h => False.elim (h (special_member G.leaf)),fun h => False.elim (topne h)⟩
    · unfold liftRank Lift
      rw [ite_eq_right e]
      change ¬ M (project r (actorRoot q)) ↔ rank (actorProject r q) = O.zero
      unfold actorRoot at e ⊢
      rw [project_pair_ne e]
      exact R.inactive (actorProject r q)
  · intro p q h
    have reg := Step.target_regular reserve h
    unfold liftRank
    rw [ite_eq_right reg]
    by_cases e : actorRoot q = r
    · rw [ite_eq_left e]
      exact bound _
    · rw [ite_eq_right e]
      exact R.strict _ _ (Step.project_regular G hi hr e h)
  · intro q k hk
    by_cases e : actorRoot q = r
    · unfold liftRank at hk
      rw [ite_eq_left e] at hk
      obtain ⟨o,ha,hb,hk'⟩ := cover k hk
      have qeq : q = (reserve,.leaf) := by
        cases q with
        | mk a b =>
          change NTerm.pair a b = NTerm.pair reserve .leaf at e
          injection e with ea eb
          subst_vars
          rfl
      let p := actorSection r o
      have hxa := old_member_lift G.down hi ha
      have hxb := old_member_lift G.down hi hb
      have fx := F.special_SH G hi hr hxa
      have fy := F.special_SH G hi hr hxb
      rw [project_old G.down hi ha] at fx
      rw [project_old G.down hi hb] at fy
      refine ⟨p,?_,(liftRank_section rank reserve top o).trans hk'⟩
      rw [qeq]
      exact ⟨special_member G.leaf,o.1,o.2,hxa,hxb,fx,fy⟩
    · unfold liftRank at hk
      rw [ite_eq_right e] at hk
      obtain ⟨o,ho,hrank⟩ := R.allLower (actorProject r q) k hk
      obtain ⟨p,hp,ep⟩ := Step.lift_regular G hi hr q o e ho
      refine ⟨p,hp,?_⟩
      unfold liftRank
      rw [ite_eq_right (Step.target_regular reserve hp),ep,hrank]

theorem liftRank_bound {α : Type} {O : Scale α} {rank : Actor → α}
    {reserve : NTerm} {top : α} (h : ∀ q, O.lt (rank q) top) :
    ∀ q, O.le (liftRank rank reserve top q) top := by
  intro q
  unfold liftRank
  split
  · exact Or.inr rfl
  · exact Or.inl (h _)

theorem liftRank_coverage {α : Type} {O : Scale α} {M : Carrier} {rank : Actor → α}
    {reserve : NTerm} {top : α} (G : Good M) (hr : M reserve)
    (hi : ¬ M (.pair reserve .leaf)) (cover : CoveredBelow O M rank top) :
    ∀ k, O.le k top → Attained (Lift M (.pair reserve .leaf)) (liftRank rank reserve top) k := by
  intro k hk
  cases hk with
  | inl h =>
    obtain ⟨q,ha,hb,eq⟩ := cover k h
    exact ⟨actorSection (.pair reserve .leaf) q,(section_member _ _).mpr ha,
      (section_member _ _).mpr hb,(liftRank_section rank reserve top q).trans eq⟩
  | inr h =>
    subst k
    exact ⟨(reserve,.leaf),old_member_lift G.down hi hr,old_member_lift G.down hi G.leaf,
      by simp [liftRank,actorRoot]⟩

theorem liftRank_stable {α : Type} {M : Carrier} {rank : Actor → α}
    {reserve : NTerm} {top : α} (G : Good M)
    (hi : ¬ M (.pair reserve .leaf)) (q : Actor) (hq : M (actorRoot q)) :
    liftRank rank reserve top q = rank q := by
  have reg : actorRoot q ≠ NTerm.pair reserve .leaf := fun e => hi (e ▸ hq)
  have hxy := G.down q.1 q.2 hq
  unfold liftRank
  rw [ite_eq_right reg]
  have eq : actorProject (.pair reserve .leaf) q = q :=
    Prod.ext (project_old G.down hi hxy.1) (project_old G.down hi hxy.2)
  rw [eq]


def RankChain {α : Type} (M : Nat → Carrier) (r : Nat → Actor → α) : Prop :=
  ∀ n q, M n (actorRoot q) → r (n+1) q = r n q

theorem RankChain.stable {α : Type} {M : Nat → Carrier} {r : Nat → Actor → α}
    (C : Chain M) (R : RankChain M r) {n m : Nat} {q : Actor}
    (h : n≤m) (hq : M n (actorRoot q)) : r m q = r n q := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; rfl
    · have hm : n≤m := by omega
      rw [R m q ((C.extension hm).incl _ hq),ih hm]

noncomputable def directUnionRank {α : Type} (O : Scale α) (M : Nat → Carrier)
    (r : Nat → Actor → α) (q : Actor) : α := by
  classical
  exact if h : Union M (actorRoot q) then r (Classical.choose h) q else O.zero

theorem directUnionRank_active {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α} (C : Chain M) (R : RankChain M r)
    {q : Actor} {n : Nat} (h : M n (actorRoot q)) :
    directUnionRank O M r q = r n q := by
  classical
  have hx : Union M (actorRoot q) := ⟨n,h⟩
  unfold directUnionRank
  rw [dite_eq_left hx]
  let m := Classical.choose hx
  have hm := Classical.choose_spec hx
  by_cases e : n≤m
  · exact R.stable C e h
  · exact (R.stable C (by omega : m≤n) hm).symm

theorem directUnionRank_inactive {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α} {q : Actor} (h : ¬ Union M (actorRoot q)) :
    directUnionRank O M r q = O.zero := by
  unfold directUnionRank
  rw [dite_eq_right h]

theorem RankSpec.direct_union {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α}
    (C : Chain M) (Gs : ∀ n, Good (M n))
    (Rs : ∀ n, RankSpec O (M n) (r n)) (R : RankChain M r) :
    RankSpec O (Union M) (directUnionRank O M r) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro q
    constructor
    · exact directUnionRank_inactive
    · intro eq ha
      obtain ⟨n,hn⟩ := ha
      rw [directUnionRank_active C R hn] at eq
      exact ((Rs n).inactive q).mpr eq hn
  · intro p q h
    obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := h
    obtain ⟨n,hn⟩ := C.finite_cover [actorRoot p,actorRoot q,x,y]
    have hm := hn (actorRoot q) (by simp) ha
    have xm := hn x (by simp) hx
    have ym := hn y (by simp) hy
    have hxy := (Gs n).down q.1 q.2 hm
    have f1 := F.from_direct_union C Gs fx hxy.1 hxy.2 xm (fun _ => hm)
    have f2 := F.from_direct_union C Gs fy hxy.1 hxy.2 ym (fun _ => hm)
    have ht := (Rs n).strict p q ⟨hm,x,y,xm,ym,f1,f2⟩
    rw [directUnionRank_active C R hm]
    by_cases hact : Union M (actorRoot p)
    · rw [directUnionRank_active C R (hn (actorRoot p) (by simp) hact)]
      exact ht
    · rw [directUnionRank_inactive hact]
      have e := ((Rs n).inactive p).mp (fun hf => hact ⟨n,hf⟩)
      rw [e] at ht
      exact ht
  · intro q k hk
    have hact : Union M (actorRoot q) := by
      by_cases h : Union M (actorRoot q)
      · exact h
      · rw [directUnionRank_inactive h] at hk
        exact False.elim (O.zero_min k hk)
    obtain ⟨n,hm⟩ := hact
    rw [directUnionRank_active C R hm] at hk
    obtain ⟨p,hs,he⟩ := (Rs n).allLower q k hk
    obtain ⟨_,x,y,hx,hy,fx,fy⟩ := hs
    have hxy := (Gs n).down q.1 q.2 hm
    have hstep : Step (Union M) p q := ⟨⟨n,hm⟩,x,y,⟨n,hx⟩,⟨n,hy⟩,
      (Extension.into_union C Gs n).preserve hm hx fx,
      (Extension.into_union C Gs n).preserve hm hy fy⟩
    refine ⟨p,hstep,?_⟩
    by_cases hp : M n (actorRoot p)
    · exact (directUnionRank_active C R hp).trans he
    · have hterm := C.terminal_union (fx.member hx) (fy.member hy) hp (fy.active_nonleaf hm)
      exact (directUnionRank_inactive hterm).trans (((Rs n).inactive p).mp hp).symm |>.trans he

theorem RankSpec.toWF {α : Type} {O : Scale α} {M : Carrier} {r : Actor → α}
    (R : RankSpec O M r) : WellFounded (Step M) :=
  Subrelation.wf (fun {p q} h => R.strict p q h) (InvImage.wf r O.wf)

theorem Good.direct_union {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α} (C : Chain M) (Gs : ∀ n, Good (M n))
    (Rs : ∀ n, RankSpec O (M n) (r n)) (R : RankChain M r) : Good (Union M) :=
  ⟨⟨0,(Gs 0).leaf⟩,Chain.union_down Gs,(RankSpec.direct_union C Gs Rs R).toWF,
    Extension.union_reflect C Gs,Extension.union_ld C Gs⟩

theorem directUnionRank_bound {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α} {top : α} (C : Chain M) (R : RankChain M r)
    (bound : ∀ n q, O.lt (r n q) top) (zlt : O.lt O.zero top) :
    ∀ q, O.lt (directUnionRank O M r q) top := by
  classical
  intro q
  by_cases h : Union M (actorRoot q)
  · obtain ⟨n,hn⟩ := h
    rw [directUnionRank_active C R hn]
    exact bound n q
  · rw [directUnionRank_inactive h]
    exact zlt

theorem directUnionRank_attained_pos {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α} {k : α} (C : Chain M) (R : RankChain M r)
    (Rs : ∀ n, RankSpec O (M n) (r n)) (hne : k ≠ O.zero)
    (h : ∃ n, Attained (M n) (r n) k) : Attained (Union M) (directUnionRank O M r) k := by
  obtain ⟨n,q,ha,hb,he⟩ := h
  classical
  have act : M n (actorRoot q) := by
    by_cases hf : M n (actorRoot q)
    · exact hf
    · exact False.elim (hne (he.symm.trans (((Rs n).inactive q).mp hf)))
  exact ⟨q,⟨n,ha⟩,⟨n,hb⟩,(directUnionRank_active C R act).trans he⟩

theorem directUnionRank_cover {α : Type} {O : Scale α} {M : Nat → Carrier}
    {r : Nat → Actor → α} {top : α}
    (C : Chain M) (Gs : ∀ n, Good (M n)) (R : RankChain M r)
    (Rs : ∀ n, RankSpec O (M n) (r n))
    (cover : ∀ k, O.lt k top → ∃ n, Attained (M n) (r n) k)
    (positive : ∃ n q, M n (actorRoot q)) :
    CoveredBelow O (Union M) (directUnionRank O M r) top := by
  intro k hk
  classical
  by_cases e : k=O.zero
  · subst k
    obtain ⟨n,q,hq⟩ := positive
    have hqa : Union M (actorRoot q) := ⟨n,hq⟩
    have rs := RankSpec.direct_union C Gs Rs R
    have nz : directUnionRank O M r q ≠ O.zero := fun h => ((rs.inactive q).mpr h) hqa
    have hlt : O.lt O.zero (directUnionRank O M r q) := by
      rcases O.trichotomy O.zero (directUnionRank O M r q) with h|h|h
      · exact h
      · exact False.elim (nz h.symm)
      · exact False.elim (O.zero_min _ h)
    obtain ⟨p,hp,hrp⟩ := rs.allLower q O.zero hlt
    obtain ⟨_,x,y,hx,hy,fx,fy⟩ := hp
    exact ⟨p,fx.member hx,fy.member hy,hrp⟩
  · exact directUnionRank_attained_pos C R Rs e (cover k hk)


def Reserve (M : Carrier) (t : NTerm) : Prop :=
  M t ∧ ¬ M (.pair t .leaf) ∧ 1 < leaves t

def selected (t : NTerm) : NTerm := sectionMap (.pair t .leaf) t
def spare (t : NTerm) : NTerm := leftmost (.pair t .leaf) t

theorem leftmost_leaves (r t : NTerm) : leaves (leftmost r t)+1=leaves r+leaves t := by
  induction t with
  | leaf => simp [leftmost,leaves]
  | pair a b ha hb =>
    simp [leftmost,leaves]
    omega

theorem leftmost_large (r t : NTerm) : leaves r ≤ leaves (leftmost r t) := by
  have eq := leftmost_leaves r t
  have h := leaves_pos t
  omega

theorem project_leftmost {M : Carrier} {r t : NTerm} (G : Good M)
    (hi : ¬ M r) (ht : M t) : project r (leftmost r t) = t := by
  induction t with
  | leaf => rw [leftmost,project.eq_def]; simp
  | pair a b ha hb =>
    have ne : NTerm.pair (leftmost r a) b ≠ r := by
      intro e
      have eq := congrArg leaves e
      simp [leaves] at eq
      have h1 := leftmost_large r a
      have h2 := leaves_pos b
      omega
    rw [leftmost,project_pair_ne ne,ha (G.down a b ht).1,
      project_old G.down hi (G.down a b ht).2]

theorem selected_growth (t : NTerm) (h : 1<leaves t) :
    leaves t < leaves (spare t) ∧ leaves (spare t) < leaves (selected t) := by
  have ep := leftmost_leaves (.pair t .leaf) t
  have es := leaves_section (.pair t .leaf) t
  simp [leaves,Nat.add_mul] at ep es
  unfold selected spare
  have hp : leaves t < leaves t * leaves t := by
    have e := Nat.mul_lt_mul_of_pos_left h (leaves_pos t)
    simpa using e
  omega

theorem reserve_selected {M : Carrier} {t : NTerm} (G : Good M) (R : Reserve M t) :
    Reserve (Lift M (.pair t .leaf)) (selected t) := by
  obtain ⟨ht,hi,hsize⟩ := R
  have hg := selected_growth t hsize
  have ne : NTerm.pair (selected t) .leaf ≠ NTerm.pair t .leaf := by
    intro e
    injection e with e1 _
    have eq := congrArg leaves e1
    omega
  refine ⟨(section_member _ _).mpr ht,?_,by omega⟩
  unfold Lift selected
  change ¬ M (project (.pair t .leaf) (NTerm.pair (sectionMap (.pair t .leaf) t) .leaf))
  change NTerm.pair (sectionMap (.pair t .leaf) t) .leaf ≠ NTerm.pair t .leaf at ne
  rw [project_pair_ne ne,project_section,project_old G.down hi G.leaf]
  exact hi

theorem reserve_spare {M : Carrier} {t : NTerm} (G : Good M) (R : Reserve M t) :
    Reserve (Lift M (.pair t .leaf)) (spare t) := by
  obtain ⟨ht,hi,hsize⟩ := R
  have hg := selected_growth t hsize
  have ne : NTerm.pair (spare t) .leaf ≠ NTerm.pair t .leaf := by
    intro e
    injection e with e1 _
    have eq := congrArg leaves e1
    omega
  refine ⟨?_,?_,by omega⟩
  · unfold Lift spare
    rw [project_leftmost G hi ht]
    exact ht
  · unfold Lift
    rw [project_pair_ne ne,spare,project_leftmost G hi ht,project_old G.down hi G.leaf]
    exact hi

def SmallStable (M N : Carrier) (t : NTerm) : Prop :=
  ∀ w, leaves w ≤ leaves t → (N w ↔ M w)

theorem safe_small {M : Carrier} (t : NTerm) : SmallStable M (Lift M (.pair t .leaf)) t := by
  intro w hw
  unfold Lift
  rw [project_small (by simp [leaves]; omega)]

theorem SmallStable.trans {M N P : Carrier} {t u : NTerm}
    (h : SmallStable M N t) (k : SmallStable N P u) (e : leaves t ≤ leaves u) :
    SmallStable M P t := by
  intro w hw
  exact (k w (by omega)).trans (h w hw)

theorem chain_growth_mono {t : Nat → NTerm}
    (growth : ∀ n, leaves (t n) < leaves (t (n+1))) :
    ∀ {n m : Nat}, n≤m → leaves (t n) ≤ leaves (t m) := by
  intro n m h
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact Nat.le_refl _
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (growth m))

theorem chain_small {M : Nat → Carrier} {t : Nat → NTerm}
    (small : ∀ n, SmallStable (M n) (M (n+1)) (t n))
    (growth : ∀ n, leaves (t n) < leaves (t (n+1))) :
    ∀ n m, n ≤ m → SmallStable (M n) (M m) (t n) := by
  intro n m hm
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact fun _ _ => Iff.rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact fun _ _ => Iff.rfl
    · have hnm : n≤m := by omega
      have le := chain_growth_mono growth hnm
      exact (ih hnm).trans (small m) le

theorem direct_union_small {M : Nat → Carrier} {t : Nat → NTerm}
    (C : Chain M) (small : ∀ n, SmallStable (M n) (M (n+1)) (t n))
    (growth : ∀ n, leaves (t n) < leaves (t (n+1))) (n : Nat) :
    SmallStable (M n) (Union M) (t n) := by
  intro w hw
  constructor
  · rintro ⟨m,hm⟩
    by_cases e : n≤m
    · exact (chain_small small growth n m e w hw).mp hm
    · exact (C.extension (by omega : m≤n)).incl w hm
  · exact fun h => ⟨n,h⟩

theorem chain_growth_bound {t : Nat → NTerm}
    (growth : ∀ n, leaves (t n) < leaves (t (n+1))) :
    ∀ n, n+1 ≤ leaves (t n) := by
  intro n
  induction n with
  | zero => exact leaves_pos _
  | succ n ih =>
    have h := growth n
    omega

/-- Finite membership decision for the union when each stage is
    decidable. The returned stage bound is fixed by the input size. -/
theorem direct_union_decidable_membership {M : Nat → Carrier} {t : Nat → NTerm}
    (C : Chain M) (small : ∀ n, SmallStable (M n) (M (n+1)) (t n))
    (growth : ∀ n, leaves (t n) < leaves (t (n+1))) (w : NTerm) :
    Union M w ↔ M (leaves w) w :=
  direct_union_small C small growth (leaves w) w (by have h := chain_growth_bound growth (leaves w); omega)

end NativeLazyReceipt.Semantic

#print axioms NativeLazyReceipt.Semantic.Extension.safe_lift
#print axioms NativeLazyReceipt.Semantic.Extension.into_union
#print axioms NativeLazyReceipt.Semantic.RankSpec.lift
#print axioms NativeLazyReceipt.Semantic.RankSpec.direct_union
#print axioms NativeLazyReceipt.Semantic.Good.direct_union
#print axioms NativeLazyReceipt.Semantic.directUnionRank_cover
#print axioms NativeLazyReceipt.Semantic.reserve_selected
#print axioms NativeLazyReceipt.Semantic.reserve_spare
#print axioms NativeLazyReceipt.Semantic.direct_union_decidable_membership

