import NativeSemanticCompute
namespace NativeLazyReceipt.Semantic
set_option maxHeartbeats 1000000

structure Simulation (M N : Carrier) (R : Actor → Actor → Prop) : Prop where
  identity : ∀ q, M (actorRoot q) → R q q
  forward : ∀ {p q o}, R q o → Step N p q → ∃ s, Step M s o ∧ R p s
  backward : ∀ {q o s}, R q o → Step M s o → ∃ p, Step N p q ∧ R p s

def GameExtension (M N : Carrier) : Prop :=
  Extension M N ∧ ∃ R, Simulation M N R

theorem Simulation.refl (M : Carrier) : Simulation M M Eq :=
  ⟨fun _ _ => rfl,fun eq h => ⟨_,eq ▸ h,rfl⟩,
    fun eq h => ⟨_,eq.symm ▸ h,rfl⟩⟩

theorem Simulation.trans {M N P : Carrier} {R S : Actor → Actor → Prop}
    (e : Extension M N) (hR : Simulation M N R) (hS : Simulation N P S) :
    Simulation M P (fun p q => ∃ u, S p u ∧ R u q) := by
  refine ⟨?_,?_,?_⟩
  · intro q h
    exact ⟨q,hS.identity q (e.incl _ h),hR.identity q h⟩
  · intro p q o h step
    obtain ⟨u,hu,ho⟩ := h
    obtain ⟨v,hv,hpv⟩ := hS.forward hu step
    obtain ⟨s,hs,hvs⟩ := hR.forward ho hv
    exact ⟨s,hs,v,hpv,hvs⟩
  · intro q o s h step
    obtain ⟨u,hu,ho⟩ := h
    obtain ⟨v,hv,hvs⟩ := hR.backward ho step
    obtain ⟨p,hp,hpv⟩ := hS.backward hu hv
    exact ⟨p,hp,v,hpv,hvs⟩

theorem GameExtension.refl (M : Carrier) : GameExtension M M :=
  ⟨Extension.refl M,Eq,Simulation.refl M⟩

theorem GameExtension.trans {M N P : Carrier} (e : GameExtension M N) (f : GameExtension N P) :
    GameExtension M P := by
  obtain ⟨E,R,hR⟩ := e
  obtain ⟨F,S,hS⟩ := f
  exact ⟨E.trans F,_,Simulation.trans E hR hS⟩

theorem GameExtension.safe_lift {M : Carrier} {reserve : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve) :
    GameExtension M (Lift M (.pair reserve .leaf)) := by
  let r := NTerm.pair reserve .leaf
  refine ⟨Extension.safe_lift G hi,
    fun p q => actorRoot p ≠ r ∧ actorProject r p=q,⟨?_,?_,?_⟩⟩
  · intro q h
    have hxy := G.down q.1 q.2 h
    exact ⟨fun e => by rw [e] at h; exact hi h,Prod.ext (project_old G.down hi hxy.1) (project_old G.down hi hxy.2)⟩
  · intro p q o h step
    have st := Step.project_regular G hi hr h.1 step
    rw [h.2] at st
    exact ⟨_,st,Step.target_regular reserve step,rfl⟩
  · intro q o s h st
    rw [← h.2] at st
    obtain ⟨p,hp,eq⟩ := Step.lift_regular G hi hr q s h.1 st
    exact ⟨p,hp,Step.target_regular reserve hp,eq⟩

def GameChain (M : Nat → Carrier) : Prop := ∀ n, GameExtension (M n) (M (n+1))

theorem GameChain.extension {M : Nat → Carrier} (C : GameChain M) {n m : Nat} (h : n≤m) :
    GameExtension (M n) (M m) := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n; exact GameExtension.refl _
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact GameExtension.refl _
    · exact (ih (by omega)).trans (C m)

def UnionSim (M : Nat → Carrier) (n : Nat) (p q : Actor) : Prop :=
  ∃ m, n≤m ∧ ∃ R : Actor → Actor → Prop, Simulation (M n) (M m) R ∧ R p q ∧
    M m p.1 ∧ M m p.2 ∧ (Union M (actorRoot p) → M m (actorRoot p))

theorem GameChain.union_game {M : Nat → Carrier} (C : GameChain M)
    (Gs : ∀ n, Good (M n)) (n : Nat) : GameExtension (M n) (Union M) := by
  let E : Chain M := fun i => (C i).1
  refine ⟨Extension.into_union E Gs n,UnionSim M n,⟨?_,?_,?_⟩⟩
  · intro q h
    have hq := (Gs n).down q.1 q.2 h
    exact ⟨n,by omega,Eq,Simulation.refl _,rfl,hq.1,hq.2,fun _ => h⟩
  · intro p q o h step
    obtain ⟨m,hnm,R,hR,hqo,hqa,hqb,hact⟩ := h
    obtain ⟨hu,x,y,hx,hy,fx,fy⟩ := step
    have qm := hact hu
    obtain ⟨j,hj⟩ := E.finite_cover [x,y]
    let k := max j m
    have hm : m≤k := Nat.le_max_right _ _
    have hnk : n≤k := Nat.le_trans hnm hm
    have hqa' := (E.extension hm).incl _ hqa
    have hqb' := (E.extension hm).incl _ hqb
    have hqm := (E.extension hm).incl _ qm
    have hxm := (E.extension (Nat.le_max_left j m)).incl x (hj x (by simp) hx)
    have hym := (E.extension (Nat.le_max_left j m)).incl y (hj y (by simp) hy)
    have f1 := F.from_direct_union E Gs fx hqa' hqb' hxm (fun _ => hqm)
    have f2 := F.from_direct_union E Gs fy hqa' hqb' hym (fun _ => hqm)
    obtain ⟨Ext,S,hS⟩ := C.extension hm
    have hcomp := Simulation.trans (C.extension hnm).1 hR hS
    have hstep : Step (M k) p q := ⟨hqm,x,y,hxm,hym,f1,f2⟩
    obtain ⟨s,hs,hps⟩ := hcomp.forward ⟨q,hS.identity q qm,hqo⟩ hstep
    have hp1 := f1.member hxm
    have hp2 := f2.member hym
    have protect : Union M (actorRoot p) → M k (actorRoot p) := by
      classical
      by_cases h : M k (actorRoot p)
      · exact fun _ => h
      · exact fun hu => False.elim (E.terminal_union hp1 hp2 h (f2.active_nonleaf hqm) hu)
    exact ⟨s,hs,k,hnk,_, hcomp,hps,hp1,hp2,protect⟩
  · intro q o s h step
    obtain ⟨m,hnm,R,hR,hqo,hqa,hqb,hact⟩ := h
    obtain ⟨p,hp,hps⟩ := hR.backward hqo step
    obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := hp
    have hstep : Step (Union M) p q :=
      ⟨⟨m,ha⟩,x,y,⟨m,hx⟩,⟨m,hy⟩,
        (Extension.into_union E Gs m).preserve ha hx fx,
        (Extension.into_union E Gs m).preserve ha hy fy⟩
    have hp1 := fx.member hx
    have hp2 := fy.member hy
    have protect : Union M (actorRoot p) → M m (actorRoot p) := by
      classical
      by_cases h : M m (actorRoot p)
      · exact fun _ => h
      · exact fun hu => False.elim (E.terminal_union hp1 hp2 h (fy.active_nonleaf ha) hu)
    exact ⟨p,hstep,m,hnm,R,hR,hps,hp1,hp2,protect⟩

theorem Simulation.acc {M N : Carrier} {R : Actor → Actor → Prop}
    (H : Simulation M N R) (o : Actor) (h : Acc (Step M) o) :
    ∀ q, R q o → Acc (Step N) q := by
  induction h with
  | intro o h ih =>
    intro q hq
    apply Acc.intro
    intro p hp
    obtain ⟨s,hs,hs'⟩ := H.forward hq hp
    exact ih s hs p hs'

theorem GameChain.union_wf {M : Nat → Carrier} (C : GameChain M)
    (Gs : ∀ n, Good (M n)) : WellFounded (Step (Union M)) := by
  classical
  apply WellFounded.intro
  intro q
  by_cases hq : Union M (actorRoot q)
  · obtain ⟨n,hn⟩ := hq
    obtain ⟨_,R,H⟩ := C.union_game Gs n
    exact H.acc q ((Gs n).wf.apply q) q (H.identity q hn)
  · exact Acc.intro q (fun p h => False.elim (hq h.1))

theorem Good.union_rank_free {M : Nat → Carrier} (C : GameChain M) (Gs : ∀ n, Good (M n)) :
    Good (Union M) := by
  let E : Chain M := fun n => (C n).1
  exact ⟨⟨0,(Gs 0).leaf⟩,Chain.union_down Gs,C.union_wf Gs,
    Extension.union_reflect E Gs,Extension.union_ld E Gs⟩

end NativeLazyReceipt.Semantic

#print axioms NativeLazyReceipt.Semantic.GameExtension.safe_lift
#print axioms NativeLazyReceipt.Semantic.GameChain.union_game
#print axioms NativeLazyReceipt.Semantic.GameChain.union_wf
#print axioms NativeLazyReceipt.Semantic.Good.union_rank_free

