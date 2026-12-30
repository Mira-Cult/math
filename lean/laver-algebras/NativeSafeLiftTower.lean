import NativeSafeLift

namespace NativeLazyReceipt
set_option maxHeartbeats 1000000

theorem ActorStep.lift_regular {D : List ChartDecl} {old new : Nat}
    {reserve : NTerm} (G : GoodChart D old)
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true)
    (q o : Actor) (reg : actorRoot q ≠ NTerm.pair reserve .leaf)
    (h : ActorStep D old o (actorProject (.pair reserve .leaf) q)) :
    ∃ p : Actor, ActorStep D new p q ∧ actorProject (.pair reserve .leaf) p = o := by
  let r := NTerm.pair reserve .leaf
  let ld : LDClosure D old := G.toTotalChart.ldClosure G.reflect
  obtain ⟨hact,x,y,hx,hy,fx,fy⟩ := h
  have hnew : Member D new (actorRoot q) true := by
    apply Member.elem decl
    unfold actorRoot at reg ⊢
    rw [project_pair_ne reg]
    exact hact
  have hab := Member.down_lift decl G.down inactive hr G.leaf q.1 q.2 hnew
  have Gnew := GoodChart.lift G decl inactive hr
  have hxnew := Member.pure decl G.down inactive hx
  have hynew := Member.pure decl G.down inactive hy
  obtain ⟨u,hu,_⟩ := FLocal.total_of_wf Gnew.memberTotal Gnew.down Gnew.wf q x hab.1 hab.2 hxnew
  obtain ⟨v,hv,_⟩ := FLocal.total_of_wf Gnew.memberTotal Gnew.down Gnew.wf q y hab.1 hab.2 hynew
  have hpu := FLocal.project_lift decl G.down inactive hr G.leaf ld hu hab.1 hab.2 hxnew
  have hpv := FLocal.project_lift decl G.down inactive hr G.leaf ld hv hab.1 hab.2 hynew
  rw [project_old G.down inactive hx] at hpu
  rw [project_old G.down inactive hy] at hpv
  refine ⟨(u,v),⟨hnew,x,y,hxnew,hynew,hu,hv⟩,?_⟩
  exact Prod.ext (FLocal.det hpu fx) (FLocal.det hpv fy)

theorem ActorStep.regular_bisim {D : List ChartDecl} {old new : Nat}
    {reserve : NTerm} (G : GoodChart D old)
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (inactive : Member D old (.pair reserve .leaf) false)
    (hr : Member D old reserve true)
    (q o : Actor) (reg : actorRoot q ≠ NTerm.pair reserve .leaf) :
    (∃ p : Actor, ActorStep D new p q ∧ actorProject (.pair reserve .leaf) p = o) ↔
      ActorStep D old o (actorProject (.pair reserve .leaf) q) := by
  constructor
  · rintro ⟨p,h,e⟩
    rw [← e]
    exact ActorStep.project_regular decl G.down inactive hr G.leaf
      (G.toTotalChart.ldClosure G.reflect) reg h
  · exact ActorStep.lift_regular G decl inactive hr q o reg

theorem leaves_section (r t : NTerm) :
    leaves (sectionMap r t) = leaves r * leaves t := by
  induction t with
  | leaf => simp [sectionMap, leaves]
  | pair a b ha hb => simp [sectionMap, leaves, ha, hb, Nat.mul_add]

theorem section_reserve_ne (t : NTerm) :
    sectionMap (.pair t .leaf) t ≠ t := by
  intro e
  have eq := congrArg leaves e
  rw [leaves_section] at eq
  simp [leaves, Nat.add_mul] at eq
  have hp := leaves_pos t
  have hm : 0 < leaves t * leaves t := Nat.mul_pos hp hp
  omega

theorem Member.reserve_next {D : List ChartDecl} {old new : Nat} {reserve : NTerm}
    (decl : D[new]? = some (.elem old (.pair reserve .leaf)))
    (inactive : Member D old (.pair reserve .leaf) false)
    : Member D new (.pair (sectionMap (.pair reserve .leaf) reserve) .leaf) false := by
  have hne : NTerm.pair (sectionMap (.pair reserve .leaf) reserve) .leaf ≠ NTerm.pair reserve .leaf := by
    intro e
    injection e with e1 _
    exact section_reserve_ne reserve e1
  apply Member.elem decl
  rw [project_pair_ne hne, project_section, project.eq_1]
  simp
  exact inactive

def towerReserve : Nat → NTerm
  | 0 => .leaf
  | n+1 => sectionMap (.pair (towerReserve n) .leaf) (towerReserve n)

def towerDecl : Nat → ChartDecl
  | 0 => .base
  | n+1 => .elem n (.pair (towerReserve n) .leaf)

theorem tower_good {D : List ChartDecl} {N : Nat}
    (decls : ∀ k, k ≤ N → D[k]? = some (towerDecl k)) :
    ∀ k, k ≤ N → GoodChart D k ∧ Member D k (towerReserve k) true ∧
      Member D k (.pair (towerReserve k) .leaf) false := by
  intro k
  induction k with
  | zero =>
    intro h
    have e := decls 0 h
    exact ⟨GoodChart.base e, Member.base e, Member.base e⟩
  | succ n ih =>
    intro h
    obtain ⟨G,res,ina⟩ := ih (by omega)
    have e := decls (n+1) h
    change D[n+1]? = some (.elem n (.pair (towerReserve n) .leaf)) at e
    exact ⟨GoodChart.lift G e ina res,
      (Member.section_iff e true).mpr res,
      Member.reserve_next e ina⟩

def towerList (n : Nat) : List ChartDecl := (List.range (n+1)).map towerDecl

theorem towerList_decl (n k : Nat) (h : k ≤ n) : (towerList n)[k]? = some (towerDecl k) := by
  simp [towerList, show k < n+1 by omega]

theorem tower_all (n : Nat) : ∀ k, k ≤ n →
    GoodChart (towerList n) k ∧ Member (towerList n) k (towerReserve k) true ∧
      Member (towerList n) k (.pair (towerReserve k) .leaf) false :=
  tower_good (towerList_decl n)


def towerRank : Nat → Actor → Nat
  | 0, _ => 0
  | n+1, q => if actorRoot q = NTerm.pair (towerReserve n) .leaf then n+1
      else towerRank n (actorProject (.pair (towerReserve n) .leaf) q)

theorem towerRank_bound (n : Nat) (q : Actor) : towerRank n q ≤ n := by
  induction n generalizing q with
  | zero => simp [towerRank]
  | succ n ih =>
    simp only [towerRank]
    split
    · omega
    · have b := ih (actorProject (.pair (towerReserve n) .leaf) q)
      omega

def actorSection (r : NTerm) (q : Actor) : Actor :=
  (sectionMap r q.1, sectionMap r q.2)

theorem actorProject_section (r : NTerm) (q : Actor) :
    actorProject r (actorSection r q) = q := by
  exact Prod.ext (project_section r q.1) (project_section r q.2)

theorem towerRank_section (n : Nat) (q : Actor) :
    towerRank (n+1) (actorSection (.pair (towerReserve n) .leaf) q) = towerRank n q := by
  have hne : actorRoot (actorSection (.pair (towerReserve n) .leaf) q) ≠ NTerm.pair (towerReserve n) .leaf := section_pair_ne_r (.pair (towerReserve n) .leaf) q.1 q.2
  change (if actorRoot (actorSection (.pair (towerReserve n) .leaf) q) = NTerm.pair (towerReserve n) .leaf then n+1 else towerRank n (actorProject (.pair (towerReserve n) .leaf) (actorSection (.pair (towerReserve n) .leaf) q))) = towerRank n q
  rw [ite_eq_right hne]
  change towerRank n (actorProject (.pair (towerReserve n) .leaf)
    (actorSection (.pair (towerReserve n) .leaf) q)) = towerRank n q
  rw [actorProject_section]

/-- Sharp natural height: every edge decreases, and each smaller
    height is reached by an actual single edge. Every height in
    the interval is attained by an admitted actor pair. -/
structure TowerHeight (D : List ChartDecl) (n : Nat) : Prop where
  strict : ∀ p q, ActorStep D n p q → towerRank n p < towerRank n q
  allLower : ∀ q k, k < towerRank n q →
      ∃ p, ActorStep D n p q ∧ towerRank n p = k
  coverage : ∀ k, k ≤ n →
      ∃ q, Member D n q.1 true ∧ Member D n q.2 true ∧ towerRank n q = k

theorem tower_height {D : List ChartDecl} {N : Nat}
    (decls : ∀ k, k ≤ N → D[k]? = some (towerDecl k)) :
    ∀ n, n ≤ N → TowerHeight D n := by
  intro n
  induction n with
  | zero =>
    intro h
    have e := decls 0 h
    refine ⟨?_,?_,?_⟩
    · intro p q hstep
      have hfalse : Member D 0 (actorRoot q) false := Member.base e
      cases Member.det hfalse hstep.1
    · intro q k hk
      simp [towerRank] at hk
    · intro k hk
      have ek : k = 0 := by omega
      subst k
      exact ⟨(.leaf,.leaf),Member.base e,Member.base e,rfl⟩
  | succ n ih =>
    intro h
    have hn : n ≤ N := by omega
    obtain ⟨Gold,res,ina⟩ := tower_good decls n hn
    have e := decls (n+1) h
    change D[n+1]? = some (.elem n (.pair (towerReserve n) .leaf)) at e
    let r := NTerm.pair (towerReserve n) .leaf
    have old := ih hn
    have G := GoodChart.lift Gold e ina res
    have ld : LDClosure D n := Gold.toTotalChart.ldClosure Gold.reflect
    refine ⟨?_,?_,?_⟩
    · intro p q hstep
      have preg := ActorStep.target_regular (towerReserve n) hstep
      change (if actorRoot p = r then n+1 else towerRank n (actorProject r p)) <
        (if actorRoot q = r then n+1 else towerRank n (actorProject r q))
      rw [ite_eq_right preg]
      by_cases qspec : actorRoot q = r
      · rw [ite_eq_left qspec]
        have hb := towerRank_bound n (actorProject r p)
        omega
      · rw [ite_eq_right qspec]
        exact old.strict _ _ (ActorStep.project_regular e Gold.down ina res Gold.leaf ld qspec hstep)
    · intro q k hk
      by_cases qspec : actorRoot q = r
      · have qeq : q = (towerReserve n,.leaf) := by
          cases q with
          | mk a b =>
            change NTerm.pair a b = NTerm.pair (towerReserve n) .leaf at qspec
            injection qspec with ea eb
            subst_vars
            rfl
        change k < (if actorRoot q = r then n+1 else towerRank n (actorProject r q)) at hk
        rw [ite_eq_left qspec] at hk
        obtain ⟨p,hp1,hp2,hpr⟩ := old.coverage k (by omega)
        have h1 := FLocal.special_SH e Gold.down ina res Gold.leaf ld Gold.reflect Gold.wf
          Gold.memberTotal (Member.pure e Gold.down ina hp1)
        have h2 := FLocal.special_SH e Gold.down ina res Gold.leaf ld Gold.reflect Gold.wf
          Gold.memberTotal (Member.pure e Gold.down ina hp2)
        rw [project_old Gold.down ina hp1] at h1
        rw [project_old Gold.down ina hp2] at h2
        refine ⟨actorSection r p,?_,?_⟩
        · rw [qeq]
          exact ⟨Member.special_active e Gold.leaf,p.1,p.2,
            Member.pure e Gold.down ina hp1,Member.pure e Gold.down ina hp2,h1,h2⟩
        · exact (towerRank_section n p).trans hpr
      · change k < (if actorRoot q = r then n+1 else towerRank n (actorProject r q)) at hk
        rw [ite_eq_right qspec] at hk
        obtain ⟨o,ostep,orank⟩ := old.allLower (actorProject r q) k hk
        obtain ⟨p,pstep,ep⟩ := ActorStep.lift_regular Gold e ina res q o qspec ostep
        refine ⟨p,pstep,?_⟩
        change (if actorRoot p = r then n+1 else towerRank n (actorProject r p)) = k
        rw [ite_eq_right (ActorStep.target_regular (towerReserve n) pstep), ep, orank]
    · intro k hk
      by_cases hn' : k ≤ n
      · obtain ⟨q,hq1,hq2,hqr⟩ := old.coverage k hn'
        exact ⟨actorSection r q,(Member.section_iff e true).mpr hq1,
          (Member.section_iff e true).mpr hq2,(towerRank_section n q).trans hqr⟩
      · have ek : k = n+1 := by omega
        subst k
        exact ⟨(towerReserve n,.leaf),Member.pure e Gold.down ina res,
          Member.pure e Gold.down ina Gold.leaf,by simp [towerRank,actorRoot]⟩

theorem towerList_height (n : Nat) : TowerHeight (towerList n) n :=
  tower_height (towerList_decl n) n (by omega)

end NativeLazyReceipt

#print axioms NativeLazyReceipt.ActorStep.regular_bisim
#print axioms NativeLazyReceipt.tower_all
#print axioms NativeLazyReceipt.towerList_height

