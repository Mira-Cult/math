import NativeSafeLiftTower
namespace NativeLazyReceipt
set_option maxHeartbeats 1000000

def towerBool : Nat → NTerm → Bool
  | 0,t => decide (t = .leaf)
  | n+1,t => towerBool n (project (.pair (towerReserve n) .leaf) t)

theorem towerBool_spec {D : List ChartDecl} {N : Nat}
    (decls : ∀ k, k ≤ N → D[k]? = some (towerDecl k)) :
    ∀ n, n ≤ N → ∀ t b, Member D n t b ↔ towerBool n t = b := by
  intro n
  induction n with
  | zero =>
    intro h t b
    have e := decls 0 h
    constructor
    · intro hm
      have q := Member.det (Member.base e (t:=t)) hm
      exact q
    · intro eq
      exact eq ▸ Member.base e
  | succ n ih =>
    intro h t b
    have e := decls (n+1) h
    constructor
    · intro hm
      exact (ih (by omega) _ _).mp (Member.elem_inv e hm)
    · intro eq
      exact Member.elem e ((ih (by omega) _ _).mpr eq)

theorem towerBool_member (n : Nat) (t : NTerm) (b : Bool) :
    Member (towerList n) n t b ↔ towerBool n t = b :=
  towerBool_spec (towerList_decl n) n (by omega) t b

theorem towerMember_rebase {D E : List ChartDecl} {N M n : Nat}
    (declsD : ∀ k, k ≤ N → D[k]? = some (towerDecl k))
    (declsE : ∀ k, k ≤ M → E[k]? = some (towerDecl k))
    (hn : n ≤ N) (hm : n ≤ M) (t : NTerm) (b : Bool) :
    Member D n t b ↔ Member E n t b :=
  (towerBool_spec declsD n hn t b).trans (towerBool_spec declsE n hm t b).symm

theorem towerF_rebase {D E : List ChartDecl} {N M n : Nat}
    (declsD : ∀ k, k ≤ N → D[k]? = some (towerDecl k))
    (declsE : ∀ k, k ≤ M → E[k]? = some (towerDecl k))
    (hn : n ≤ N) (hm : n ≤ M) {a b t z : NTerm} (h : FLocal D n a b t z) :
    FLocal E n a b t z := by
  induction h with
  | inactive h => exact .inactive ((towerMember_rebase declsD declsE hn hm _ _).mp h)
  | leaf h => exact .leaf ((towerMember_rebase declsD declsE hn hm _ _).mp h)
  | node ha hx hy hz ix iy iz =>
    exact .node ((towerMember_rebase declsD declsE hn hm _ _).mp ha) ix iy iz

theorem towerBool_mono1 {n : Nat} {t : NTerm} (ht : towerBool n t = true) :
    towerBool (n+1) t = true := by
  let D := towerList (n+1)
  have old := tower_all (n+1) n (by omega)
  have e := towerList_decl (n+1) (n+1) (by omega)
  have hh := (towerBool_spec (towerList_decl (n+1)) n (by omega) t true).mpr ht
  exact (towerBool_member (n+1) t true).mp (Member.pure e old.1.down old.2.2 hh)

theorem towerBool_mono {n m : Nat} {t : NTerm} (hn : n ≤ m) (ht : towerBool n t = true) :
    towerBool m t = true := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact ht
  | succ m ih =>
    by_cases e : n = m+1
    · subst n; exact ht
    · exact towerBool_mono1 (ih (by omega))

theorem towerBool_down {n : Nat} {a b : NTerm} (h : towerBool n (.pair a b) = true) :
    towerBool n a = true ∧ towerBool n b = true := by
  have G := (tower_all n n (by omega)).1
  have p := G.down a b ((towerBool_member n (.pair a b) true).mpr h)
  exact ⟨(towerBool_member n a true).mp p.1,(towerBool_member n b true).mp p.2⟩

theorem towerBool_leaf (n : Nat) : towerBool n .leaf = true :=
  (towerBool_member n .leaf true).mp (tower_all n n (by omega)).1.leaf

theorem towerBool_projection {n : Nat} {t : NTerm} (h : towerBool n t = true) :
    project (.pair (towerReserve n) .leaf) t = t := by
  have G := tower_all n n (by omega)
  exact project_old G.1.down G.2.2 ((towerBool_member n t true).mpr h)

theorem towerBool_inactive_persist1 {n : Nat} {a b : NTerm}
    (ha : towerBool n a = true) (hb : towerBool n b = true)
    (h : towerBool n (.pair a b) = false) (hne : b ≠ .leaf) :
    towerBool (n+1) (.pair a b) = false := by
  have hp : NTerm.pair a b ≠ NTerm.pair (towerReserve n) .leaf := by
    intro e
    injection e with _ eb
    exact hne eb
  simp only [towerBool]
  rw [project_pair_ne hp, towerBool_projection ha, towerBool_projection hb]
  exact h

theorem towerBool_inactive_persist {n m : Nat} {a b : NTerm}
    (hn : n ≤ m) (ha : towerBool n a = true) (hb : towerBool n b = true)
    (h : towerBool n (.pair a b) = false) (hne : b ≠ .leaf) :
    towerBool m (.pair a b) = false := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact h
  | succ m ih =>
    by_cases e : n = m+1
    · subst n; exact h
    · have hi : n ≤ m := by omega
      exact towerBool_inactive_persist1 (towerBool_mono hi ha) (towerBool_mono hi hb) (ih hi) hne


theorem project_small {r t : NTerm} (h : leaves t < leaves r) : project r t = t := by
  induction t with
  | leaf => simp [project]
  | pair a b ha hb =>
    have hne : NTerm.pair a b ≠ r := by
      intro e
      rw [e] at h
      omega
    have ha' : leaves a < leaves r := by
      simp [leaves] at h
      omega
    have hb' : leaves b < leaves r := by
      simp [leaves] at h
      omega
    rw [project_pair_ne hne,ha ha',hb hb']

theorem towerReserve_pos (n : Nat) : n+1 ≤ leaves (towerReserve n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [towerReserve,leaves_section]
    simp [leaves,Nat.add_mul]
    have h := Nat.mul_pos (leaves_pos (towerReserve n)) (leaves_pos (towerReserve n))
    omega

theorem towerBool_stable_small1 {n : Nat} {t : NTerm} (ht : leaves t ≤ n+1) :
    towerBool (n+1) t = towerBool n t := by
  simp only [towerBool]
  rw [project_small]
  simp [leaves]
  have h := towerReserve_pos n
  omega

theorem towerBool_stable_small {n m : Nat} {t : NTerm}
    (hn : n ≤ m) (ht : leaves t ≤ n+1) :
    towerBool m t = towerBool n t := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases e : n = m+1
    · subst n; rfl
    · rw [towerBool_stable_small1 (n:=m) (by omega)]
      exact ih (by omega)

/-- The infinite native term union is decidable. Stop at the
    finite chart of index leaves(t); future reserve roots
    are too large to modify the membership answer. -/
def unionBool (t : NTerm) : Bool := towerBool (leaves t) t
def UnionMember (t : NTerm) : Prop := unionBool t = true

theorem unionMember_iff (t : NTerm) :
    UnionMember t ↔ ∃ n, towerBool n t = true := by
  constructor
  · intro h
    exact ⟨leaves t,h⟩
  · rintro ⟨n,h⟩
    unfold UnionMember unionBool
    by_cases e : n ≤ leaves t
    · exact towerBool_mono e h
    · rw [← towerBool_stable_small (n:=leaves t) (m:=n) (by omega) (by omega)]
      exact h

theorem UnionMember.down {a b : NTerm} (h : UnionMember (.pair a b)) :
    UnionMember a ∧ UnionMember b := by
  obtain ⟨n,h⟩ := (unionMember_iff _).mp h
  have h' := towerBool_down h
  exact ⟨(unionMember_iff _).mpr ⟨n,h'.1⟩,(unionMember_iff _).mpr ⟨n,h'.2⟩⟩

theorem union_inactive_of_stage {n : Nat} {a b : NTerm}
    (ha : towerBool n a = true) (hb : towerBool n b = true)
    (h : towerBool n (.pair a b) = false) (hne : b ≠ .leaf) :
    ¬ UnionMember (.pair a b) := by
  intro hm
  obtain ⟨m,hm⟩ := (unionMember_iff _).mp hm
  by_cases e : n ≤ m
  · have hf := towerBool_inactive_persist e ha hb h hne
    rw [hm] at hf
    cases hf
  · have ht := towerBool_mono (m:=n) (by omega) hm
    rw [h] at ht
    cases ht


inductive UnionF : NTerm → NTerm → NTerm → NTerm → Prop where
  | inactive {a b t} : ¬ UnionMember (.pair a b) → UnionF a b t t
  | leaf {a b} : UnionMember (.pair a b) → UnionF a b .leaf (.pair a b)
  | node {a b x y u v z} : UnionMember (.pair a b) →
      UnionF a b x u → UnionF a b y v → UnionF u v (.pair a b) z →
      UnionF a b (.pair x y) z

theorem unionMember_of_finite {n t} (h : Member (towerList n) n t true) :
    UnionMember t :=
  (unionMember_iff t).mpr ⟨n,(towerBool_member n t true).mp h⟩

theorem finiteMember_of_union {n t} (h : UnionMember t) (hn : leaves t ≤ n) :
    Member (towerList n) n t true :=
  (towerBool_member n t true).mpr (towerBool_mono hn h)

theorem FLocal.to_union {n : Nat} {a b t z : NTerm}
    (h : FLocal (towerList n) n a b t z)
    (ha : Member (towerList n) n a true) (hb : Member (towerList n) n b true)
    (ht : Member (towerList n) n t true)
    (persist : Member (towerList n) n (.pair a b) false → ¬ UnionMember (.pair a b)) :
    UnionF a b t z := by
  have G := (tower_all n n (by omega)).1
  induction h with
  | inactive h => exact .inactive (persist h)
  | leaf h => exact .leaf (unionMember_of_finite h)
  | @node a b x y u v z h hx hy hz ix iy iz =>
    obtain ⟨hxm,hym⟩ := G.down x y ht
    have hu := FLocal.output_member hx hxm
    have hv := FLocal.output_member hy hym
    have vne := FLocal.active_output_ne_leaf hy h
    exact .node (unionMember_of_finite h)
      (ix ha hb hxm persist) (iy ha hb hym persist)
      (iz hu hv h (fun hfalse => union_inactive_of_stage
        ((towerBool_member n u true).mp hu) ((towerBool_member n v true).mp hv)
        ((towerBool_member n (.pair u v) false).mp hfalse) vne))

theorem UnionF.det {a b t u v : NTerm} (h : UnionF a b t u) (k : UnionF a b t v) :
    u = v := by
  induction h generalizing v with
  | inactive h =>
    cases k with
    | inactive _ => rfl
    | leaf k => exact False.elim (h k)
    | node k _ _ _ => exact False.elim (h k)
  | leaf h =>
    cases k with
    | inactive k => exact False.elim (k h)
    | leaf _ => rfl
  | node h hx hy hz ix iy iz =>
    cases k with
    | inactive k => exact False.elim (k h)
    | node _ kx ky kz =>
      have ex := ix kx
      have ey := iy ky
      subst_vars
      exact iz kz

theorem UnionF.output_member {a b t z : NTerm} (h : UnionF a b t z)
    (ht : UnionMember t) : UnionMember z := by
  induction h with
  | inactive _ => exact ht
  | leaf h => exact h
  | node h hx hy hz ix iy iz => exact iz h

theorem UnionF.output_ne_leaf {a b t z : NTerm} (h : UnionF a b t z)
    (ht : t ≠ .leaf) : z ≠ .leaf := by
  induction h with
  | inactive _ => exact ht
  | leaf _ => intro e; cases e
  | node h hx hy hz ix iy iz => exact iz (by intro e; cases e)

theorem UnionF.active_output_ne_leaf {a b t z : NTerm}
    (h : UnionF a b t z) (hact : UnionMember (.pair a b)) : z ≠ .leaf := by
  cases h with
  | inactive h => exact False.elim (h hact)
  | leaf h => intro e; cases e
  | node h hx hy hz => exact hz.output_ne_leaf (by intro e; cases e)

theorem UnionF.total {a b t : NTerm} (ht : UnionMember t) : ∃ z, UnionF a b t z ∧ UnionMember z := by
  classical
  by_cases hact : UnionMember (.pair a b)
  · let n := max (leaves (.pair a b)) (leaves t)
    have hm := finiteMember_of_union hact (n:=n) (by unfold n; omega)
    have htm := finiteMember_of_union ht (n:=n) (by unfold n; omega)
    have G := (tower_all n n (by omega)).1
    obtain ⟨ham,hbm⟩ := G.down a b hm
    obtain ⟨z,hz,hzm⟩ := FLocal.total_of_wf G.memberTotal G.down G.wf (a,b) t ham hbm htm
    exact ⟨z,FLocal.to_union hz ham hbm htm (fun hf => False.elim (by cases Member.det hm hf)),
      unionMember_of_finite hzm⟩
  · exact ⟨t,.inactive hact,ht⟩


theorem towerRank_regular1 {n : Nat} {q : Actor}
    (ha : towerBool n q.1 = true) (hb : towerBool n q.2 = true)
    (hreg : actorRoot q ≠ NTerm.pair (towerReserve n) .leaf) :
    towerRank (n+1) q = towerRank n q := by
  change (if actorRoot q = NTerm.pair (towerReserve n) .leaf then n+1
    else towerRank n (actorProject (.pair (towerReserve n) .leaf) q)) = towerRank n q
  rw [ite_eq_right hreg]
  have eq : actorProject (.pair (towerReserve n) .leaf) q = q :=
    Prod.ext (towerBool_projection ha) (towerBool_projection hb)
  rw [eq]

theorem towerRank_active1 {n : Nat} {q : Actor}
    (h : towerBool n (actorRoot q) = true) : towerRank (n+1) q = towerRank n q := by
  have hxy := towerBool_down h
  have ina := (towerBool_member n (.pair (towerReserve n) .leaf) false).mp
    (tower_all n n (by omega)).2.2
  exact towerRank_regular1 hxy.1 hxy.2 (fun e => by rw [e,ina] at h; contradiction)

theorem towerRank_active {n m : Nat} {q : Actor} (hn : n ≤ m)
    (h : towerBool n (actorRoot q) = true) : towerRank m q = towerRank n q := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; rfl
    · have hi : n≤m := by omega
      rw [towerRank_active1 (towerBool_mono hi h), ih hi]

theorem towerRank_inactive (n : Nat) (q : Actor)
    (h : towerBool n (actorRoot q) = false) : towerRank n q = 0 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    by_cases eq : actorRoot q = NTerm.pair (towerReserve n) .leaf
    · rw [eq,towerBool,project.eq_def] at h
      simp [towerBool_leaf] at h
    · change (if actorRoot q = NTerm.pair (towerReserve n) .leaf then n+1
      else towerRank n (actorProject (.pair (towerReserve n) .leaf) q)) = 0
      rw [ite_eq_right eq]
      change towerBool n (project (.pair (towerReserve n) .leaf) (actorRoot q)) = false at h
      unfold actorRoot at h eq
      rw [project_pair_ne eq] at h
      exact ih _ h

def unionRank (q : Actor) : Nat := towerRank (leaves (actorRoot q)) q

theorem unionRank_active_stage {n : Nat} {q : Actor}
    (h : towerBool n (actorRoot q) = true) : unionRank q = towerRank n q := by
  unfold unionRank
  by_cases e : n ≤ leaves (actorRoot q)
  · exact towerRank_active e h
  · have b : towerBool (leaves (actorRoot q)) (actorRoot q) = true := by
      rw [← towerBool_stable_small (n:=leaves (actorRoot q)) (m:=n) (by omega) (by omega)]
      exact h
    exact (towerRank_active (by omega) b).symm

theorem unionRank_inactive {q : Actor} (h : ¬ UnionMember (actorRoot q)) : unionRank q = 0 := by
  have e : unionBool (actorRoot q) = false := by
    unfold UnionMember at h
    cases he : unionBool (actorRoot q) with
    | false => rfl
    | true => exact False.elim (h he)
  exact towerRank_inactive _ _ e

theorem unionRank_stage {n : Nat} {q : Actor} (h : leaves (actorRoot q) ≤ n) :
    unionRank q = towerRank n q := by
  classical
  by_cases e : UnionMember (actorRoot q)
  · exact unionRank_active_stage (towerBool_mono h e)
  · rw [unionRank_inactive e]
    have ht : towerBool n (actorRoot q) = false := by
      cases h' : towerBool n (actorRoot q) with
      | false => rfl
      | true => exact False.elim (e ((unionMember_iff _).mpr ⟨n,h'⟩))
    exact (towerRank_inactive n q ht).symm

def UnionStep (p q : Actor) : Prop :=
  UnionMember (actorRoot q) ∧ ∃ x y : NTerm,
    UnionMember x ∧ UnionMember y ∧ UnionF q.1 q.2 x p.1 ∧ UnionF q.1 q.2 y p.2

theorem UnionStep.strict {p q : Actor} (h : UnionStep p q) : unionRank p < unionRank q := by
  obtain ⟨hact,x,y,hx,hy,fx,fy⟩ := h
  let n := max (max (leaves (actorRoot p)) (leaves (actorRoot q))) (max (leaves x) (leaves y))
  have np : leaves (actorRoot p) ≤ n := by unfold n; omega
  have nq : leaves (actorRoot q) ≤ n := by unfold n; omega
  have nx : leaves x ≤ n := by unfold n; omega
  have ny : leaves y ≤ n := by unfold n; omega
  have hm := finiteMember_of_union hact nq
  have xm := finiteMember_of_union hx nx
  have ym := finiteMember_of_union hy ny
  have G := (tower_all n n (by omega)).1
  obtain ⟨ha,hb⟩ := G.down q.1 q.2 hm
  obtain ⟨u,hu,hum⟩ := FLocal.total_of_wf G.memberTotal G.down G.wf q x ha hb xm
  obtain ⟨v,hv,hvm⟩ := FLocal.total_of_wf G.memberTotal G.down G.wf q y ha hb ym
  have eu := UnionF.det (FLocal.to_union hu ha hb xm (fun hf => False.elim (by cases Member.det hm hf))) fx
  have ev := UnionF.det (FLocal.to_union hv ha hb ym (fun hf => False.elim (by cases Member.det hm hf))) fy
  rw [eu] at hu
  rw [ev] at hv
  have step : ActorStep (towerList n) n p q := ⟨hm,x,y,xm,ym,hu,hv⟩
  rw [unionRank_stage np,unionRank_stage nq]
  exact (towerList_height n).strict p q step

theorem UnionStep.wf : WellFounded UnionStep := by
  apply Subrelation.wf (r:=InvImage (fun a b : Nat => a < b) unionRank)
  · intro p q h
    exact UnionStep.strict h
  · exact InvImage.wf unionRank Nat.lt_wfRel.wf


theorem UnionStep.allLower (q : Actor) (k : Nat) (hk : k < unionRank q) :
    ∃ p, UnionStep p q ∧ unionRank p = k := by
  let n := leaves (actorRoot q)
  have hk' : k < towerRank n q := hk
  have hact : towerBool n (actorRoot q) = true := by
    cases e : towerBool n (actorRoot q) with
    | true => rfl
    | false => have hb := towerRank_inactive n q e; omega
  have hm := (towerBool_member n (actorRoot q) true).mpr hact
  obtain ⟨p,hs,hr⟩ := (towerList_height n).allLower q k hk'
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := hs
  have G := (tower_all n n (by omega)).1
  obtain ⟨ham,hbm⟩ := G.down q.1 q.2 hm
  have fx' := FLocal.to_union fx ham hbm hx (fun hf => False.elim (by cases Member.det hm hf))
  have fy' := FLocal.to_union fy ham hbm hy (fun hf => False.elim (by cases Member.det hm hf))
  refine ⟨p,⟨unionMember_of_finite hm,x,y,unionMember_of_finite hx,unionMember_of_finite hy,fx',fy'⟩,?_⟩
  cases b : towerBool n (actorRoot p) with
  | true => exact (unionRank_active_stage b).trans hr
  | false =>
    have pa := (towerBool_member n p.1 true).mp (FLocal.output_member fx hx)
    have pb := (towerBool_member n p.2 true).mp (FLocal.output_member fy hy)
    have ne := FLocal.active_output_ne_leaf fy hm
    rw [unionRank_inactive (union_inactive_of_stage pa pb b ne)]
    exact (towerRank_inactive n p b).symm.trans hr

theorem UnionStep.coverage_pos (k : Nat) (hk : 0 < k) :
    ∃ q : Actor, UnionMember q.1 ∧ UnionMember q.2 ∧ unionRank q = k := by
  obtain ⟨q,hq1,hq2,hr⟩ := (towerList_height k).coverage k (by omega)
  have ha : towerBool k (actorRoot q) = true := by
    cases e : towerBool k (actorRoot q) with
    | true => rfl
    | false =>
      have hi := towerRank_inactive k q e
      omega
  exact ⟨q,unionMember_of_finite hq1,unionMember_of_finite hq2,
    (unionRank_active_stage ha).trans hr⟩

theorem UnionStep.coverage (k : Nat) :
    ∃ q : Actor, UnionMember q.1 ∧ UnionMember q.2 ∧ unionRank q = k := by
  cases k with
  | succ k => exact UnionStep.coverage_pos (k+1) (by omega)
  | zero =>
    obtain ⟨q,hq1,hq2,hqr⟩ := UnionStep.coverage_pos 1 (by omega)
    obtain ⟨p,hp,hpr⟩ := UnionStep.allLower q 0 (by omega)
    obtain ⟨_,x,y,hx,hy,fx,fy⟩ := hp
    exact ⟨p,UnionF.output_member fx hx, UnionF.output_member fy hy,hpr⟩

theorem UnionF.to_stage {n : Nat} {a b t z : NTerm}
    (h : UnionF a b t z) (ha : UnionMember a) (hb : UnionMember b) (ht : UnionMember t)
    (nab : leaves (.pair a b) ≤ n) (nt : leaves t ≤ n) :
    FLocal (towerList n) n a b t z := by
  have am := finiteMember_of_union ha (by simp [leaves] at nab; omega : leaves a ≤ n)
  have bm := finiteMember_of_union hb (by simp [leaves] at nab; omega : leaves b ≤ n)
  have tm := finiteMember_of_union ht nt
  have G := (tower_all n n (by omega)).1
  obtain ⟨z',hz',_⟩ := FLocal.total_of_wf G.memberTotal G.down G.wf (a,b) t am bm tm
  have h' := FLocal.to_union hz' am bm tm (fun hf => by
    intro hact
    have htrue := finiteMember_of_union hact nab
    cases Member.det htrue hf)
  have e := UnionF.det h' h
  rw [e] at hz'
  exact hz'

def UnionReflectInactive : Prop :=
  ∀ {a b x y u v : NTerm},
    UnionMember a → UnionMember b → UnionMember x → UnionMember y →
    UnionF a b x u → UnionF a b y v →
    ¬ UnionMember (.pair x y) → ¬ UnionMember (.pair u v)

theorem union_reflect : UnionReflectInactive := by
  intro a b x y u v ha hb hx hy fx fy hf ht
  let n := leaves (.pair a b) + leaves (.pair x y) + leaves (.pair u v)
  have nab : leaves (.pair a b) ≤ n := by unfold n; omega
  have nx : leaves x ≤ n := by unfold n; simp [leaves]; omega
  have ny : leaves y ≤ n := by unfold n; simp [leaves]; omega
  have nuv : leaves (.pair u v) ≤ n := by unfold n; omega
  have f1 := UnionF.to_stage fx ha hb hx nab nx
  have f2 := UnionF.to_stage fy ha hb hy nab ny
  have G := (tower_all n n (by omega)).1
  obtain ⟨b,hb'⟩ := G.memberTotal (.pair x y)
  cases b with
  | true => exact hf (unionMember_of_finite hb')
  | false =>
    have hz := G.reflect (finiteMember_of_union ha (by simp [leaves] at nab; omega))
      (finiteMember_of_union hb (by simp [leaves] at nab; omega))
      (finiteMember_of_union hx nx) (finiteMember_of_union hy ny) f1 f2 hb'
    cases Member.det hz (finiteMember_of_union ht nuv)

def UnionLD : Prop :=
  ∀ {a b x y t u v w p z : NTerm},
    UnionMember a → UnionMember b → UnionMember x → UnionMember y → UnionMember t →
    UnionF a b x u → UnionF a b y v →
    UnionF x y t w → UnionF a b t p →
    UnionF u v p z → UnionF a b w z

theorem union_ld : UnionLD := by
  intro a b x y t u v w p z ha hb hx hy ht fx fy fw fp fz
  let n := leaves (.pair a b) + leaves (.pair x y) + leaves (.pair u v) + leaves t +
    leaves w + leaves p
  have nab : leaves (.pair a b) ≤ n := by unfold n; omega
  have nxy : leaves (.pair x y) ≤ n := by unfold n; omega
  have nuv : leaves (.pair u v) ≤ n := by unfold n; omega
  have nx : leaves x ≤ n := by simp [leaves] at nxy; omega
  have ny : leaves y ≤ n := by simp [leaves] at nxy; omega
  have nt : leaves t ≤ n := by unfold n; omega
  have nw : leaves w ≤ n := by unfold n; omega
  have np : leaves p ≤ n := by unfold n; omega
  have hu := UnionF.output_member fx hx
  have hv := UnionF.output_member fy hy
  have hw := UnionF.output_member fw ht
  have hp := UnionF.output_member fp ht
  have f1 := UnionF.to_stage fx ha hb hx nab nx
  have f2 := UnionF.to_stage fy ha hb hy nab ny
  have f3 := UnionF.to_stage fw hx hy ht nxy nt
  have f4 := UnionF.to_stage fp ha hb ht nab nt
  have f5 := UnionF.to_stage fz hu hv hp nuv np
  have ham := finiteMember_of_union ha (by simp [leaves] at nab; omega : leaves a ≤ n)
  have hbm := finiteMember_of_union hb (by simp [leaves] at nab; omega : leaves b ≤ n)
  have G := (tower_all n n (by omega)).1
  have fl := G.toTotalChart.ldClosure G.reflect ham hbm
    (finiteMember_of_union hx nx) (finiteMember_of_union hy ny) (finiteMember_of_union ht nt)
    f1 f2 f3 f4 f5
  exact FLocal.to_union fl ham hbm (finiteMember_of_union hw nw) (fun hf => by
    intro hs
    cases Member.det hf (finiteMember_of_union hs nab))

end NativeLazyReceipt

#print axioms NativeLazyReceipt.unionMember_iff
#print axioms NativeLazyReceipt.UnionF.total
#print axioms NativeLazyReceipt.UnionStep.strict
#print axioms NativeLazyReceipt.UnionStep.wf
#print axioms NativeLazyReceipt.UnionStep.allLower
#print axioms NativeLazyReceipt.UnionStep.coverage
#print axioms NativeLazyReceipt.union_reflect
#print axioms NativeLazyReceipt.union_ld

