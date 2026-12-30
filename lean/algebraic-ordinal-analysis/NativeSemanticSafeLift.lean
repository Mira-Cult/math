import NativeSafeLiftUnion
namespace NativeLazyReceipt
namespace Semantic
set_option maxHeartbeats 1000000

abbrev Carrier := NTerm → Prop

inductive F (M : Carrier) : NTerm → NTerm → NTerm → NTerm → Prop where
  | inactive {a b t} : ¬ M (.pair a b) → F M a b t t
  | leaf {a b} : M (.pair a b) → F M a b .leaf (.pair a b)
  | node {a b x y u v z} : M (.pair a b) →
      F M a b x u → F M a b y v → F M u v (.pair a b) z → F M a b (.pair x y) z

def Step (M : Carrier) (p q : Actor) : Prop :=
  M (actorRoot q) ∧ ∃ x y, M x ∧ M y ∧ F M q.1 q.2 x p.1 ∧ F M q.1 q.2 y p.2

def Down (M : Carrier) : Prop := ∀ a b, M (.pair a b) → M a ∧ M b

def Reflect (M : Carrier) : Prop :=
  ∀ {a b x y u v}, M a → M b → M x → M y →
    F M a b x u → F M a b y v → ¬ M (.pair x y) → ¬ M (.pair u v)

def LD (M : Carrier) : Prop :=
  ∀ {a b x y t u v w p z}, M a → M b → M x → M y → M t →
    F M a b x u → F M a b y v → F M x y t w → F M a b t p →
    F M u v p z → F M a b w z

structure Good (M : Carrier) : Prop where
  leaf : M .leaf
  down : Down M
  wf : WellFounded (Step M)
  reflect : Reflect M
  ld : LD M

theorem F.det {M a b t u v} (h : F M a b t u) (k : F M a b t v) : u=v := by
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

theorem F.member {M a b t z} (h : F M a b t z) (ht : M t) : M z := by
  induction h with
  | inactive _ => exact ht
  | leaf h => exact h
  | node h hx hy hz ix iy iz => exact iz h

theorem F.nonleaf {M a b t z} (h : F M a b t z) (ht : t ≠ .leaf) : z ≠ .leaf := by
  induction h with
  | inactive _ => exact ht
  | leaf _ => intro e; cases e
  | node h hx hy hz ix iy iz => exact iz (by intro e; cases e)

theorem F.active_nonleaf {M a b t z} (h : F M a b t z) (ha : M (.pair a b)) :
    z ≠ .leaf := by
  cases h with
  | inactive h => exact False.elim (h ha)
  | leaf _ => intro e; cases e
  | node _ _ _ hz => exact hz.nonleaf (by intro e; cases e)

theorem F.total {M : Carrier} (hd : Down M) (wf : WellFounded (Step M)) :
    ∀ (q : Actor) (t : NTerm), M t → ∃ z, F M q.1 q.2 t z ∧ M z := by
  classical
  intro q
  induction q using wf.induction with
  | h q ih =>
    intro t ht
    by_cases hact : M (actorRoot q)
    · induction t with
      | leaf => exact ⟨actorRoot q,.leaf hact,hact⟩
      | pair x y ix iy =>
        obtain ⟨hx,hy⟩ := hd x y ht
        obtain ⟨u,fx,hu⟩ := ix hx
        obtain ⟨v,fy,hv⟩ := iy hy
        obtain ⟨z,fz,hz⟩ := ih (u,v) ⟨hact,x,y,hx,hy,fx,fy⟩ (actorRoot q) hact
        exact ⟨z,.node hact fx fy fz,hz⟩
    · exact ⟨t,.inactive hact,ht⟩

def Lift (M : Carrier) (r : NTerm) : Carrier := fun t => M (project r t)

theorem project_old {M : Carrier} {r t : NTerm} (hd : Down M) (hi : ¬ M r) (ht : M t) :
    project r t = t := by
  induction t with
  | leaf => simp [project]
  | pair a b ha hb =>
    have e : NTerm.pair a b ≠ r := fun e => hi (e ▸ ht)
    rw [project_pair_ne e,ha (hd a b ht).1,hb (hd a b ht).2]

theorem old_member_lift {M : Carrier} {r t : NTerm}
    (hd : Down M) (hi : ¬ M r) (ht : M t) : Lift M r t := by
  unfold Lift
  rw [project_old hd hi ht]
  exact ht

theorem section_member {M : Carrier} (r t : NTerm) :
    Lift M r (sectionMap r t) ↔ M t := by
  unfold Lift
  rw [project_section]

theorem special_member {M : Carrier} {reserve : NTerm} (hl : M .leaf) :
    Lift M (.pair reserve .leaf) (.pair reserve .leaf) := by
  unfold Lift
  rw [project.eq_def]
  simpa using hl

theorem lift_down {M : Carrier} {reserve : NTerm} (hd : Down M)
    (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve) (hl : M .leaf) :
    Down (Lift M (.pair reserve .leaf)) := by
  intro a b hm
  by_cases e : NTerm.pair a b = NTerm.pair reserve .leaf
  · injection e with e1 e2
    subst_vars
    exact ⟨old_member_lift hd hi hr,old_member_lift hd hi hl⟩
  · unfold Lift at hm ⊢
    rw [project_pair_ne e] at hm
    exact hd _ _ hm

theorem root_project {M : Carrier} {reserve a b : NTerm}
    (hd : Down M) (hi : ¬ M (.pair reserve .leaf))
    (hr : M reserve) (hl : M .leaf) (hm : Lift M (.pair reserve .leaf) (.pair a b)) :
    F M (project (.pair reserve .leaf) a) (project (.pair reserve .leaf) b)
      .leaf (project (.pair reserve .leaf) (.pair a b)) := by
  by_cases e : NTerm.pair a b = NTerm.pair reserve .leaf
  · injection e with e1 e2
    subst_vars
    rw [project_old hd hi hr,project_old hd hi hl,project.eq_def]
    simp
    exact .inactive hi
  · unfold Lift at hm
    rw [project_pair_ne e] at hm ⊢
    exact .leaf hm

theorem inactive_project {M : Carrier} {reserve a b : NTerm} (hl : M .leaf)
    (h : ¬ Lift M (.pair reserve .leaf) (.pair a b)) :
    ¬ M (.pair (project (.pair reserve .leaf) a) (project (.pair reserve .leaf) b)) := by
  have e : NTerm.pair a b ≠ NTerm.pair reserve .leaf := by
    intro e
    unfold Lift at h
    rw [e,project.eq_def] at h
    simp at h
    exact h hl
  unfold Lift at h
  rw [project_pair_ne e] at h
  exact h

theorem F.project_lift {M : Carrier} {reserve a b t z : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve)
    (h : F (Lift M (.pair reserve .leaf)) a b t z)
    (ha : Lift M (.pair reserve .leaf) a) (hb : Lift M (.pair reserve .leaf) b)
    (ht : Lift M (.pair reserve .leaf) t) :
    F M (project (.pair reserve .leaf) a) (project (.pair reserve .leaf) b)
      (project (.pair reserve .leaf) t) (project (.pair reserve .leaf) z) := by
  induction h with
  | inactive h => exact .inactive (inactive_project G.leaf h)
  | leaf h =>
    rw [project_old G.down hi G.leaf]
    exact root_project G.down hi hr G.leaf h
  | @node a b x y u v z h hx hy hz ix iy iz =>
    obtain ⟨hxm,hym⟩ := lift_down G.down hi hr G.leaf x y ht
    exact G.ld ha hb hxm hym G.leaf (ix ha hb hxm) (iy ha hb hym)
      (root_project G.down hi hr G.leaf ht) (root_project G.down hi hr G.leaf h)
      (iz (hx.member hxm) (hy.member hym) h)

theorem Step.target_regular {M : Carrier} {p q : Actor} (reserve : NTerm)
    (h : Step M p q) : actorRoot p ≠ NTerm.pair reserve .leaf := by
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := h
  intro e
  unfold actorRoot at e
  injection e with _ eb
  exact fy.active_nonleaf ha eb

theorem Step.project_regular {M : Carrier} {reserve : NTerm} {p q : Actor}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve)
    (reg : actorRoot q ≠ NTerm.pair reserve .leaf)
    (h : Step (Lift M (.pair reserve .leaf)) p q) :
    Step M (actorProject (.pair reserve .leaf) p) (actorProject (.pair reserve .leaf) q) := by
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := h
  have hq := lift_down G.down hi hr G.leaf q.1 q.2 ha
  have hroot := ha
  unfold Lift actorRoot at hroot
  rw [project_pair_ne reg] at hroot
  exact ⟨hroot,project (.pair reserve .leaf) x,project (.pair reserve .leaf) y,hx,hy,
    F.project_lift G hi hr fx hq.1 hq.2 hx,F.project_lift G hi hr fy hq.1 hq.2 hy⟩

theorem Step.wf_lift {M : Carrier} {reserve : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve) :
    WellFounded (Step (Lift M (.pair reserve .leaf))) := by
  have regular : ∀ (o : Actor), Acc (Step M) o →
      ∀ q, actorProject (.pair reserve .leaf) q = o →
        actorRoot q ≠ NTerm.pair reserve .leaf →
          Acc (Step (Lift M (.pair reserve .leaf))) q := by
    intro o ho
    induction ho with
    | intro o h ih =>
      intro q eq reg
      apply Acc.intro
      intro p hp
      have st := Step.project_regular G hi hr reg hp
      rw [eq] at st
      exact ih _ st p rfl (Step.target_regular reserve hp)
  apply WellFounded.intro
  intro q
  apply Acc.intro
  intro p hp
  exact regular _ (G.wf.apply _) p rfl (Step.target_regular reserve hp)

theorem reflect_lift {M : Carrier} {reserve : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve) :
    Reflect (Lift M (.pair reserve .leaf)) := by
  intro a b x y u v ha hb hx hy fx fy hxy
  classical
  by_cases act : Lift M (.pair reserve .leaf) (.pair a b)
  · have fx' := F.project_lift G hi hr fx ha hb hx
    have fy' := F.project_lift G hi hr fy ha hb hy
    have hold := G.reflect ha hb hx hy fx' fy' (inactive_project G.leaf hxy)
    have reg : NTerm.pair u v ≠ NTerm.pair reserve .leaf := by
      intro e
      injection e with _ eb
      exact fy.active_nonleaf act eb
    unfold Lift
    rw [project_pair_ne reg]
    exact hold
  · have eu := F.det fx (.inactive act)
    have ev := F.det fy (.inactive act)
    subst_vars
    exact hxy


theorem F.active_on_special {M : Carrier} {reserve a b : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve)
    (hact : Lift M (.pair reserve .leaf) (.pair a b)) :
    F (Lift M (.pair reserve .leaf)) a b (.pair reserve .leaf) (.pair a b) := by
  let r := NTerm.pair reserve .leaf
  have hd := lift_down G.down hi hr G.leaf
  have hab := hd a b hact
  have hres := old_member_lift G.down hi hr
  have hl := old_member_lift G.down hi G.leaf
  obtain ⟨u,hu,_⟩ := F.total hd (Step.wf_lift G hi hr) (a,b) reserve hres
  have hy : F (Lift M r) a b .leaf (.pair a b) := .leaf hact
  have pu := F.project_lift G hi hr hu hab.1 hab.2 hres
  have py := F.project_lift G hi hr hy hab.1 hab.2 hl
  rw [project_old G.down hi hr] at pu
  rw [project_old G.down hi G.leaf] at py
  have hfalse := G.reflect hab.1 hab.2 hr G.leaf pu py hi
  have reg : NTerm.pair u (NTerm.pair a b) ≠ r := by
    intro e
    injection e with _ eb
    cases eb
  have hfalse' : ¬ Lift M r (.pair u (.pair a b)) := by
    unfold Lift
    rw [project_pair_ne reg]
    exact hfalse
  exact .node hact hu hy (.inactive hfalse')

theorem F.section_lift {M : Carrier} {reserve a b t z : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve)
    (h : F M a b t z) :
    F (Lift M (.pair reserve .leaf))
      (sectionMap (.pair reserve .leaf) a) (sectionMap (.pair reserve .leaf) b)
      (sectionMap (.pair reserve .leaf) t) (sectionMap (.pair reserve .leaf) z) := by
  induction h with
  | inactive h =>
    apply F.inactive
    intro hm
    exact h ((section_member _ (.pair _ _)).mp hm)
  | leaf h => exact F.active_on_special G hi hr ((section_member _ (.pair _ _)).mpr h)
  | node h hx hy hz ix iy iz => exact .node ((section_member _ (.pair _ _)).mpr h) ix iy iz

theorem F.special_SH {M : Carrier} {reserve t : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve)
    (ht : Lift M (.pair reserve .leaf) t) :
    F (Lift M (.pair reserve .leaf)) reserve .leaf t
      (sectionMap (.pair reserve .leaf) (project (.pair reserve .leaf) t)) := by
  let r := NTerm.pair reserve .leaf
  have hact := special_member (reserve:=reserve) G.leaf
  induction t with
  | leaf =>
    rw [project_old G.down hi G.leaf,sectionMap]
    exact .leaf hact
  | pair x y ix iy =>
    obtain ⟨hxm,hym⟩ := lift_down G.down hi hr G.leaf x y ht
    have hx := ix hxm
    have hy := iy hym
    by_cases e : NTerm.pair x y = r
    · have hp : project r (NTerm.pair x y) = .leaf := by rw [e,project.eq_def]; simp
      change F (Lift M r) reserve .leaf (.pair x y) (sectionMap r (project r (.pair x y)))
      rw [hp,sectionMap]
      have hfalse : ¬ M (.pair (project r x) (project r y)) := by
        unfold r at e
        injection e with e1 e2
        subst_vars
        rw [project_old G.down hi hr,project_old G.down hi G.leaf]
        exact hi
      have hfalse' : ¬ Lift M r (sectionMap r (.pair (project r x) (project r y))) :=
        fun hm => hfalse ((section_member _ _).mp hm)
      exact .node hact hx hy (.inactive hfalse')
    · change F (Lift M r) reserve .leaf (.pair x y) (sectionMap r (project r (.pair x y)))
      rw [project_pair_ne e,sectionMap]
      unfold Lift at ht
      rw [project_pair_ne e] at ht
      exact .node hact hx hy (F.active_on_special G hi hr ((section_member _ _).mpr ht))

theorem Step.lift_regular {M : Carrier} {reserve : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve)
    (q o : Actor) (reg : actorRoot q ≠ NTerm.pair reserve .leaf)
    (h : Step M o (actorProject (.pair reserve .leaf) q)) :
    ∃ p, Step (Lift M (.pair reserve .leaf)) p q ∧
      actorProject (.pair reserve .leaf) p = o := by
  let r := NTerm.pair reserve .leaf
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩ := h
  have hact : Lift M r (actorRoot q) := by
    unfold Lift actorRoot
    rw [project_pair_ne reg]
    exact ha
  have hab := lift_down G.down hi hr G.leaf q.1 q.2 hact
  have hxm := old_member_lift G.down hi hx
  have hym := old_member_lift G.down hi hy
  have hd := lift_down G.down hi hr G.leaf
  have wf := Step.wf_lift G hi hr
  obtain ⟨u,hu,_⟩ := F.total hd wf q x hxm
  obtain ⟨v,hv,_⟩ := F.total hd wf q y hym
  have pu := F.project_lift G hi hr hu hab.1 hab.2 hxm
  have pv := F.project_lift G hi hr hv hab.1 hab.2 hym
  rw [project_old G.down hi hx] at pu
  rw [project_old G.down hi hy] at pv
  exact ⟨(u,v),⟨hact,x,y,hxm,hym,hu,hv⟩,Prod.ext (F.det pu fx) (F.det pv fy)⟩


abbrev Value (M : Carrier) := {t : NTerm // M t}
abbrev VActor (M : Carrier) := Value M × Value M
def rawActor {M : Carrier} (q : VActor M) : Actor := (q.1.val,q.2.val)
def VStep (M : Carrier) (p q : VActor M) : Prop := Step M (rawActor p) (rawActor q)

structure Total (M : Carrier) : Prop where
  leaf : M .leaf
  down : Down M
  wf : WellFounded (Step M)

noncomputable def Total.eval {M : Carrier} (G : Total M)
    (q : VActor M) (t : Value M) : Value M :=
  let h := F.total G.down G.wf (rawActor q) t.val t.property
  ⟨Classical.choose h,(Classical.choose_spec h).2⟩

theorem Total.receipt {M : Carrier} (G : Total M) (q : VActor M) (t : Value M) :
    F M q.1.val q.2.val t.val (G.eval q t).val := by
  unfold Total.eval
  exact (Classical.choose_spec (F.total G.down G.wf (rawActor q) t.val t.property)).1

theorem Total.unique {M : Carrier} (G : Total M) (q : VActor M) (t u : Value M)
    (h : F M q.1.val q.2.val t.val u.val) : G.eval q t = u :=
  Subtype.ext (F.det (G.receipt q t) h)

def Total.root {M : Carrier} (_G : Total M) (q : VActor M)
    (h : M (actorRoot (rawActor q))) : Value M := ⟨actorRoot (rawActor q),h⟩

theorem Total.eval_inactive {M : Carrier} (G : Total M) (q : VActor M)
    (t : Value M) (h : ¬ M (actorRoot (rawActor q))) : G.eval q t = t :=
  G.unique q t t (.inactive h)

theorem Total.eval_leaf {M : Carrier} (G : Total M) (q : VActor M)
    (h : M (actorRoot (rawActor q))) : G.eval q ⟨.leaf,G.leaf⟩ = G.root q h :=
  G.unique q _ _ (.leaf h)

theorem Total.eval_node {M : Carrier} (G : Total M) (q : VActor M)
    (h : M (actorRoot (rawActor q))) (x y : Value M) (hxy : M (.pair x.val y.val)) :
    G.eval q ⟨.pair x.val y.val,hxy⟩ = G.eval (G.eval q x,G.eval q y) (G.root q h) :=
  G.unique q _ _ (.node h (G.receipt q x) (G.receipt q y)
    (G.receipt (G.eval q x,G.eval q y) (G.root q h)))

theorem Total.eval_step {M : Carrier} (G : Total M) (q : VActor M)
    (h : M (actorRoot (rawActor q))) (x y : Value M) :
    VStep M (G.eval q x,G.eval q y) q :=
  ⟨h,x.val,y.val,x.property,y.property,G.receipt q x,G.receipt q y⟩

theorem Total.vwf {M : Carrier} (G : Total M) : WellFounded (VStep M) := InvImage.wf rawActor G.wf

theorem Total.eval_ld {M : Carrier} (G : Total M) (reflect : Reflect M) :
    ∀ (q s : VActor M) (t : Value M), G.eval q (G.eval s t) =
      G.eval (G.eval q s.1,G.eval q s.2) (G.eval q t) := by
  classical
  intro q
  induction q using G.vwf.induction with
  | h q ihq =>
    intro s
    induction s using G.vwf.induction with
    | h s ihs =>
      intro t
      by_cases hq : M (actorRoot (rawActor q))
      · by_cases hs : M (actorRoot (rawActor s))
        · induction t using (InvImage.wf (fun t : Value M => leaves t.val) Nat.lt_wfRel.wf).induction with
          | h t iht =>
            cases e : t.val with
            | leaf =>
              have et : t = ⟨NTerm.leaf,G.leaf⟩ := Subtype.ext e
              rw [et,G.eval_leaf s hs,G.eval_leaf q hq]
              exact G.eval_node q hq s.1 s.2 hs
            | pair a b =>
              have hxy : M (.pair a b) := e ▸ t.property
              let x : Value M := ⟨a,(G.down a b hxy).1⟩
              let y : Value M := ⟨b,(G.down a b hxy).2⟩
              have et : t = ⟨NTerm.pair x.val y.val,hxy⟩ := Subtype.ext e
              have xlt : InvImage (fun a b : Nat => a < b) (fun t : Value M => leaves t.val) x t := by
                change leaves a < leaves t.val
                rw [e]
                simp [leaves]
                have hp := leaves_pos b
                omega
              have ylt : InvImage (fun a b : Nat => a < b) (fun t : Value M => leaves t.val) y t := by
                change leaves b < leaves t.val
                rw [e]
                simp [leaves]
                have hp := leaves_pos a
                omega
              have ex := iht x xlt
              have ey := iht y ylt
              rw [et,G.eval_node s hs x y hxy,G.eval_node q hq x y hxy]
              rw [ihs (G.eval s x,G.eval s y) (G.eval_step s hs x y) (G.root s hs)]
              rw [ihq (G.eval q s.1,G.eval q s.2) (G.eval_step q hq s.1 s.2)
                (G.eval q x,G.eval q y) (G.root q hq)]
              change G.eval (G.eval q (G.eval s x),G.eval q (G.eval s y)) (G.eval q (G.root s hs)) =
                G.eval (G.eval (G.eval q s.1,G.eval q s.2) (G.eval q x),
                  G.eval (G.eval q s.1,G.eval q s.2) (G.eval q y))
                  (G.eval (G.eval q s.1,G.eval q s.2) (G.root q hq))
              rw [ex,ey]
              exact congrArg _ (G.eval_node q hq s.1 s.2 hs)
        · have hnew : ¬ M (actorRoot (rawActor (G.eval q s.1,G.eval q s.2))) :=
            reflect q.1.property q.2.property s.1.property s.2.property
              (G.receipt q s.1) (G.receipt q s.2) hs
          rw [G.eval_inactive s t hs,G.eval_inactive _ _ hnew]
      · simp only [G.eval_inactive q _ hq]

theorem Total.ldClosure {M : Carrier} (G : Total M) (reflect : Reflect M) : LD M := by
  intro a b x y t u v w p z ha hb hx hy ht fx fy fw fp fz
  let A : VActor M := (⟨a,ha⟩,⟨b,hb⟩)
  let B : VActor M := (⟨x,hx⟩,⟨y,hy⟩)
  let T : Value M := ⟨t,ht⟩
  let U : Value M := ⟨u,fx.member hx⟩
  let V : Value M := ⟨v,fy.member hy⟩
  let W : Value M := ⟨w,fw.member ht⟩
  let P : Value M := ⟨p,fp.member ht⟩
  let Z : Value M := ⟨z,fz.member P.property⟩
  have eu := G.unique A B.1 U fx
  have ev := G.unique A B.2 V fy
  have ew := G.unique B T W fw
  have ep := G.unique A T P fp
  have ez := G.unique (U,V) P Z fz
  have law := G.eval_ld reflect A B T
  rw [ew,eu,ev,ep,ez] at law
  have recv := G.receipt A W
  rw [law] at recv
  exact recv

theorem Good.lift {M : Carrier} {reserve : NTerm}
    (G : Good M) (hi : ¬ M (.pair reserve .leaf)) (hr : M reserve) :
    Good (Lift M (.pair reserve .leaf)) := by
  let T : Total (Lift M (.pair reserve .leaf)) :=
    ⟨old_member_lift G.down hi G.leaf,lift_down G.down hi hr G.leaf,Step.wf_lift G hi hr⟩
  let refl : Reflect (Lift M (.pair reserve .leaf)) := reflect_lift G hi hr
  exact ⟨T.leaf,T.down,T.wf,refl,T.ldClosure refl⟩


theorem unionF_iff {a b t z : NTerm} : F UnionMember a b t z ↔ UnionF a b t z := by
  constructor
  · intro h
    induction h with
    | inactive h => exact .inactive h
    | leaf h => exact .leaf h
    | node h hx hy hz ix iy iz => exact .node h ix iy iz
  · intro h
    induction h with
    | inactive h => exact .inactive h
    | leaf h => exact .leaf h
    | node h hx hy hz ix iy iz => exact .node h ix iy iz

theorem unionStep_iff (p q : Actor) : Step UnionMember p q ↔ UnionStep p q := by
  constructor <;> rintro ⟨ha,x,y,hx,hy,fx,fy⟩
  · exact ⟨ha,x,y,hx,hy,unionF_iff.mp fx,unionF_iff.mp fy⟩
  · exact ⟨ha,x,y,hx,hy,unionF_iff.mpr fx,unionF_iff.mpr fy⟩

theorem unionGood : Good UnionMember := by
  refine ⟨?_,fun a b => UnionMember.down (a:=a) (b:=b),?_,?_,?_⟩
  · exact (unionMember_iff _).mpr ⟨0,towerBool_leaf 0⟩
  · exact Subrelation.wf (fun {p q} h => (unionStep_iff p q).mp h) UnionStep.wf
  · intro a b x y u v ha hb hx hy fx fy hi
    exact union_reflect ha hb hx hy (unionF_iff.mp fx) (unionF_iff.mp fy) hi
  · intro a b x y t u v w p z ha hb hx hy ht fx fy fw fp fz
    exact unionF_iff.mpr (union_ld ha hb hx hy ht (unionF_iff.mp fx) (unionF_iff.mp fy)
      (unionF_iff.mp fw) (unionF_iff.mp fp) (unionF_iff.mp fz))

theorem reserve_leaves_succ (n : Nat) :
    leaves (towerReserve n) < leaves (towerReserve (n+1)) := by
  rw [towerReserve,leaves_section]
  simp [leaves,Nat.add_mul]
  exact Nat.mul_pos (leaves_pos _) (leaves_pos _)

theorem reserve_leaves_mono {n m : Nat} (hn : n ≤ m) :
    leaves (towerReserve n) ≤ leaves (towerReserve m) := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n; exact Nat.le_refl _
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (reserve_leaves_succ m))

theorem towerBool_stable_reserve {n m : Nat} {t : NTerm} (hn : n≤m)
    (ht : leaves t ≤ leaves (towerReserve n)) :
    towerBool m t = towerBool n t := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n; rfl
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; rfl
    · have hi : n≤m := by omega
      have hm : leaves t < leaves (NTerm.pair (towerReserve m) .leaf) := by
        simp [leaves]
        have hres := reserve_leaves_mono hi
        omega
      simp only [towerBool]
      rw [project_small hm,ih hi]

def omegaSpare : NTerm := .pair (.pair (towerReserve 1) .leaf) .leaf
def omegaRoot : NTerm := .pair omegaSpare .leaf
def OmegaMember : Carrier := Lift UnionMember omegaRoot

theorem omegaSpare_mem : UnionMember omegaSpare := by
  apply (unionMember_iff _).mpr
  refine ⟨2,?_⟩
  simp [omegaSpare,towerReserve,towerBool,sectionMap,project]

theorem omegaSpare_inactive : ¬ UnionMember omegaRoot := by
  have hfalse : towerBool 2 omegaRoot = false := by
    simp [omegaRoot,omegaSpare,towerReserve,towerBool,sectionMap,project]
  have hsize : leaves omegaRoot ≤ leaves (towerReserve 2) := by
    simp [omegaRoot,omegaSpare,towerReserve,sectionMap,leaves]
  intro h
  obtain ⟨n,hn⟩ := (unionMember_iff _).mp h
  by_cases e : 2 ≤ n
  · rw [towerBool_stable_reserve e hsize,hfalse] at hn
    cases hn
  · have hm := towerBool_mono (m:=2) (by omega) hn
    rw [hfalse] at hm
    cases hm

theorem omegaGood : Good OmegaMember := Good.lift unionGood omegaSpare_inactive omegaSpare_mem

def omegaActor : Actor := (omegaSpare,.leaf)
def omegaRank (q : Actor) : Option Nat :=
  if actorRoot q = omegaRoot then none else some (unionRank (actorProject omegaRoot q))

def RankLT : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | some _, none => True
  | none, _ => False

theorem omegaRank_top : omegaRank omegaActor = none := by
  simp [omegaRank,omegaActor,actorRoot,omegaRoot]

theorem omegaRank_strict {p q : Actor} (h : Step OmegaMember p q) :
    RankLT (omegaRank p) (omegaRank q) := by
  have reg := Step.target_regular omegaSpare h
  change actorRoot p ≠ omegaRoot at reg
  unfold omegaRank
  rw [ite_eq_right reg]
  by_cases e : actorRoot q = omegaRoot
  · rw [ite_eq_left e]
    trivial
  · rw [ite_eq_right e]
    have st := Step.project_regular unionGood omegaSpare_inactive omegaSpare_mem e h
    exact UnionStep.strict ((unionStep_iff _ _).mp st)

theorem omegaRank_allLowerTop (k : Nat) :
    ∃ p, Step OmegaMember p omegaActor ∧ omegaRank p = some k := by
  obtain ⟨q,ha,hb,hk⟩ := UnionStep.coverage k
  let p := actorSection omegaRoot q
  have hxa := old_member_lift unionGood.down omegaSpare_inactive ha
  have hxb := old_member_lift unionGood.down omegaSpare_inactive hb
  have fx := F.special_SH unionGood omegaSpare_inactive omegaSpare_mem hxa
  have fy := F.special_SH unionGood omegaSpare_inactive omegaSpare_mem hxb
  change F OmegaMember omegaSpare .leaf q.1 (sectionMap omegaRoot (project omegaRoot q.1)) at fx
  change F OmegaMember omegaSpare .leaf q.2 (sectionMap omegaRoot (project omegaRoot q.2)) at fy
  rw [project_old unionGood.down omegaSpare_inactive ha] at fx
  rw [project_old unionGood.down omegaSpare_inactive hb] at fy
  have hstep : Step OmegaMember p omegaActor :=
    ⟨special_member unionGood.leaf,q.1,q.2,hxa,hxb,fx,fy⟩
  refine ⟨p,hstep,?_⟩
  unfold omegaRank
  have reg := Step.target_regular omegaSpare hstep
  change actorRoot p ≠ omegaRoot at reg
  rw [ite_eq_right reg]
  change some (unionRank (actorProject omegaRoot (actorSection omegaRoot q))) = some k
  rw [actorProject_section,hk]

theorem omegaRank_allLowerRegular (q : Actor) (n k : Nat)
    (h : omegaRank q = some n) (hk : k<n) :
    ∃ p, Step OmegaMember p q ∧ omegaRank p = some k := by
  unfold omegaRank at h
  have reg : actorRoot q ≠ omegaRoot := by
    intro e
    rw [ite_eq_left e] at h
    cases h
  rw [ite_eq_right reg] at h
  have rnk := Option.some.inj h
  obtain ⟨o,ho,hr⟩ := UnionStep.allLower (actorProject omegaRoot q) k (by omega)
  obtain ⟨p,hp,ep⟩ := Step.lift_regular unionGood omegaSpare_inactive omegaSpare_mem
    q o reg ((unionStep_iff _ _).mpr ho)
  refine ⟨p,hp,?_⟩
  have preg := Step.target_regular omegaSpare hp
  change actorRoot p ≠ omegaRoot at preg
  unfold omegaRank
  change actorProject omegaRoot p = o at ep
  rw [ite_eq_right preg,ep,hr]

end Semantic
end NativeLazyReceipt

#print axioms NativeLazyReceipt.Semantic.Good.lift
#print axioms NativeLazyReceipt.Semantic.F.special_SH
#print axioms NativeLazyReceipt.Semantic.Step.lift_regular
#print axioms NativeLazyReceipt.Semantic.unionGood
#print axioms NativeLazyReceipt.Semantic.omegaSpare_inactive
#print axioms NativeLazyReceipt.Semantic.omegaGood
#print axioms NativeLazyReceipt.Semantic.omegaRank_strict
#print axioms NativeLazyReceipt.Semantic.omegaRank_allLowerTop
#print axioms NativeLazyReceipt.Semantic.omegaRank_allLowerRegular

